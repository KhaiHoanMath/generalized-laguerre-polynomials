/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic005
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.est_gamma -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `est_gamma`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-! ### Two elementary facts about the modified height -/

/-- `h'(α) = max(h(α), |log α|/d, 1/d) ≥ 1/d`. -/
lemma modifiedHeight_ge_inv_dK {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (α : K) :
    (1 : ℝ) / (dK K : ℝ) ≤ BakerWustholz.modifiedHeight φ α := by
  simp only [BakerWustholz.modifiedHeight, dK]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- `|log φ(α)| ≤ d · h'(α)`. -/
lemma norm_log_le_dK_mul_modifiedHeight {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α : K) : ‖Complex.log (φ α)‖ ≤ (dK K : ℝ) * BakerWustholz.modifiedHeight φ α := by
  have hd : 0 < (dK K : ℝ) := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast this
  have hle : ‖Complex.log (φ α)‖ / (dK K : ℝ) ≤ BakerWustholz.modifiedHeight φ α := by
    simp only [BakerWustholz.modifiedHeight, dK]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  calc ‖Complex.log (φ α)‖ = (‖Complex.log (φ α)‖ / (dK K : ℝ)) * (dK K : ℝ) := by field_simp
    _ ≤ BakerWustholz.modifiedHeight φ α * (dK K : ℝ) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hd)
    _ = (dK K : ℝ) * BakerWustholz.modifiedHeight φ α := by ring

/-- BW §13/§17, the core estimate: for any `X` with `‖X‖ ≤ d·h'(α_{ι m})`,
`‖γ_{ι m} · X‖ ≤ e^{hL} 2^v D ≤ e^{h+1} D`, where `D = pD r d σ` and
`γ_j = γ_j(λ) = ∑ᵢ (b_k ∂L_i/∂z_j − b_j ∂L_i/∂z_k) λ_i`, `λ_i ≤ D_i`.

The proof uses §11's estimate `∑_t |L_{i t}| h'(α_t) ≤ 2^v σ_i` twice: once through
`|L_{i j}| h'(α_j) + |L_{i k}| h'(α_k) ≤ 2^v σ_i` (the two summands are distinct columns of the
same row), which supplies the bound `(|b_k L_{i j}| + |b_j L_{i k}|) λ_i ≤ e^{hL} 2^v d σ_i λ_i`,
and once through `∑_i d σ_i λ_i ≤ D` coming from `λ_i ≤ D_i = ⌊D/(r d σ_i)⌋`. -/
private lemma bwLocal323_est_gamma_aux {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (m : Fin (r - 1)) (lm : Fin r → ℕ)
    (hlm : ∀ j, lm j ≤ pDj r (dK K) σ j) (X : ℂ)
    (hX : ‖X‖ ≤ (dK K : ℝ) * BakerWustholz.modifiedHeight φ (α (ι m))) :
    ‖gam b k L (ι m) lm * X‖ ≤ Real.exp ((acH K b v : ℝ) + 1) * pD r (dK K) σ := by
  obtain ⟨hst, hr, hBH, hι, hp0, hp9, hp12, h10⟩ := H
  obtain ⟨hLI, hbspan, hα'ne, hKum, hσpos, hα'hmod, hrow, hkapp⟩ := hBH
  obtain ⟨hιne, hιind⟩ := hι
  obtain ⟨hn2, hαne, hlogind, hgcd, hbk, hmhle, hXbw, hexp1c, hlogc⟩ := hst
  have hd : 0 < (dK K : ℝ) := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast this
  have hd1 : 1 ≤ dK K := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.cast_pos.mp hd))
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have hmh_ge : ∀ t : Fin n, (1 : ℝ) / (dK K : ℝ) ≤ BakerWustholz.modifiedHeight φ (α t) :=
    fun t => modifiedHeight_ge_inv_dK φ (α t)
  have hmh_nonneg : ∀ t : Fin n, 0 ≤ BakerWustholz.modifiedHeight φ (α t) := by
    intro t
    exact le_trans (div_nonneg one_pos.le hd.le) (hmh_ge t)
  have hb : ∀ i : Fin n, |((b i : ℤ) : ℝ)| ≤ Real.exp (hL b (dK K)) := by
    intro i
    have habs : |((b i : ℤ) : ℝ)| = ((b i).natAbs : ℝ) := by
      rw [← Int.cast_abs]; congr 1; exact (Int.natCast_natAbs (b i)).symm
    rw [habs]
    have hM : ((b i).natAbs : ℝ) ≤ ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
    have hMe : ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) ≤ Real.exp (hL b (dK K)) := by
      by_cases h : (Finset.univ.sup fun i => (b i).natAbs) = 0
      · simp only [h, Nat.cast_zero]; exact (Real.exp_pos _).le
      · have h1 : 1 ≤ (Finset.univ.sup fun i => (b i).natAbs : ℕ) :=
          Nat.one_le_iff_ne_zero.mpr h
        have hpos : 0 < ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ) := by
          exact_mod_cast h1
        calc ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)
            = Real.exp (Real.log ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp (hL b (dK K)) := Real.exp_le_exp.mpr (le_max_left _ _)
    linarith
  have hrow' : ∀ i : Fin r,
      ∑ t : Fin n, |((L i t : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α t) ≤
        (2 : ℝ) ^ v * σ i := hrow
  -- §11 applied to the two distinct columns `ι m` and `k` of the row `i`
  have htwo : ∀ i : Fin r,
      |((L i (ι m) : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α (ι m))
        + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k) ≤ (2 : ℝ) ^ v * σ i := by
    intro i
    have hpair : |((L i (ι m) : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α (ι m))
        + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k)
        ≤ ∑ t : Fin n, |((L i t : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α t) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({ι m, k} : Finset (Fin n)))
        (f := fun t => |((L i t : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α t))
        (Finset.subset_univ _) (fun x _ _ => mul_nonneg (abs_nonneg _) (hmh_nonneg x))
      rwa [Finset.sum_insert (by simp [hιne m]), Finset.sum_singleton] at hsub
    exact le_trans hpair (hrow' i)
  -- `D ≥ 0`
  have hDnn : 0 ≤ pD r (dK K) σ := by
    simp only [pD]
    have hlog : 0 ≤ Real.log (2 * ↑r * ↑(dK K)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have h2 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
      nlinarith
    have hp : 0 ≤ ∏ j : Fin r, σ j := Finset.prod_nonneg (fun j _ => (hσpos j).le)
    have h1 : (0 : ℝ) ≤ 2 * (r : ℝ) ^ r := by positivity
    have h2 : (0 : ℝ) ≤ (32 * (dK K : ℝ)) ^ (r + 1) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) hlog) hp
  -- `λ_i ≤ D_i` summed with the weights `d σ_i` gives at most `D`
  have hsum : (dK K : ℝ) * ∑ i : Fin r, σ i * (lm i : ℝ) ≤ pD r (dK K) σ := by
    have hpoint : ∀ i : Fin r, (dK K : ℝ) * σ i * (lm i : ℝ) ≤ pD r (dK K) σ / r := by
      intro i
      have hσi : 0 < σ i := hσpos i
      have hdσ : 0 < (dK K : ℝ) * σ i := mul_pos hd hσi
      have hfloor : (pDj r (dK K) σ i : ℝ) ≤ pD r (dK K) σ / ((r : ℝ) * dK K * σ i) := by
        rw [pDj]
        exact Nat.floor_le (by positivity)
      have hlm' : (lm i : ℝ) ≤ (pDj r (dK K) σ i : ℝ) := by exact_mod_cast hlm i
      calc (dK K : ℝ) * σ i * (lm i : ℝ)
          ≤ (dK K : ℝ) * σ i * (pDj r (dK K) σ i : ℝ) :=
            mul_le_mul_of_nonneg_left hlm' (le_of_lt hdσ)
        _ ≤ (dK K : ℝ) * σ i * (pD r (dK K) σ / ((r : ℝ) * dK K * σ i)) :=
            mul_le_mul_of_nonneg_left hfloor (le_of_lt hdσ)
        _ = pD r (dK K) σ / r := by
            field_simp
    calc (dK K : ℝ) * ∑ i : Fin r, σ i * (lm i : ℝ)
        = ∑ i : Fin r, (dK K : ℝ) * σ i * (lm i : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ _i : Fin r, pD r (dK K) σ / r := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = pD r (dK K) σ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  -- `e^{h'(L)} 2^v ≤ e^{h+1}`
  have hexp : Real.exp (hL b (dK K)) * (2 : ℝ) ^ v ≤ Real.exp ((acH K b v : ℝ) + 1) := by
    have h2 : (2 : ℝ) ^ v = Real.exp ((v : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ hL b (dK K) + (v : ℝ) * Real.log 2 := by
      have h1 : 0 < hL b (dK K) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have h2 : 0 ≤ (v : ℝ) * Real.log 2 := by positivity
      linarith
    have hfl := (Nat.floor_lt (a := hL b (dK K) + (v : ℝ) * Real.log 2) hx0
        (n := acH K b v + 1)).mp (Nat.lt_succ_self _)
    simp only [Nat.cast_add, Nat.cast_one] at hfl
    exact le_of_lt hfl
  -- per-summand bound
  have hterm : ∀ i : Fin r,
      |((derVec b k L (ι m) i : ℤ) : ℝ)| * (lm i : ℝ) * ‖X‖
        ≤ Real.exp (hL b (dK K)) * (dK K : ℝ) * (2 : ℝ) ^ v * σ i * (lm i : ℝ) := by
    intro i
    have hscale : (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) * ‖X‖
        ≤ (dK K : ℝ) * ((2 : ℝ) ^ v * σ i) := by
      have hmhjk : BakerWustholz.modifiedHeight φ (α (ι m))
          ≤ BakerWustholz.modifiedHeight φ (α k) := hmhle (ι m)
      have step : (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) * ‖X‖
          ≤ (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|)
              * ((dK K : ℝ) * BakerWustholz.modifiedHeight φ (α (ι m))) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      have step2 : (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|)
            * ((dK K : ℝ) * BakerWustholz.modifiedHeight φ (α (ι m)))
          ≤ (dK K : ℝ) * ((2 : ℝ) ^ v * σ i) := by
        have hk : |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α (ι m))
            ≤ |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k) :=
          mul_le_mul_of_nonneg_left hmhjk (abs_nonneg _)
        calc (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|)
              * ((dK K : ℝ) * BakerWustholz.modifiedHeight φ (α (ι m)))
            = (dK K : ℝ) * (|((L i (ι m) : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α (ι m))
                + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α (ι m))) := by ring
          _ ≤ (dK K : ℝ) * (|((L i (ι m) : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α (ι m))
                + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hd); linarith
          _ ≤ (dK K : ℝ) * ((2 : ℝ) ^ v * σ i) :=
              mul_le_mul_of_nonneg_left (htwo i) (le_of_lt hd)
      exact step.trans step2
    have h1 : |((derVec b k L (ι m) i : ℤ) : ℝ)|
        ≤ Real.exp (hL b (dK K)) * (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) := by
      have hcast : ((derVec b k L (ι m) i : ℤ) : ℝ)
          = (b k : ℝ) * (L i (ι m) : ℝ) - (b (ι m) : ℝ) * (L i k : ℝ) := by
        simp only [derVec, Int.cast_sub, Int.cast_mul]
      rw [hcast]
      calc |(b k : ℝ) * (L i (ι m) : ℝ) - (b (ι m) : ℝ) * (L i k : ℝ)|
          ≤ |(b k : ℝ) * (L i (ι m) : ℝ)| + |(b (ι m) : ℝ) * (L i k : ℝ)| := abs_sub _ _
        _ = |(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)| := by
            rw [abs_mul, abs_mul]
        _ ≤ Real.exp (hL b (dK K)) * |(L i (ι m) : ℝ)|
              + Real.exp (hL b (dK K)) * |(L i k : ℝ)| := by
            gcongr
            · exact hb k
            · exact hb (ι m)
        _ = Real.exp (hL b (dK K)) * (|(L i (ι m) : ℝ)| + |(L i k : ℝ)|) := by ring
    calc |((derVec b k L (ι m) i : ℤ) : ℝ)| * (lm i : ℝ) * ‖X‖
        ≤ (Real.exp (hL b (dK K)) * (|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|))
            * (lm i : ℝ) * ‖X‖ := by gcongr
      _ = Real.exp (hL b (dK K)) * (lm i : ℝ)
            * ((|((L i (ι m) : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) * ‖X‖) := by ring
      _ ≤ Real.exp (hL b (dK K)) * (lm i : ℝ) * ((dK K : ℝ) * ((2 : ℝ) ^ v * σ i)) := by
          gcongr
      _ = Real.exp (hL b (dK K)) * (dK K : ℝ) * (2 : ℝ) ^ v * σ i * (lm i : ℝ) := by ring
  have hfinal : (∑ i : Fin r,
        Real.exp (hL b (dK K)) * (dK K : ℝ) * (2 : ℝ) ^ v * σ i * (lm i : ℝ))
      = Real.exp (hL b (dK K)) * (2 : ℝ) ^ v
          * ((dK K : ℝ) * ∑ i : Fin r, σ i * (lm i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [norm_mul]
  have hgnorm : ‖gam b k L (ι m) lm‖
      ≤ ∑ i : Fin r, |((derVec b k L (ι m) i : ℤ) : ℝ)| * (lm i : ℝ) := by
    rw [gam]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
  calc ‖gam b k L (ι m) lm‖ * ‖X‖
      ≤ (∑ i : Fin r, |((derVec b k L (ι m) i : ℤ) : ℝ)| * (lm i : ℝ)) * ‖X‖ :=
        mul_le_mul_of_nonneg_right hgnorm (norm_nonneg _)
    _ = ∑ i : Fin r, |((derVec b k L (ι m) i : ℤ) : ℝ)| * (lm i : ℝ) * ‖X‖ := by
        rw [Finset.sum_mul]
    _ ≤ ∑ i : Fin r,
          Real.exp (hL b (dK K)) * (dK K : ℝ) * (2 : ℝ) ^ v * σ i * (lm i : ℝ) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = Real.exp (hL b (dK K)) * (2 : ℝ) ^ v
          * ((dK K : ℝ) * ∑ i : Fin r, σ i * (lm i : ℝ)) := hfinal
    _ ≤ Real.exp (hL b (dK K)) * (2 : ℝ) ^ v * pD r (dK K) σ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ Real.exp ((acH K b v : ℝ) + 1) * pD r (dK K) σ :=
        mul_le_mul_of_nonneg_right hexp hDnn

/-- BW §13: `|γ_j| ≤ e^{h'(L)} 2^v Σ_i dσ_iλ_i ≤ e^{h+1}D` for `λ_i ≤ D_i`; also `|γ_j log α_j| ≤ e^{h+1}D` (§17, via `h'(α_j) ≤ h'(α_k)` from `Standing`). -/
theorem est_gamma {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (m : Fin (r - 1)) (lm : Fin r → ℕ)
    (hlm : ∀ j, lm j ≤ pDj r (dK K) σ j) :
    ‖gam b k L (ι m) lm‖ ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ ∧
      ‖gam b k L (ι m) lm * Complex.log (φ (α (ι m)))‖ ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ := by
  have hd : 0 < (dK K : ℝ) := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast this
  have hX1 : ‖(1 : ℂ)‖ ≤ (dK K : ℝ) * BakerWustholz.modifiedHeight φ (α (ι m)) := by
    rw [norm_one]
    have h := mul_le_mul_of_nonneg_left (modifiedHeight_ge_inv_dK φ (α (ι m))) (le_of_lt hd)
    rwa [mul_one_div, div_self (ne_of_gt hd)] at h
  refine ⟨?_, ?_⟩
  · simpa using bwLocal323_est_gamma_aux H m lm hlm 1 hX1
  · exact bwLocal323_est_gamma_aux H m lm hlm (Complex.log (φ (α (ι m))))
      (norm_log_le_dK_mul_modifiedHeight φ (α (ι m)))

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_Delta_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, fix round 21:05). Your node is `prod_Delta_le`, a new helper (see FIXES_2105.md below). Definitions: Submission.Work.BW.DefsAC. Import proved siblings (est_gamma, …); do not reprove them.

===== FIXES_2105.md =====
# Fixes for two analytic_core split nodes (probes 0927-2105)

**Summary.** Neither node is mis-stated. **Cancel nothing, re-dispatch nothing, change no proved
node.** Add the three helper nodes below as siblings; each is independent of the others.

**Elaboration check.** The helpers are in `bw4/fix/`: `est_gamma_log.lean`, `prod_Delta_le.lean`,


  `import Submission.Work.BW.DefsAC`, `namespace Work.BW`, then the three statements;

* result: **3 `sorry` warnings, no errors.**

## 1. H314 (`est_Pi`): "|γ_M| ≤ 2e^{h+1}D has no plan; `est_gamma` can't be applied"

### Verdict

`est_Pi` is correctly stated and needs **no** bound on `γ·log α`.

**What `est_Pi` bounds.** It bounds `Π(t) = ∏_{m : Fin (r−1)} Δ(γ_{ι m}(λ); t_m)`. The only
input is `|γ_{ι m}(λ)| ≤ e^{h+1}D` for `λ_j ≤ D_j`. That is exactly the **first** conjunct of the
proved `est_gamma` at the same `m : Fin (r−1)`, so it applies directly.

**Proof route.** This is BW p. 39 (the p. 42–43 lines H314 cites belong to (13), not to `est_Pi`):
1. `|Π(t)| ≤ e^{T'}(1 + (r−1)e^{h+1}D/T')^{T'}`, where `T' = Σ_m t_m`.
2. That is `≤ e^{hT'}(1 + e²rD/T')^{T'}`, because `e + e^{h+2}(r−1)D/T' ≤ e^h + e^{h+2}rD/T'`.
3. That is `≤ e^{hT'}(1 + e²rD/T)^T`, since the second factor is monotone in `T'` and `T' ≤ T`.
4. That is `≤ e^{hT'}·1·7^T`, since `T ≥ 11·7rD` and `1 + e²/11·7 = 1·632`.
5. `T' = 0` is trivial.

**No factor 2.** The "2" in H314's `2e^{h+1}D` comes from bounding `|b_kL_{jι}|` and `|b_{ι}L_{jk}|`
separately. Both terms sit in one BH sum `Σ_i |L_{ji}| h'(α_i) ≤ 2^vσ_j`, with `ι m ≠ k`, so there
is no factor 2. `est_gamma`'s proof already does this.

### A genuine interface gap, but for `est21_l` / `est21` / `est22`, not for `est_Pi`

BW's `a(t')` (§17) runs over **all** `n` operators `b_k ∂/∂z_i`, since `ellM_eq_sum_derVec` sums
over `i : Fin n`. It therefore needs `|γ_i(λ) log α_i| ≤ e^{h+1}D` for every `i : Fin n`. The
proved `est_gamma` gives this only for `i = ι m`.

### New helper nodes

* **`est_gamma_log`.** Both bounds for all `i : Fin n`. The proof is identical to `est_gamma`'s;
  for `i = k` the row is `0`.
  * Consumers: `est21_l` (H325's child), and through it `est21` and `est22`.
* **`prod_Delta_le`.** BW §12:
  `∏|Δ(z_m;t_m)| ≤ e^{T'}(1 + Σ|z_m|/T')^{T'}`. This is the one missing analytic step of
  `est_Pi`: each factor is `≤ e^k(1 + |z|/k)^k`, then weighted AM–GM.
  * Consumer: H314. Tell H314 to use `est_gamma.1` plus `prod_Delta_le`, and to drop the `γ_M` plan.
* **`est_f_ge_half_g`.** BW's `|f(s)| > ½|g(s)|` (p. 45) and `|f(s/2)| > ½|g(s/2)|` (p. 46), at
  level `J ≤ I`. This is the shared first step of `est16`, `est18`, `est21` and `est22`.
  * **Margins, integer case.** (14) gives `ln p − (9·2^r − 5)SD`; (15) gives `ln p − (1·007·2^r + 4)SD`.
  * **Margins, half-integer case.** (14) gives `ln p − (9·2^r − 3)SD`; (17) gives `ln p − 6·04·2^r SD`.
  * Both include `kum_J ≤ 2·2SD`.

## Actions

| node | action |
|---|---|
| `est_Pi` (H314) | keep running; message the route above (`est_gamma.1` + `prod_Delta_le`) |
| `est22` (H326) | keep running; message: import `est21_l`, `est17`, `est_f_ge_half_g`; do not derive from `est18` |
| `est21_l` (H325 child) | keep; add `est_gamma_log` as a sibling it may import |
| `est_gamma_log`, `prod_Delta_le`, `est_f_ge_half_g` | dispatch as new leaf nodes |
| proved nodes (`est_gamma`, `num_*`, …) | unchanged |
-/

namespace Work.BW

/-- Weighted AM–GM with natural weights: for nonnegative `x` and natural weights `k` with
nonzero total weight `K = ∑ k`,
`∏ x_i^{k_i} ≤ ((∑ k_i x_i)/K)^K`.

Proved from `Real.geom_mean_le_arith_mean_weighted` (weights `k_i/K`, summing to `1`) by raising
both sides to the `K`-th power. -/
lemma geom_mean_nat_le_arith_mean {ι : Type*} (s : Finset ι) (k : ι → ℕ) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hK : 0 < ∑ i ∈ s, k i) :
    ∏ i ∈ s, x i ^ k i ≤
      ((∑ i ∈ s, (k i : ℝ) * x i) / ((∑ i ∈ s, k i : ℕ) : ℝ)) ^ (∑ i ∈ s, k i) := by
  have hKR : ((∑ i ∈ s, k i : ℕ) : ℝ) = ∑ i ∈ s, (k i : ℝ) := by push_cast; rfl
  have hKpos : (0 : ℝ) < ((∑ i ∈ s, k i : ℕ) : ℝ) := by exact_mod_cast hK
  have hKsum : (0 : ℝ) < ∑ i ∈ s, (k i : ℝ) := by rw [← hKR]; exact hKpos
  have hsumw : ∑ i ∈ s, (k i : ℝ) / ((∑ i ∈ s, k i : ℕ) : ℝ) = 1 := by
    rw [hKR, ← Finset.sum_div]
    exact div_self hKsum.ne'
  have ham := Real.geom_mean_le_arith_mean_weighted s
    (fun i => (k i : ℝ) / ((∑ i ∈ s, k i : ℕ) : ℝ)) x
    (fun i _ => div_nonneg (Nat.cast_nonneg _) hKpos.le) hsumw hx
  have hnn : (0 : ℝ) ≤ ∏ i ∈ s, x i ^ ((k i : ℝ) / ((∑ i ∈ s, k i : ℕ) : ℝ)) :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hx i hi) _
  have hpow := pow_le_pow_left₀ hnn ham (∑ i ∈ s, k i)
  have hleft : (∏ i ∈ s, x i ^ ((k i : ℝ) / ((∑ i ∈ s, k i : ℕ) : ℝ))) ^ (∑ i ∈ s, k i)
      = ∏ i ∈ s, x i ^ k i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (hx i hi)]
    rw [div_mul_cancel₀ (k i : ℝ) hKpos.ne']
    rw [Real.rpow_natCast]
  have hright : (∑ i ∈ s, ((k i : ℝ) / ((∑ i ∈ s, k i : ℕ) : ℝ)) * x i) ^ (∑ i ∈ s, k i)
      = ((∑ i ∈ s, (k i : ℝ) * x i) / ((∑ i ∈ s, k i : ℕ) : ℝ)) ^ (∑ i ∈ s, k i) := by
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi; ring
  rw [← hleft, ← hright]
  exact hpow

/-- `(t : ℝ) * (1 + a / t) ≤ t + a` for a natural `t` and `a ≥ 0`. -/
lemma mul_one_add_div_le (t : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (t : ℝ) * (1 + a / (t : ℝ)) ≤ (t : ℝ) + a := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simpa using ha
  · have htR : (t : ℝ) ≠ 0 := by positivity
    have hmul : (t : ℝ) * (a / (t : ℝ)) = a := by
      rw [mul_comm, div_mul_cancel₀ a htR]
    rw [mul_add, mul_one, hmul]

/-- BW §12 (p. 37): `|Π(z; t)| = ∏_m |Δ(z_m; t_m)| ≤ e^{T'}(1 + (|z_1|+⋯+|z_q|)/T')^{T'}`, `T' = Σ t_m > 0`. Each factor is `≤ (|z|+k)^k/k! ≤ e^k(1+|z|/k)^k` (`k! ≥ (k/e)^k`); then weighted AM–GM (concavity of `log`). Helper for `est_Pi` (with `|z_m| = |γ_{ι m}| ≤ e^{h+1}D` from the first conjunct of `est_gamma`). -/
theorem prod_Delta_le {q : ℕ} (z : Fin q → ℂ) (t : Fin q → ℕ) (hT : 0 < ∑ m, t m) :
    ‖∏ m, Delta (z m) (t m)‖ ≤
      Real.exp ((∑ m, t m : ℕ) : ℝ) * (1 + (∑ m, ‖z m‖) / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) := by
  have hTpos : (0 : ℝ) < ((∑ m, t m : ℕ) : ℝ) := by exact_mod_cast hT
  -- split the exponential factor off each term
  have hexp : ∏ m, Real.exp 1 ^ (t m) = Real.exp ((∑ m, t m : ℕ) : ℝ) := by
    trans ∏ m, Real.exp ((t m : ℕ) : ℝ)
    · apply Finset.prod_congr rfl
      intro m _
      rw [← Real.exp_nat_mul]; simp
    · rw [← Real.exp_sum]
      congr 1
      push_cast
      ring
  have h2 : ∏ m, (Real.exp 1 * (1 + ‖z m‖ / (t m : ℝ))) ^ (t m)
      = Real.exp ((∑ m, t m : ℕ) : ℝ) * ∏ m, (1 + ‖z m‖ / (t m : ℝ)) ^ (t m) := by
    simp only [mul_pow]
    rw [Finset.prod_mul_distrib, hexp]
  -- weighted AM–GM on the remaining factors
  have h3 : ∏ m, (1 + ‖z m‖ / (t m : ℝ)) ^ (t m)
      ≤ (1 + (∑ m, ‖z m‖) / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) := by
    have ham := geom_mean_nat_le_arith_mean Finset.univ t (fun m => 1 + ‖z m‖ / (t m : ℝ))
      (fun m _ => by positivity) hT
    have hnum : (∑ m, (t m : ℝ) * (1 + ‖z m‖ / (t m : ℝ)))
        ≤ ((∑ m, t m : ℕ) : ℝ) + ∑ m, ‖z m‖ := by
      calc (∑ m, (t m : ℝ) * (1 + ‖z m‖ / (t m : ℝ)))
          ≤ ∑ m, ((t m : ℝ) + ‖z m‖) :=
            Finset.sum_le_sum (fun m _ => mul_one_add_div_le (t m) (‖z m‖) (norm_nonneg _))
        _ = ((∑ m, t m : ℕ) : ℝ) + ∑ m, ‖z m‖ := by
              rw [Finset.sum_add_distrib]; push_cast; rfl
    calc ∏ m, (1 + ‖z m‖ / (t m : ℝ)) ^ (t m)
        ≤ ((∑ m, (t m : ℝ) * (1 + ‖z m‖ / (t m : ℝ)))
            / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) := ham
      _ ≤ ((((∑ m, t m : ℕ) : ℝ) + ∑ m, ‖z m‖)
            / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) := by
            apply pow_le_pow_left₀
            · positivity
            · exact div_le_div_of_nonneg_right hnum hTpos.le
      _ = (1 + (∑ m, ‖z m‖) / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) := by
            rw [add_div, div_self hTpos.ne']
  calc ‖∏ m, Delta (z m) (t m)‖
      = ∏ m, ‖Delta (z m) (t m)‖ := norm_prod _ _
    _ ≤ ∏ m, (Real.exp 1 * (1 + ‖z m‖ / (t m : ℝ))) ^ (t m) := by
          apply Finset.prod_le_prod (fun m _ => norm_nonneg _)
          intro m _
          exact norm_Delta_le (z m) (t m)
    _ = Real.exp ((∑ m, t m : ℕ) : ℝ) * ∏ m, (1 + ‖z m‖ / (t m : ℝ)) ^ (t m) := h2
    _ ≤ Real.exp ((∑ m, t m : ℕ) : ℝ)
          * (1 + (∑ m, ‖z m‖) / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_T -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num_T`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- BW §19 and §20: `(1−ξ)T ≥ 6·297 D` and `(1−ξ)T ≤ 6·3 D` (`T = [11·75 r D]`, `1−ξ = 0·536/r`, `D ≥ 363408`); also `dhT ≤ 0·735 SD` (§14) and `S ≥ 608` (§19). -/
theorem num_T {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    6.297 * pD r d σ ≤ (1 - pxi r) * pT r d σ ∧ (1 - pxi r) * pT r d σ ≤ 6.3 * pD r d σ ∧
      (d : ℝ) * h * pT r d σ ≤ 0.735 * (pS r d h : ℝ) * pD r d σ ∧ (608 : ℝ) ≤ pS r d h := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hh19 : (19 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  -- numeric lower bound for `D`
  have hDlow := pD_low hr hd σ hσ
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
    have hL : (1 : ℝ) ≤ Real.log (2 * r * d) := by
      have h := log_2rd_ge hr hd; linarith
    have h := mul_le_mul hd1 hL (by norm_num : (0 : ℝ) ≤ 1) hd0.le
    simpa using h
  have hprod : (262144 : ℝ)
      ≤ (2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1)) * ((d : ℝ) * Real.log (2 * r * d)) := by
    have hX : (0 : ℝ) ≤ 2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1) := by linarith
    have hY : (0 : ℝ) ≤ (d : ℝ) * Real.log (2 * r * d) := by linarith
    calc (262144 : ℝ) = 262144 * 1 := by ring
      _ ≤ (2 * (r : ℝ) ^ r * (32 : ℝ) ^ (r + 1)) * ((d : ℝ) * Real.log (2 * r * d)) :=
          mul_le_mul hA hlog (by norm_num) hX
  have hD : (268 : ℝ) ≤ pD r d σ := by nlinarith [hDlow, hprod]
  have hDnn : (0 : ℝ) ≤ pD r d σ := by linarith
  -- bounds for `T`
  have hTle : (pT r d σ : ℝ) ≤ 11.75 * (r : ℝ) * pD r d σ := by
    have h0 : (0 : ℝ) ≤ (11.75 : ℝ) * (r : ℝ) * pD r d σ := by
      nlinarith [hr0, hDnn]
    have h := Nat.floor_le h0
    simpa only [pT] using h
  have hTge : 11.75 * (r : ℝ) * pD r d σ - 1 ≤ (pT r d σ : ℝ) := by
    have h := Nat.lt_floor_add_one ((11.75 : ℝ) * (r : ℝ) * pD r d σ)
    simp only [pT]
    linarith [h]
  have hxi : 1 - pxi r = 0.536 / (r : ℝ) := by rw [pxi]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxi, div_mul_eq_mul_div, le_div_iff₀ hr0]
    nlinarith [hTge, hD, hr2]
  · rw [hxi, div_mul_eq_mul_div, div_le_iff₀ hr0]
    nlinarith [hTle, hDnn, hr0]
  · have hS : (pS r d h : ℝ) = 16 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
      simp only [pS]; push_cast; ring
    rw [hS]
    have hdh : (0 : ℝ) ≤ (d : ℝ) * (h : ℝ) := by positivity
    have hstep : (d : ℝ) * (h : ℝ) * ↑(pT r d σ)
        ≤ (d : ℝ) * (h : ℝ) * (11.75 * (r : ℝ) * pD r d σ) :=
      mul_le_mul_of_nonneg_left hTle hdh
    have hmon : (0 : ℝ) ≤ (r : ℝ) * (d : ℝ) * (h : ℝ) * pD r d σ := by
      have : (0 : ℝ) ≤ (d : ℝ) * (h : ℝ) := hdh
      nlinarith [hr0, hdh, hDnn]
    nlinarith [hstep, hmon]
  · have h2d : (2 : ℝ) * 1 ≤ (r : ℝ) * (d : ℝ) := mul_le_mul hr2 hd1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ (r : ℝ))
    have hrdh : (2 : ℝ) * 1 * 19 ≤ (r : ℝ) * (d : ℝ) * (h : ℝ) :=
      mul_le_mul h2d hh19 (by norm_num) (by nlinarith [hr2, hd1])
    have h16 : (16 : ℝ) * ((2 : ℝ) * 1 * 19) ≤ (16 : ℝ) * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
      nlinarith [hrdh]
    have hS : (pS r d h : ℝ) = 16 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
      simp only [pS]; push_cast; ring
    rw [hS]
    linarith [h16]

end Work.BW

end

/- SOURCE: Submission.Work.BW.estPi_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Finite-sum bound: if `q ≤ r - 1` and every `x m ≤ C` with `C ≥ 0`, then
`∑ m, x m ≤ (r - 1) * C`. -/
private lemma bwLocal326_sum_le_of_bound {q r : ℕ} {C : ℝ} (hC : 0 ≤ C) (hq : q ≤ r - 1)
    (x : Fin q → ℝ) (hx : ∀ m, x m ≤ C) :
    ∑ m, x m ≤ ((r - 1 : ℕ) : ℝ) * C := by
  calc ∑ m, x m ≤ ∑ _m : Fin q, C := Finset.sum_le_sum (fun m _ => hx m)
    _ = (q : ℝ) * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((r - 1 : ℕ) : ℝ) * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact_mod_cast hq

/-- Arithmetic core of `est_Pi` (BW §13): for `h ≥ 3`, `s ≥ 1`, `u ≥ 0` with
`u ≤ s · e^{h+1}/11.7`, one has `log (1 + u) ≤ (h - 1) + s · log 1.7`.

Route (as in the doc comment of `estPi_arith`): split at `u = 3`.
* `u ≤ 3`: `log (1+u) ≤ log 4 = 2 log 2 ≤ 2 ≤ (h-1) + s log 1.7`.
* `u > 3`: `log (1+u) ≤ log u + 1/u ≤ log u + 1/3 ≤ log s + h + 1 - log 11.7 + 1/3`,
  and the tangent line `log s ≤ s log 1.7 - 1 - log(log 1.7)` reduces the claim to
  `log(log 1.7) + log 11.7 ≥ 4/3`, which follows from `log 1.7 ≥ 7/17`,
  `log 11.7 · log 1.7 ≥ 4` and `log 2 ≥ 2/3`. -/
private lemma bwLocal326_estPi_core {h : ℕ} {s u : ℝ} (hh : 3 ≤ h) (hs : 1 ≤ s) (hu : 0 ≤ u)
    (hub : u ≤ s * Real.exp ((h:ℝ) + 1) / 11.7) :
    Real.log (1 + u) ≤ ((h:ℝ) - 1) + s * Real.log 1.7 := by
  have hc_pos : 0 < Real.log 1.7 := Real.log_pos (by norm_num)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hlog2 : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcl : (7:ℝ)/17 ≤ Real.log 1.7 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < (1.7:ℝ) by norm_num)
    norm_num at h
    linarith
  have hprod : (4:ℝ) ≤ Real.log 1.7 * 11.7 := by nlinarith [hcl]
  have h43 : (4:ℝ)/3 ≤ Real.log (Real.log 1.7) + Real.log 11.7 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    have h5 : (4:ℝ)/3 ≤ Real.log 4 := by rw [h4]; linarith
    have h6 : Real.log 4 ≤ Real.log (Real.log 1.7) + Real.log 11.7 := by
      rw [← Real.log_mul (ne_of_gt hc_pos) (by norm_num : (11.7:ℝ) ≠ 0)]
      apply Real.log_le_log (by norm_num)
      linarith [hprod]
    linarith
  have hlog4le : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    push_cast; linarith
  rcases lt_or_ge u 3 with hu3 | hu3
  · have h1 : Real.log (1 + u) ≤ Real.log 4 := Real.log_le_log (by linarith) (by linarith)
    have h3 : (3:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have h4 : 0 ≤ s * Real.log 1.7 := mul_nonneg hs_pos.le hc_pos.le
    linarith
  · have hu_pos : 0 < u := by linarith
    have h1 : Real.log (1+u) ≤ Real.log u + 1/u := by
      have h1a : Real.log (1+u) = Real.log u + Real.log (1 + 1/u) := by
        rw [← Real.log_mul (ne_of_gt hu_pos) (by positivity)]
        congr 1; field_simp; ring
      rw [h1a]
      have h1b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/u by positivity)
      linarith
    have h2 : 1/u ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hu3
    have h3 : Real.log u ≤ Real.log (s * Real.exp ((h:ℝ)+1) / 11.7) := Real.log_le_log hu_pos hub
    have h4 : Real.log (s * Real.exp ((h:ℝ)+1) / 11.7)
        = Real.log s + ((h:ℝ)+1) - Real.log 11.7 := by
      rw [Real.log_div (by positivity) (by norm_num),
        Real.log_mul (ne_of_gt hs_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    have h5 : Real.log s ≤ s * Real.log 1.7 - 1 - Real.log (Real.log 1.7) := by
      have hsc : 0 < s * Real.log 1.7 := mul_pos hs_pos hc_pos
      have h5a := Real.log_le_sub_one_of_pos hsc
      have h5b : Real.log (s * Real.log 1.7) = Real.log s + Real.log (Real.log 1.7) :=
        Real.log_mul (ne_of_gt hs_pos) (ne_of_gt hc_pos)
      linarith
    linarith

/-- Power/exponential assembly: `log (1+u) ≤ (h-1) + (T/N) log 1.7` for `N > 0`, `u ≥ 0`
gives `e^N (1+u)^N ≤ e^{hN} · 1.7^T`. -/
private lemma bwLocal326_pow_exp_assemble {h : ℕ} {T : ℝ} {N : ℕ} {u : ℝ}
    (hN : 0 < N) (hu : 0 ≤ u)
    (hlog : Real.log (1 + u) ≤ ((h : ℝ) - 1) + (T / (N : ℝ)) * Real.log 1.7) :
    Real.exp (N : ℝ) * (1 + u) ^ N ≤ Real.exp ((h : ℝ) * (N : ℝ)) * 1.7 ^ T := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1u : 0 < 1 + u := by linarith
  set Y : ℝ := ((h:ℝ)-1) + (T/(N:ℝ)) * Real.log 1.7 with hY
  have hexp : 1 + u ≤ Real.exp Y := (Real.log_le_iff_le_exp h1u).mp hlog
  have hpow : (1 + u)^N ≤ Real.exp (N * Y) := by
    calc (1 + u)^N ≤ (Real.exp Y)^N := pow_le_pow_left₀ (by linarith) hexp N
      _ = Real.exp ((N:ℝ) * Y) := by rw [Real.exp_nat_mul]
  have hYN : (N:ℝ) * Y = (N:ℝ)*((h:ℝ)-1) + T * Real.log 1.7 := by
    rw [hY]; field_simp
  have hexpN : Real.exp (N:ℝ) * Real.exp ((N:ℝ)*Y)
      = Real.exp ((h:ℝ)*(N:ℝ)) * 1.7 ^ T := by
    rw [← Real.exp_add, hYN, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1.7),
      ← Real.exp_add]
    congr 1; ring
  calc Real.exp (N:ℝ) * (1+u)^N
      ≤ Real.exp (N:ℝ) * Real.exp ((N:ℝ)*Y) := by
        apply mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp ((h:ℝ)*(N:ℝ)) * 1.7 ^ T := hexpN

/-- **Arithmetic core of `est_Pi` (BW §13).** Let `ι = Fin q` with `q ≤ r-1`, `x m ≥ 0` with
`x m ≤ e^{h+1}·D`, `T' = ∑ m, t m ≤ T`, and `11.7·r·D ≤ T`, `h ≥ 3`, `r ≥ 2`, `D ≥ 1`. Then
`e^{T'} (1 + (∑ m, x m)/T')^{T'} ≤ e^{h T'} · 1.7^T`.

Route. Put `S := ∑ m, x m ≤ q·e^{h+1}D ≤ (r-1)e^{h+1}D` and `s := T/T'` (the case `T' = 0` is
trivial since `1.7^T ≥ 1`). Divide by `T'`: enough to prove
`log(1+u) ≤ h-1+s·log 1.7` where `u = S/T' ≤ s·e^{h+1}(r-1)/(11.7r) ≤ s·e^{h+1}/11.7`.
Split on `u`: if `u ≤ 4` use `log(1+u) ≤ log 5 ≤ h-1` (`h ≥ 3`).
If `u ≥ 4` use `log(1+u) ≤ log u + 1/u ≤ (h+1+log(s/11.7)) + 1/4` and reduce to
`log s ≤ s·log 1.7 + 0.13`; the tangent bound `log s ≤ s·log 1.7 - 1 - log(log 1.7)`
(at `s = 1/log 1.7`, from the concavity inequality `Real.log_le_sub_one_of_pos` applied to `s·log 1.7`)
plus any lower bound `log 1.7 ≥ 0.41` (`Real.one_sub_inv_le_log_of_pos` on `17/10`) finishes it.
Numerical margin of the final inequality is `≥ 0.71` for `h ≥ 3` (checked over `s ≥ 1`). -/
lemma estPi_arith {h r : ℕ} {D T : ℝ} {q : ℕ} (x : Fin q → ℝ) (t : Fin q → ℕ)
    (hr : 2 ≤ r) (hh : 3 ≤ h) (hD : 1 ≤ D) (hq : q ≤ r - 1)
    (hx0 : ∀ m, 0 ≤ x m) (hx : ∀ m, x m ≤ Real.exp ((h : ℝ) + 1) * D)
    (hT : 11.7 * (r : ℝ) * D ≤ T) (ht : ((∑ m, t m : ℕ) : ℝ) ≤ T) :
    Real.exp ((∑ m, t m : ℕ) : ℝ) * (1 + (∑ m, x m) / ((∑ m, t m : ℕ) : ℝ)) ^ (∑ m, t m) ≤
      Real.exp ((h : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ T := by
  set N : ℕ := ∑ m, t m with hN
  set S : ℝ := ∑ m, x m with hS
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hTpos : 0 < T := by
    have : 0 < 11.7 * (r:ℝ) * D := by positivity
    linarith
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg (fun m _ => hx0 m)
  have hSle : S ≤ ((r - 1 : ℕ) : ℝ) * (Real.exp ((h:ℝ)+1) * D) := by
    rw [hS]
    exact bwLocal326_sum_le_of_bound (mul_nonneg (Real.exp_pos _).le hDpos.le) hq x hx
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]
    have h := Real.one_le_rpow (show (1:ℝ) ≤ 1.7 by norm_num) hTpos.le
    simpa using h
  · have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
    have hs : 1 ≤ T / (N:ℝ) := by rw [le_div_iff₀ hNR]; simpa using ht
    have hu : 0 ≤ S / (N:ℝ) := div_nonneg hS0 hNR.le
    have hEpos : 0 < Real.exp ((h:ℝ)+1) := Real.exp_pos _
    have hStop : S ≤ T * Real.exp ((h:ℝ)+1) / 11.7 := by
      have hr1 : ((r-1:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hDle : ((r-1:ℕ):ℝ) * D ≤ T / 11.7 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 11.7)]
        calc ((r-1:ℕ):ℝ) * D * 11.7 = 11.7 * ((r-1:ℕ):ℝ) * D := by ring
          _ ≤ 11.7 * (r:ℝ) * D := by
              apply mul_le_mul_of_nonneg_right _ hDpos.le
              exact mul_le_mul_of_nonneg_left hr1 (by norm_num)
          _ ≤ T := hT
      calc S ≤ ((r-1:ℕ):ℝ) * (Real.exp ((h:ℝ)+1) * D) := hSle
        _ = (((r-1:ℕ):ℝ) * D) * Real.exp ((h:ℝ)+1) := by ring
        _ ≤ (T / 11.7) * Real.exp ((h:ℝ)+1) := mul_le_mul_of_nonneg_right hDle hEpos.le
        _ = T * Real.exp ((h:ℝ)+1) / 11.7 := by ring
    have hub : S / (N:ℝ) ≤ (T / (N:ℝ)) * Real.exp ((h:ℝ)+1) / 11.7 := by
      rw [div_le_iff₀ hNR]
      have heq : (T / (N:ℝ)) * Real.exp ((h:ℝ)+1) / 11.7 * (N:ℝ)
          = T * Real.exp ((h:ℝ)+1) / 11.7 := by
        field_simp
      rw [heq]
      exact hStop
    have hcore := bwLocal326_estPi_core (h := h) (s := T/(N:ℝ)) (u := S/(N:ℝ)) hh hs hu hub
    exact bwLocal326_pow_exp_assemble hNpos hu hcore

end Work.BW

end

/- SOURCE: Submission.Work.BW.est_Pi -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `est_Pi`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- BW §13: `|Π(t)| ≤ e^{T'}(1 + (r−1)e^{h+1}D/T')^{T'} ≤ e^{hT'}(1 + e²/11·7)^T ≤ e^{hT'}(1·7)^T`, `T' = t₁+⋯+t_{r−1} ≤ T`. Uses §12 `Π ≤ e^T(1 + Σ|z_i|/T)^T`. -/
theorem est_Pi {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (lm : Fin r → ℕ) (hlm : ∀ j, lm j ≤ pDj r (dK K) σ j)
    (t : Fin (r - 1) → ℕ) (ht : ((∑ m, t m : ℕ) : ℝ) ≤ acT K σ) :
    ‖∏ m, Delta (gam b k L (ι m) lm) (t m)‖ ≤
      Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σ := by
  have hd1 : 1 ≤ dK K := Nat.succ_le_of_lt (by simpa [dK] using Module.finrank_pos)
  have hsig : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hh19 : 19 ≤ acH K b v := (acH_lower H).1
  have hh3 : 3 ≤ acH K b v := by omega
  have hD1 : (1 : ℝ) ≤ acD K σ := by
    have hd1R : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast H.hr
    have hrr : (4 : ℝ) ≤ (r : ℝ) ^ r := by
      have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) H.hr
      have h2 : (2 : ℝ) ^ r ≤ (r : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) hr2 r
      norm_num at h1
      linarith
    have h32 : (32 : ℝ) ^ 3 ≤ (32 : ℝ) ^ (r + 1) :=
      pow_le_pow_right₀ (by norm_num) (by simpa using Nat.succ_le_succ H.hr)
    have hlog : (1 : ℝ) ≤ Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
      have hge : (4 : ℝ) ≤ 2 * (r : ℝ) * (dK K : ℝ) := by nlinarith
      have h4 : (1 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      exact le_trans h4 (Real.log_le_log (by norm_num) hge)
    have hbase : (1 : ℝ) ≤
        2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
      have hstep : (2 : ℝ) * 4 * 32 ^ 3 * 1 * 1 ≤
          2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) *
            Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
        gcongr
      norm_num at hstep
      linarith
    exact le_trans hbase (num_D_lower H.hr hd1 σ hsig).1
  have hT : 11.7 * (r : ℝ) * acD K σ ≤ (pT r (dK K) σ : ℝ) := by
    have hr0 : (0 : ℝ) < (r : ℝ) := by
      have : (0 : ℕ) < r := lt_of_lt_of_le (by norm_num) H.hr
      exact_mod_cast this
    have hnum := (num_T H.hr hd1 hh19 σ hsig).1
    have hxi : (1 - pxi r) = 0.536 / (r : ℝ) := by
      rw [pxi]; ring
    rw [hxi] at hnum
    have hD0 : (0 : ℝ) ≤ acD K σ := le_trans (by norm_num) hD1
    have hmain : (6.297 / 0.536) * (acD K σ * (r : ℝ)) ≤ (pT r (dK K) σ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hnum hr0.le
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hrne] at hmul
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.536)]
      linarith [hmul]
    calc (11.7 : ℝ) * (r : ℝ) * acD K σ = 11.7 * (acD K σ * (r : ℝ)) := by ring
      _ ≤ (6.297 / 0.536) * (acD K σ * (r : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hD0 hr0.le)
          norm_num
      _ ≤ (pT r (dK K) σ : ℝ) := hmain
  rcases Nat.eq_zero_or_pos (∑ m : Fin (r - 1), t m) with hzero | hpos
  · have htzero : ∀ m : Fin (r - 1), t m = 0 :=
      fun m => Finset.sum_eq_zero_iff.mp hzero m (Finset.mem_univ m)
    have hprod1 : (∏ m : Fin (r - 1), Delta (gam b k L (ι m) lm) (t m)) = 1 :=
      Finset.prod_eq_one fun m _ => by
        rw [htzero m, Delta_eq_prod]
        simp
    rw [hprod1, norm_one]
    have hsum0 : ((∑ m : Fin (r - 1), t m : ℕ) : ℝ) = 0 := by rw [hzero]; simp
    rw [hsum0, mul_zero, Real.exp_zero, one_mul]
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.7)
  · have hTpos : 0 < ∑ m : Fin (r - 1), t m := hpos
    have hdelta := prod_Delta_le (fun m : Fin (r - 1) => gam b k L (ι m) lm) t hTpos
    refine le_trans hdelta ?_
    have harith := estPi_arith (fun m : Fin (r - 1) => ‖gam b k L (ι m) lm‖) t H.hr hh3 hD1
      (le_refl (r - 1)) (fun m => norm_nonneg _) (fun m => (est_gamma H m lm hlm).1) hT ht
    rw [← Real.rpow_natCast (1.7 : ℝ) (pT r (dK K) σ)]
    exact harith

end Work.BW

end

/- SOURCE: Submission.Work.BW.Theta_eq_taylor_coeff -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `Θ(z;k,l,m) = (1/m!) (d/dz)^m Δ(z;k)^l`, where the right-hand side is read as the `m`-th
Taylor coefficient of `Δ(X;k)^l` at `z`.

`Theta` is `aeval z (hasseDeriv m (deltaPoly k ^ l))`; pushing `aeval` past the Hasse derivative
(`Polynomial.aeval_def`, `Polynomial.eval₂_eq_eval_map`, `Polynomial.hasseDeriv_map`) turns it into
`eval z (hasseDeriv m ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)))`, and `Polynomial.taylor_coeff`
identifies that with the `m`-th Taylor coefficient. -/
theorem Theta_eq_taylor_coeff (z : ℂ) (k l m : ℕ) :
    Theta z k l m
      = (Polynomial.taylor z ((deltaPoly k ^ l).map (algebraMap ℚ ℂ))).coeff m := by
  rw [Theta, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.hasseDeriv_map,
    Polynomial.taylor_coeff]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est_Theta_yu -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The growth bound for `Θ(z;k,l,m)` (BW §12, Yu [33] Lemma 1.6)

`Θ(z;k,l,m) = (1/m!) (d/dz)^m Δ(z;k)^l` is the `m`-th Taylor coefficient at `z` of the
polynomial `Δ(·;k)^l = (k!)^{-l} ∏_{i=1}^k (X + z + i)^l`.

* Cauchy's estimate on the circle `‖w - z‖ = 1` bounds every Taylor coefficient by the
  supremum of the polynomial on that circle, uniformly in `m`.
* On that circle `‖w + i‖ ≤ ‖z‖ + 1 + i`, and the AM–GM inequality for the arithmetic
  progression `‖z‖+2, …, ‖z‖+k+1` gives `∏_{i=1}^k (‖z‖+1+i) ≤ (‖z‖ + (k+3)/2)^k`.
* Hence `‖Θ(z;k,l,m)‖ ≤ (‖z‖ + (k+3)/2)^{kl} / (k!)^l`, and the elementary inequality
  `((‖z‖+(k+3)/2)·k/(e(‖z‖+k)))^k ≤ k!` finishes the job. -/

namespace Work.BW

open Complex Polynomial

/-- The `m`-th analytic derivative of the polynomial function of `P` is the formal `m`-th
derivative of `P`, evaluated at the point. -/
private lemma bwLocal329_iteratedDeriv_poly_eval (P : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => P.eval w) = fun w => (Polynomial.derivative^[m] P).eval w := by
  induction m with
  | zero => ext w; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext w
    simp

/-- **Cauchy's estimate.** Every Taylor coefficient of `P` at `z` is bounded by `C / ρ^m`,
provided `‖P‖ ≤ C` on the circle `‖w - z‖ = ρ`. In particular the bound is uniform in `m`. -/
private lemma bwLocal329_norm_taylor_coeff_le (P : Polynomial ℂ) (m : ℕ) (z : ℂ) {ρ C : ℝ} (hρ : 0 < ρ)
    (hC : ∀ w ∈ Metric.sphere z ρ, ‖P.eval w‖ ≤ C) :
    ‖(Polynomial.taylor z P).coeff m‖ ≤ C / ρ ^ m := by
  have hf : DiffContOnCl ℂ (fun w => P.eval w) (Metric.ball z ρ) := P.differentiable.diffContOnCl
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (F := ℂ) m hρ hf hC
  have h3 : (Polynomial.derivative^[m] P).eval z
      = ((m.factorial : ℂ)) * (Polynomial.taylor z P).coeff m := by
    have h : (m.factorial • Polynomial.hasseDeriv m) P = Polynomial.derivative^[m] P :=
      congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) m) P
    rw [← h, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul, ← Polynomial.taylor_coeff]
  rw [show iteratedDeriv m (fun w => P.eval w) z = (Polynomial.derivative^[m] P).eval z from
    congr_fun (bwLocal329_iteratedDeriv_poly_eval P m) z, h3, norm_mul, Complex.norm_natCast,
    mul_div_assoc] at hcau
  exact le_of_mul_le_mul_left hcau (by positivity : (0:ℝ) < (m.factorial : ℝ))

/-- `Δ(z;k) = (k!)⁻¹ ∏_{i<k} (z + i + 1)`, the explicit form of the polynomial `Δ(·;k)`. -/
private lemma bwLocal329_Delta_eq_prod (z : ℂ) (k : ℕ) :
    Delta z k = ((k.factorial : ℂ))⁻¹ * ∏ i ∈ Finset.range k, (z + ((i : ℂ) + 1)) := by
  rw [Delta, deltaPoly, Polynomial.qsmul_eq_C_mul, map_mul, Polynomial.aeval_C]
  congr 1
  · push_cast; ring
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    push_cast
    ring

/-- **AM–GM for an arithmetic progression.** `∏_{i<k} (x + i + 1) ≤ (x + (k+1)/2)^k` for
`x ≥ 0`. Proved by induction on `k`; the induction step is Bernoulli's inequality. -/
private lemma bwLocal329_prod_range_add_one_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    ∏ i ∈ Finset.range k, (x + ((i : ℝ) + 1)) ≤ (x + ((k : ℝ) + 1) / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hstep : (x + ((k : ℝ) + 1) / 2) ^ k * (x + ((k : ℝ) + 1))
        ≤ (x + ((k : ℝ) + 2) / 2) ^ (k + 1) := by
      set a : ℝ := x + ((k : ℝ) + 1) / 2 with ha
      have ha0 : 0 < a := by
        rw [ha]
        have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
        linarith
      have heq1 : x + ((k : ℝ) + 1) = a + ((k : ℝ) + 1) / 2 := by rw [ha]; ring
      have heq2 : x + ((k : ℝ) + 2) / 2 = a + 1 / 2 := by rw [ha]; ring
      rw [heq1, heq2]
      have hb : 1 + ((k : ℝ) + 1) * (1 / (2 * a)) ≤ (1 + 1 / (2 * a)) ^ (k + 1) := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (2 * a) by
          have h0 : (0:ℝ) ≤ 1 / (2 * a) := by positivity
          linarith) (k + 1)
        simpa only [Nat.cast_add, Nat.cast_one] using h
      have ha1 : a + 1 / 2 = a * (1 + 1 / (2 * a)) := by
        field_simp
      have ha2 : a ^ k * (a + ((k : ℝ) + 1) / 2)
          = a ^ (k + 1) * (1 + ((k : ℝ) + 1) * (1 / (2 * a))) := by
        rw [pow_succ]
        field_simp
      rw [ha1, mul_pow, ha2]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    calc (∏ i ∈ Finset.range k, (x + ((i : ℝ) + 1))) * (x + ((k : ℝ) + 1))
        ≤ (x + ((k : ℝ) + 1) / 2) ^ k * (x + ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ (x + ((k : ℝ) + 2) / 2) ^ (k + 1) := hstep
      _ = (x + ((↑(k + 1) : ℝ) + 1) / 2) ^ (k + 1) := by
          congr 1
          push_cast
          ring

/-- **The radius-`1` form of the bound.** For every `m`, `‖Θ(z;k,l,m)‖` is at most the supremum
of `|Δ(·;k)^l|` on the unit circle around `z`, hence
`≤ (‖z‖ + (k+3)/2)^{kl} / (k!)^l`. -/
private lemma bwLocal329_Theta_rho_one_bound (z : ℂ) (k l m : ℕ) (_hk : 1 ≤ k) :
    ‖Theta z k l m‖ ≤ (‖z‖ + ((k : ℝ) + 3) / 2) ^ (k * l) / ((k.factorial : ℝ)) ^ l := by
  rw [Theta_eq_taylor_coeff z k l m]
  have hC : ∀ w ∈ Metric.sphere z 1,
      ‖((deltaPoly k ^ l).map (algebraMap ℚ ℂ)).eval w‖
        ≤ (‖z‖ + ((k : ℝ) + 3) / 2) ^ (k * l) / ((k.factorial : ℝ)) ^ l := by
    intro w hw
    have hw' : ‖w - z‖ = 1 := by
      have h := Metric.mem_sphere.mp hw
      rwa [dist_eq_norm] at h
    have hwz : ‖w‖ ≤ ‖z‖ + 1 := by
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by rw [hw', add_comm]
    have hev : ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)).eval w = Delta w k ^ l := by
      rw [Polynomial.map_pow, Polynomial.eval_pow, Delta, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map]
    rw [hev, norm_pow]
    have hD : ‖Delta w k‖ ≤ (‖z‖ + ((k : ℝ) + 3) / 2) ^ k / ((k.factorial : ℝ)) := by
      have hprod : ‖∏ i ∈ Finset.range k, (w + ((i : ℂ) + 1))‖
          ≤ (‖z‖ + 1 + ((k : ℝ) + 1) / 2) ^ k := by
        calc ‖∏ i ∈ Finset.range k, (w + ((i : ℂ) + 1))‖
            ≤ ∏ i ∈ Finset.range k, ‖w + ((i : ℂ) + 1)‖ := Finset.norm_prod_le _ _
          _ ≤ ∏ i ∈ Finset.range k, ((‖z‖ + 1) + ((i : ℝ) + 1)) := by
              refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
              calc ‖w + ((i : ℂ) + 1)‖ ≤ ‖w‖ + ‖((i : ℂ) + 1)‖ := norm_add_le _ _
                _ = ‖w‖ + ((i : ℝ) + 1) := by
                    rw [show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by push_cast; ring]
                    rw [Complex.norm_natCast]; push_cast; ring
                _ ≤ (‖z‖ + 1) + ((i : ℝ) + 1) := by linarith
          _ ≤ ((‖z‖ + 1) + ((k : ℝ) + 1) / 2) ^ k :=
              bwLocal329_prod_range_add_one_le (‖z‖ + 1) (by positivity) k
      calc ‖Delta w k‖
          = ‖((k.factorial : ℂ))⁻¹ * ∏ i ∈ Finset.range k, (w + ((i : ℂ) + 1))‖ := by
              rw [bwLocal329_Delta_eq_prod]
        _ = ((k.factorial : ℝ))⁻¹ * ‖∏ i ∈ Finset.range k, (w + ((i : ℂ) + 1))‖ := by
              rw [norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ ((k.factorial : ℝ))⁻¹ * (‖z‖ + 1 + ((k : ℝ) + 1) / 2) ^ k :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (‖z‖ + ((k : ℝ) + 3) / 2) ^ k / ((k.factorial : ℝ)) := by
              rw [inv_mul_eq_div,
                show ‖z‖ + 1 + ((k : ℝ) + 1) / 2 = ‖z‖ + ((k : ℝ) + 3) / 2 by ring]
    calc ‖Delta w k‖ ^ l
        ≤ ((‖z‖ + ((k : ℝ) + 3) / 2) ^ k / ((k.factorial : ℝ))) ^ l :=
          pow_le_pow_left₀ (norm_nonneg _) hD l
      _ = (‖z‖ + ((k : ℝ) + 3) / 2) ^ (k * l) / ((k.factorial : ℝ)) ^ l := by
          rw [div_pow, ← pow_mul]
  have h := bwLocal329_norm_taylor_coeff_le ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)) m z
      (by norm_num : (0 : ℝ) < 1) hC
  simpa using h

/-- **The elementary numeric core.** For `b ≥ 0` and `k ≥ 1`,
`((b + (k+3)/2)·k/(e(b+k)))^k ≤ k!`. -/
private lemma bwLocal329_key_num_aux (b : ℝ) (hb : 0 ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    ((b + ((k : ℝ) + 3) / 2) * (k : ℝ) / (Real.exp 1 * ((k : ℝ) + b))) ^ k
      ≤ ((k.factorial : ℝ)) := by
  have hE : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rcases eq_or_lt_of_le hk with hk1 | hk1
  · subst hk1
    norm_num
    rw [div_le_one (by positivity)]
    nlinarith [hE, hb, mul_nonneg hb (show (0:ℝ) ≤ Real.exp 1 - 1 by linarith)]
  · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with hk2 | hk2
    · subst hk2
      norm_num
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hsum : (0:ℝ) ≤ 3 * (b + 2) + 2 * (b + 5 / 2) := by linarith
      have hsub : (0:ℝ) ≤ 3 * (b + 2) - 2 * (b + 5 / 2) := by linarith
      have hsq : (2 * (b + 5 / 2)) ^ 2 ≤ (3 * (b + 2)) ^ 2 := by
        nlinarith [mul_nonneg hsum hsub]
      have h27 : (0:ℝ) ≤ 2 * (Real.exp 1) ^ 2 - 9 := by nlinarith [hE]
      nlinarith [hsq, mul_nonneg h27 (sq_nonneg (b + 2))]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk3 : (3:ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      have hC1 : b + ((k : ℝ) + 3) / 2 ≤ (k : ℝ) + b := by linarith
      have hKb : (0:ℝ) < (k : ℝ) + b := by linarith
      have hstep : (b + ((k : ℝ) + 3) / 2) * (k : ℝ) / (Real.exp 1 * ((k : ℝ) + b))
          ≤ (k : ℝ) / Real.exp 1 := by
        have hnum : (b + ((k : ℝ) + 3) / 2) * (k : ℝ) ≤ ((k : ℝ) + b) * (k : ℝ) := by
          nlinarith [hC1, hkpos]
        have h2 : (b + ((k : ℝ) + 3) / 2) * (k : ℝ) / (Real.exp 1 * ((k : ℝ) + b))
            ≤ ((k : ℝ) + b) * (k : ℝ) / (Real.exp 1 * ((k : ℝ) + b)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h3 : ((k : ℝ) + b) * (k : ℝ) / (Real.exp 1 * ((k : ℝ) + b))
            = (k : ℝ) / Real.exp 1 := by
          field_simp
        rwa [h3] at h2
      calc ((b + ((k : ℝ) + 3) / 2) * (k : ℝ) / (Real.exp 1 * ((k : ℝ) + b))) ^ k
          ≤ ((k : ℝ) / Real.exp 1) ^ k := pow_le_pow_left₀ (by positivity) hstep k
        _ = (k : ℝ) ^ k / (Real.exp 1) ^ k := by rw [div_pow]
        _ ≤ ((k.factorial : ℝ)) := by
            have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
              simpa only [Nat.cast_mul, Nat.cast_one, mul_one] using Real.exp_nat_mul (1:ℝ) k
            have hpf := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
            rw [hexp] at hpf
            rw [div_le_iff₀ (by positivity : (0:ℝ) < (k.factorial : ℝ))] at hpf
            rw [div_le_iff₀ (by positivity : (0:ℝ) < (Real.exp 1) ^ k)]
            exact hpf.trans_eq (mul_comm _ _)

/-- **The elementary numeric core, final form.** For `b ≥ 0` and `k ≥ 1`,
`(b + (k+3)/2)^{kl} / (k!)^l ≤ (e (1 + b/k))^{kl}`. -/
private lemma bwLocal329_key_num (b : ℝ) (hb : 0 ≤ b) (k l : ℕ) (hk : 1 ≤ k) :
    (b + ((k : ℝ) + 3) / 2) ^ (k * l) / ((k.factorial : ℝ)) ^ l
      ≤ (Real.exp 1 * (1 + b / k)) ^ (k * l) := by
  have hkey := bwLocal329_key_num_aux b hb k hk
  have hEk : (0:ℝ) < (Real.exp 1 * ((k : ℝ) + b)) ^ k := by positivity
  have hmain : ((b + ((k : ℝ) + 3) / 2) * (k : ℝ)) ^ k
      ≤ ((k.factorial : ℝ)) * (Real.exp 1 * ((k : ℝ) + b)) ^ k := by
    have h := hkey
    rw [div_pow] at h
    rwa [div_le_iff₀ hEk] at h
  have hmain2 : (b + ((k : ℝ) + 3) / 2) ^ k
      ≤ ((Real.exp 1 * (1 + b / k)) ^ k) * ((k.factorial : ℝ)) := by
    have hKk : (0:ℝ) < (k : ℝ) ^ k := by positivity
    have hxe : Real.exp 1 * (1 + b / k) = Real.exp 1 * ((k : ℝ) + b) / (k : ℝ) := by
      field_simp
    rw [hxe, div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ hKk]
    have h1 : (b + ((k : ℝ) + 3) / 2) ^ k * (k : ℝ) ^ k
        = ((b + ((k : ℝ) + 3) / 2) * (k : ℝ)) ^ k := by rw [mul_pow]
    rw [h1]
    calc ((b + ((k : ℝ) + 3) / 2) * (k : ℝ)) ^ k
        ≤ ((k.factorial : ℝ)) * (Real.exp 1 * ((k : ℝ) + b)) ^ k := hmain
      _ = (Real.exp 1) ^ k * ((k : ℝ) + b) ^ k * ((k.factorial : ℝ)) := by
            rw [mul_pow]; ring
  have h2 : (b + ((k : ℝ) + 3) / 2) ^ (k * l)
      ≤ (Real.exp 1 * (1 + b / k)) ^ (k * l) * ((k.factorial : ℝ)) ^ l := by
    have h := pow_le_pow_left₀ (by positivity) hmain2 l
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    exact h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ((k.factorial : ℝ)) ^ l)]
  exact h2

/-- BW §12, Yu [33] L1.6: `|Θ(z;k,l,m)| ≤ (e(1 + |z|/k))^{kl}`. (Checked numerically on random `k ≤ 6`, `l ≤ 4`, all `m`.) -/
theorem est_Theta_yu (z : ℂ) (k l m : ℕ) (hk : 1 ≤ k) :
    ‖Theta z k l m‖ ≤ (Real.exp 1 * (1 + ‖z‖ / k)) ^ (k * l) :=
  le_trans (bwLocal329_Theta_rho_one_bound z k l m hk) (bwLocal329_key_num ‖z‖ (norm_nonneg z) k l hk)

end Work.BW

end

/- SOURCE: Submission.Work.BW.ulcm_le_three_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # `lcm(1,…,k) ≤ 3^k`  (Hanson's theorem)

This file proves Hanson's bound `lcm(1,2,…,k) ≤ 3^k` for all `k`, equivalently
`ψ(k) ≤ k log 3` for the Chebyshev function `ψ`.

The proof follows D. Hanson, *On the product of the primes*, Canad. Math. Bull. **15** (1972),
33–37, with completely elementary estimates:

* Let `syl` be Sylvester's sequence (`syl 0 = 2`, `syl (n+1) = syl n * (syl n - 1) + 1`), so that
  `syl (n+1) - 1 = syl 0 * ⋯ * syl n`.
* For `n ≥ 1` put `sylBlocks n = ∏_{i ≤ n} (n / syl i)!` and `C(n) = n! / sylBlocks n`.
  Hanson's key lemma is `lcm(1,…,n) ∣ C(n)`; it follows from Legendre's formula and the
  "floor lemma" `⌊x⌋ - ∑_{i} ⌊x / syl i⌋ ≥ 1` (`x ≥ 1`), which is proved from the Egyptian
  fraction identity `∑_{i<k} 1/syl i = 1 - 1/(syl k - 1)`.
* `log C(n) ≤ log n + log (n+1) + 1 + n * Lw n` where `Lw n = ∑_{syl i ≤ n} log (syl i)/syl i`
  (from `log n! ≤ n log n - n + log (n+1) + 1` and `log m! ≥ m log m - m + 1`).
* `Lw n ≤ 1.0783` for `1024 ≤ n < 1807` and `Lw n ≤ 1.0826` always, while `log 3 ≥ 1.0986`;
  this gives `C(n) ≤ 3^n` for `n ≥ 1024`.  The finitely many `n < 1024` are checked
  by computation.
-/

namespace Work.BW

open _root_.Finset

/-- Sylvester's sequence `2, 3, 7, 43, 1807, …`. -/
def syl : ℕ → ℕ
  | 0 => 2
  | n + 1 => syl n * (syl n - 1) + 1

@[simp] lemma syl_zero : syl 0 = 2 := rfl
@[simp] lemma syl_succ (n : ℕ) : syl (n + 1) = syl n * (syl n - 1) + 1 := rfl

lemma syl_two_le : ∀ n : ℕ, 2 ≤ syl n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
      rw [syl_succ]
      have h1 : 1 ≤ syl n - 1 := by omega
      have h2 : 1 ≤ syl n * (syl n - 1) := by
        have : 0 < syl n * (syl n - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      omega

lemma syl_mono : Monotone syl := by
  apply monotone_nat_of_le_succ
  intro n
  rw [syl_succ]
  have h1 : 1 ≤ syl n - 1 := by have := syl_two_le n; omega
  have h2 : syl n ≤ syl n * (syl n - 1) := by
    calc syl n = syl n * 1 := (mul_one _).symm
      _ ≤ syl n * (syl n - 1) := Nat.mul_le_mul_left _ h1
  omega

lemma syl_ge (n : ℕ) : n + 2 ≤ syl n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [syl_succ]
      have h3 : syl n ≤ syl n * (syl n - 1) := by
        have h1 : 1 ≤ syl n - 1 := by have := syl_two_le n; omega
        calc syl n = syl n * 1 := (mul_one _).symm
          _ ≤ syl n * (syl n - 1) := Nat.mul_le_mul_left _ h1
      omega

lemma syl_lt_of_lt {i k : ℕ} (h : i < k) : syl i < syl k := by
  have hstep : syl i < syl (i + 1) := by
    rw [syl_succ]
    have h1 : 1 ≤ syl i - 1 := by have := syl_two_le i; omega
    have h2 : syl i ≤ syl i * (syl i - 1) := by
      calc syl i = syl i * 1 := (mul_one _).symm
        _ ≤ syl i * (syl i - 1) := Nat.mul_le_mul_left _ h1
    omega
  exact lt_of_lt_of_le hstep (syl_mono (by omega))

/-- The product of the first `k` Sylvester numbers is `syl k - 1`. -/
lemma syl_prod (k : ℕ) : (∏ i ∈ Finset.range k, syl i) = syl k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, syl_succ]
      have h := syl_two_le k
      have : (syl k - 1) * syl k = syl k * (syl k - 1) := mul_comm _ _
      omega

/-- `syl i` divides `syl k - 1` for `i < k`. -/
lemma syl_dvd_pred {i k : ℕ} (h : i < k) : syl i ∣ syl k - 1 := by
  rw [← syl_prod k]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

/-- `syl k ≡ 1` mod `syl i` for `i < k`. -/
lemma syl_mod {i k : ℕ} (h : i < k) : syl k % syl i = 1 := by
  have hd := syl_dvd_pred h
  obtain ⟨q, hq⟩ := hd
  have h2 : 1 < syl i := by have := syl_two_le i; omega
  have hk : 1 ≤ syl k := by have := syl_two_le k; omega
  have hq' : syl k = syl i * q + 1 := by omega
  rw [hq', Nat.add_mod, Nat.mul_mod_right]
  simp [Nat.mod_eq_of_lt h2]

/-- The reciprocal sum identity for the Sylvester sequence. -/
lemma syl_sum_inv (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℚ) / syl i) = 1 - 1 / (syl k - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 ≤ syl k := syl_two_le k
      have hsk1 : (syl k : ℚ) - 1 ≠ 0 := by
        have : (2:ℚ) ≤ (syl k : ℚ) := by exact_mod_cast h2
        intro h; linarith
      have hcast : ((syl (k+1) : ℕ) : ℚ) - 1 = (syl k : ℚ) * ((syl k : ℚ) - 1) := by
        rw [syl_succ]
        push_cast [Nat.cast_sub (show 1 ≤ syl k by omega)]
        ring
      rw [hcast]
      field_simp
      ring

lemma syl_sum_inv_lt_one (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℚ) / syl i) < 1 := by
  rw [syl_sum_inv]
  have h2 : 2 ≤ syl k := syl_two_le k
  have : (0:ℚ) < (syl k : ℚ) - 1 := by
    have : (2:ℚ) ≤ (syl k : ℚ) := by exact_mod_cast h2
    linarith
  rw [sub_lt_iff_lt_add]
  have hpos : 0 < 1 / ((syl k : ℚ) - 1) := by positivity
  linarith

/-! ## Hanson's multinomial-type integer and the logarithmic weight `Lw` -/

/-- `∏_{i ≤ n} (n / syl i)!` (Hanson's multinomial-type integer `n!/…`). -/
def sylBlocks (n : ℕ) : ℕ := ∏ i ∈ Finset.range (n + 1), Nat.factorial (n / syl i)

/-- `Lw n = ∑_{syl i ≤ n} log (syl i) / syl i`. -/
noncomputable def Lw (n : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range (n + 1)).filter (fun i => syl i ≤ n), Real.log (syl i) / (syl i)

/-! ## Elementary factorial estimates -/

lemma log_one_add_le (t : ℝ) (ht : 0 < t) : Real.log (1 + t) ≤ t := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + t by linarith)
  linarith

lemma le_log_one_add (t : ℝ) (ht : 0 < t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 + t) by positivity)
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one] at h
  have h2 : 1 / (1 + t) - 1 = -(t / (1 + t)) := by field_simp; ring
  rw [h2] at h
  linarith

lemma factorial_eq_prod (n : ℕ) : n.factorial = ∏ i ∈ Finset.range n, (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih]; ring

/-- `∑_{i<n} log (i+1) ≤ (n+1) log (n+1) - n`. -/
lemma log_sum_range_le (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.log ((i : ℝ) + 1)) ≤ (n + 1 : ℝ) * Real.log (n + 1) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have ih' := ih
      have h2 : ((n:ℝ) + 2) / ((n:ℝ) + 1) = 1 + 1/((n:ℝ)+1) := by field_simp; ring
      have h3 : (1/((n:ℝ)+1)) / (1 + 1/((n:ℝ)+1)) ≤ Real.log (1 + 1/((n:ℝ)+1)) :=
        le_log_one_add (1/((n:ℝ)+1)) (by positivity)
      rw [← h2] at h3
      have h4 : 1/((n:ℝ)+2) ≤ Real.log (((n:ℝ)+2)/((n:ℝ)+1)) := by
        have h5 : (1/((n:ℝ)+1)) / (((n:ℝ)+2)/((n:ℝ)+1)) = 1/((n:ℝ)+2) := by
          field_simp
        linarith [h3, h5]
      have h6 : 1 ≤ ((n:ℝ)+2) * (Real.log ((n:ℝ)+2) - Real.log ((n:ℝ)+1)) := by
        rw [Real.log_div (by positivity) (by positivity)] at h4
        have hmul := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ (n:ℝ)+2 by positivity)
        have he : ((n:ℝ)+2) * (1/((n:ℝ)+2)) = 1 := by field_simp
        linarith [hmul, he]
      push_cast
      have hcast3 : (↑n + 1 + 1 : ℝ) = ↑n + 2 := by ring
      rw [hcast3]
      nlinarith [ih', h6]

/-- `log n! ≤ (n+1) log (n+1) - n`. -/
lemma log_factorial_le (n : ℕ) : Real.log (n.factorial) ≤ (n + 1 : ℝ) * Real.log (n + 1) - n := by
  have h := log_sum_range_le n
  rw [factorial_eq_prod, Nat.cast_prod, Real.log_prod]
  · push_cast
    exact h
  · intro i _; positivity

/-- `log n! ≤ n log n - n + log (n+1) + 1` for `n ≥ 1`. -/
lemma log_factorial_le' (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ (n:ℝ) * Real.log n - n + Real.log (n + 1) + 1 := by
  have h := log_factorial_le n
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have h2 : ((n:ℝ)+1) * Real.log ((n:ℝ)+1) ≤
      (n:ℝ) * Real.log n + Real.log ((n:ℝ)+1) + 1 := by
    have hlog : ((n:ℝ)+1) * Real.log ((n:ℝ)+1)
        = (n:ℝ) * Real.log ((n:ℝ)+1) + Real.log ((n:ℝ)+1) := by ring
    rw [hlog]
    have h3 : (n:ℝ) * Real.log ((n:ℝ)+1) ≤ (n:ℝ) * Real.log n + 1 := by
      have h4 := log_one_add_le (1/(n:ℝ)) (by positivity)
      have hq : 1 + 1/(n:ℝ) = ((n:ℝ)+1)/(n:ℝ) := by field_simp; try ring
      rw [hq] at h4
      rw [Real.log_div (by positivity) (by positivity)] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hn')
      have he : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
      linarith [h5, he]
    linarith [h3]
  linarith [h, h2]

/-- `∑_{i<m} log (i+1) ≥ m log m - m + 1` for `m ≥ 1`. -/
lemma log_factorial_ge_sum (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m + 1 ≤ (∑ i ∈ Finset.range m, Real.log ((i:ℝ)+1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  induction j with
  | zero => norm_num
  | succ j ih =>
      rw [Finset.sum_range_succ]
      have ih' : ((j:ℝ)+1) * Real.log ((j:ℝ)+1) - ((j:ℝ)+1) + 1 ≤
          ∑ i ∈ range (j+1), Real.log ((i:ℝ)+1) := by
        have h := ih (by omega)
        push_cast at h
        exact h
      have hcast3 : (((j:ℝ)+1)+1) = ((j:ℝ)+2) := by ring
      have hmul : ((j:ℝ)+1) * (Real.log ((j:ℝ)+2) - Real.log ((j:ℝ)+1)) ≤ 1 := by
        have hlog : Real.log ((j:ℝ)+2) - Real.log ((j:ℝ)+1)
            = Real.log (((j:ℝ)+2)/((j:ℝ)+1)) := by
          rw [Real.log_div (by positivity) (by positivity)]
        rw [hlog]
        have hx : (0:ℝ) < ((j:ℝ)+2)/((j:ℝ)+1) := by positivity
        have h := Real.log_le_sub_one_of_pos hx
        have hsub : ((j:ℝ)+2)/((j:ℝ)+1) - 1 = 1/((j:ℝ)+1) := by
          field_simp
          try ring
        rw [hsub] at h
        have hm2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (j:ℝ)+1 by positivity)
        have he : ((j:ℝ)+1) * (1/((j:ℝ)+1)) = 1 := by field_simp
        linarith [hm2, he]
      have hstep : ((j:ℝ)+1) * Real.log ((j:ℝ)+2) ≤ ((j:ℝ)+1) * Real.log ((j:ℝ)+1) + 1 := by
        linarith [hmul]
      push_cast
      rw [hcast3]
      nlinarith [ih', hstep]

/-- `log m! ≥ m log m - m + 1` for `m ≥ 1`. -/
lemma log_factorial_ge (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m + 1 ≤ Real.log m.factorial := by
  have h := log_factorial_ge_sum m hm
  rw [factorial_eq_prod, Nat.cast_prod, Real.log_prod]
  · push_cast
    exact h
  · intro i _; positivity


/-! ## Inlined results of delegated sub-lemmas (Hanson's divisibility, and the Sylvester `Lw` bounds)

The following two blocks are `Work.BW.syl_divisibility` and `Work.BW.bwLocal330_syl_log_facts`, proved in
`Submission/Work/BW/syl_divisibility.lean` and `Submission/Work/BW/bwLocal330_syl_log_facts.lean`.
They cannot be *imported* here (they import this file to get `syl`, `sylBlocks`, `Lw`), so their
proofs are inlined. -/

open _root_.Finset

lemma sylBlocks_ne_zero (n : ℕ) : sylBlocks n ≠ 0 := by
  rw [sylBlocks]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (n / syl i)

/-- **The floor lemma.** For `1 ≤ m ≤ N`, `∑_{i ≤ N} ⌊m / syl i⌋ + 1 ≤ m`.

Only the terms with `i ≤ m` can be nonzero (for `i > m` one has `m < i + 2 ≤ syl i`), so it
suffices to bound `∑_{i ≤ m} ⌊m / syl i⌋`.  Since `⌊x⌋ ≤ x` and the Egyptian-fraction identity
`∑_{i ≤ m} 1 / syl i = 1 - 1 / (syl (m+1) - 1)` holds (`syl_sum_inv`), the exact rational sum is
`m * (1 - 1 / (syl (m+1) - 1)) < m`, and an integer strictly below `m` is at most `m - 1`. -/
lemma syl_div_sum_le {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (∑ i ∈ Finset.range (N + 1), m / syl i) + 1 ≤ m := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
  have hzero : ∀ x ∈ Finset.range (N + 1), x ∉ Finset.range (m + 1) → m / syl x = 0 := by
    intro x _ hx
    simp only [Finset.mem_range, not_lt] at hx
    exact Nat.div_eq_of_lt (by have := syl_ge x; omega)
  rw [← Finset.sum_subset hsub hzero]
  have hkey : (∑ i ∈ Finset.range (m + 1), m / syl i) ≤ m - 1 := by
    have hlt : ((∑ i ∈ Finset.range (m + 1), m / syl i : ℕ) : ℚ) < (m : ℚ) := by
      have h1 : ((∑ i ∈ Finset.range (m + 1), m / syl i : ℕ) : ℚ)
          ≤ ∑ i ∈ Finset.range (m + 1), (m : ℚ) / (syl i : ℚ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => Nat.cast_div_le
      have h2 : (∑ i ∈ Finset.range (m + 1), (m : ℚ) / (syl i : ℚ))
          = (m : ℚ) * (1 - 1 / (syl (m + 1) - 1)) := by
        have hmul : (∑ i ∈ Finset.range (m + 1), (m : ℚ) / (syl i : ℚ))
            = (m : ℚ) * (∑ i ∈ Finset.range (m + 1), (1 : ℚ) / (syl i : ℚ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_one_div (m : ℚ) (syl i : ℚ)).symm
        rw [hmul]
        exact congrArg (fun x : ℚ => (m : ℚ) * x) (syl_sum_inv (m + 1))
      have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have hKpos : (0 : ℚ) < 1 / (syl (m + 1) - 1) := by
        rw [one_div_pos]
        have h2le : 2 ≤ syl (m + 1) := syl_two_le (m + 1)
        have hcast : (2 : ℚ) ≤ (syl (m + 1) : ℚ) := by exact_mod_cast h2le
        linarith
      have hmK : (0 : ℚ) < (m : ℚ) * (1 / (syl (m + 1) - 1)) := mul_pos hmpos hKpos
      have heq : (m : ℚ) * (1 - 1 / (syl (m + 1) - 1))
          = (m : ℚ) - (m : ℚ) * (1 / (syl (m + 1) - 1)) := by
        rw [mul_sub, mul_one]
      rw [h2, heq] at h1
      linarith
    have hlt' : (∑ i ∈ Finset.range (m + 1), m / syl i) < m := by exact_mod_cast hlt
    omega
  omega

/-- **Hanson's divisibility (Lemma 2 of Hanson 1972)**: `lcm(1,…,n) * ∏_{i≤n} (n / syl i)! ∣ n!`,
where `syl` is Sylvester's sequence (`syl 0 = 2`, `syl (n+1) = syl n * (syl n - 1) + 1`) and
`ulcm n = lcm(1,…,n)` (definitions in `Submission/Work/BW/ulcm_le_three_pow.lean`).

Route.  Compare `p`-adic valuations: it suffices that for every prime `p` with `p^j ≤ n`,
`(∑_{i} n / (syl i * p^j)) + 1 ≤ n / p^j`.  (Indeed `(ulcm n).factorization p = Nat.log p n`
for `ulcm k = Nat.lcmUpto k` (`Nat.factorization_lcmUpto`), `n.factorial.factorization p =
∑_{i ∈ Ico 1 b} n / p ^ i` for `b > Nat.log p n` (`Nat.factorization_factorial`), and
`Nat.factorization_prod`, `Nat.factorization_mul`, `Nat.factorization_prime_le_iff_dvd`.)

That "floor lemma" follows from the Sylvester identities `∏_{i<k} syl i = syl k - 1`,
`∑_{i<k} 1/syl i = 1 - 1/(syl k - 1)` and `syl k % syl i = 1` (`i < k`), by strong induction on
`m = n / p^j`: write `m = syl k + s` with `syl k ≤ m < syl (k+1)`; for `i < k`,
`m / syl i = (syl k - 1)/syl i + (s + 1)/syl i` (exact, using `syl k % syl i = 1`), and
`∑_{i<k} (syl k - 1)/syl i = syl k - 2`, so the induction hypothesis at `s + 1 < m` applies. -/
theorem syl_divisibility (n : ℕ) : ulcm n * sylBlocks n ∣ Nat.factorial n := by
  refine (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (ulcm_ne_zero n) (sylBlocks_ne_zero n)) (Nat.factorial_ne_zero n)).mp ?_
  intro p hp
  have hfac_ulcm : (ulcm n).factorization p = Nat.log p n := ulcm_factorization n hp
  have hfac_blocks : (sylBlocks n).factorization p
      = ∑ i ∈ Finset.range (n + 1), ((n / syl i).factorial).factorization p := by
    rw [sylBlocks, Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (n / syl i)),
      Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul (ulcm_ne_zero n) (sylBlocks_ne_zero n), Finsupp.add_apply,
    hfac_ulcm, hfac_blocks]
  have hlog : ∀ i : ℕ, Nat.log p (n / syl i) < Nat.log p n + 1 := by
    intro i
    have h := Nat.log_mono_right (b := p) (Nat.div_le_self n (syl i))
    omega
  have h1 : (∑ i ∈ Finset.range (n + 1), ((n / syl i).factorial).factorization p)
      ≤ ∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n / syl i) / p ^ j :=
    Finset.sum_le_sum fun i _ =>
      le_of_eq (Nat.factorization_factorial hp (n := n / syl i)
        (b := Nat.log p n + 1) (hlog i))
  have hinner : ∀ j : ℕ, (∑ i ∈ Finset.range (n + 1), (n / syl i) / p ^ j)
      = ∑ i ∈ Finset.range (n + 1), (n / p ^ j) / syl i := by
    intro j
    exact Finset.sum_congr rfl fun i _ => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (syl i) (p ^ j)]
  have hswap : (∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n / syl i) / p ^ j)
      = ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1),
          ∑ i ∈ Finset.range (n + 1), (n / p ^ j) / syl i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hinner j
  have hcard : (Finset.Ico 1 (Nat.log p n + 1)).card = Nat.log p n := by
    rw [Nat.card_Ico]; omega
  have h2 : Nat.log p n + ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1),
          (∑ i ∈ Finset.range (n + 1), (n / p ^ j) / syl i)
      = ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1),
          ((∑ i ∈ Finset.range (n + 1), (n / p ^ j) / syl i) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul, mul_one]
    omega
  have h3 : ∀ j ∈ Finset.Ico 1 (Nat.log p n + 1),
      (∑ i ∈ Finset.range (n + 1), (n / p ^ j) / syl i) + 1 ≤ n / p ^ j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
    have hpow : p ^ j ≤ n := by
      have hjn : n ≠ 0 := by
        rintro rfl
        simp only [Nat.log_zero_right] at hjk
        omega
      exact le_trans (Nat.pow_le_pow_right hp.pos (by omega))
        (Nat.pow_log_le_self p hjn)
    exact syl_div_sum_le (m := n / p ^ j) (N := n)
      ((Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by simpa using hpow))
      (Nat.div_le_self n (p ^ j))
  have hmain : Nat.log p n + ∑ i ∈ Finset.range (n + 1),
        ((n / syl i).factorial).factorization p
      ≤ ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ j := by
    have hadd : Nat.log p n + ∑ i ∈ Finset.range (n + 1),
          ((n / syl i).factorial).factorization p
        ≤ Nat.log p n + ∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.Ico 1 (Nat.log p n + 1), (n / syl i) / p ^ j :=
      Nat.add_le_add_left h1 _
    rw [hswap] at hadd
    rw [h2] at hadd
    exact le_trans hadd (Finset.sum_le_sum h3)
  rw [Nat.factorization_factorial hp (n := n) (b := Nat.log p n + 1) (by omega)]
  exact hmain

/-! # Numeric facts for the Sylvester weights -/


open _root_.Finset

noncomputable section

private lemma bwLocal330_syl_two_le' : ∀ n : ℕ, 2 ≤ syl n := by
  intro n
  induction n with
  | zero => show 2 ≤ 2; norm_num
  | succ n ih =>
      show 2 ≤ syl n * (syl n - 1) + 1
      have h1 : 1 ≤ syl n - 1 := by omega
      have h2 : 0 < syl n * (syl n - 1) := Nat.mul_pos (by omega) (by omega)
      omega

private lemma bwLocal330_syl_mono' : Monotone syl := by
  apply monotone_nat_of_le_succ
  intro n
  show syl n ≤ syl n * (syl n - 1) + 1
  have h1 : 1 ≤ syl n - 1 := by have := bwLocal330_syl_two_le' n; omega
  have h2 : syl n * 1 ≤ syl n * (syl n - 1) := Nat.mul_le_mul_left _ h1
  omega

private lemma bwLocal330_syl_four : syl 4 = 1807 := rfl

private lemma bwLocal330_syl_ge_1807 {i : ℕ} (hi : 4 ≤ i) : 1807 ≤ syl i := by
  have h := bwLocal330_syl_mono' hi
  rwa [bwLocal330_syl_four] at h

private lemma bwLocal330_syl_succ_cast (i : ℕ) :
    (syl (i + 1) : ℝ) = (syl i : ℝ) * ((syl i : ℝ) - 1) + 1 := by
  have h1 : 1 ≤ syl i := by have := bwLocal330_syl_two_le' i; omega
  have h : syl (i + 1) = syl i * (syl i - 1) + 1 := rfl
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub h1]
  ring

private lemma bwLocal330_syl_succ_le_sq (i : ℕ) : (syl (i + 1) : ℝ) ≤ (syl i : ℝ) ^ 2 := by
  rw [bwLocal330_syl_succ_cast i]
  have h : (2 : ℝ) ≤ (syl i : ℝ) := by exact_mod_cast bwLocal330_syl_two_le' i
  nlinarith [sq_nonneg ((syl i : ℝ) - 1)]

private lemma bwLocal330_syl_sq_le_succ (i : ℕ) : (syl i : ℝ) ^ 2 ≤ 2 * (syl (i + 1) : ℝ) := by
  rw [bwLocal330_syl_succ_cast i]
  have h : (2 : ℝ) ≤ (syl i : ℝ) := by exact_mod_cast bwLocal330_syl_two_le' i
  nlinarith [sq_nonneg ((syl i : ℝ) - 1)]

private def bwLocal330_aw (i : ℕ) : ℝ := Real.log (syl i) / (syl i : ℝ)

private lemma bwLocal330_aw_nonneg (i : ℕ) : 0 ≤ bwLocal330_aw i := by
  have h1 : (1 : ℝ) ≤ (syl i : ℝ) := by
    have := bwLocal330_syl_two_le' i
    exact_mod_cast (show (1 : ℕ) ≤ syl i by omega)
  rw [bwLocal330_aw]
  exact div_nonneg (Real.log_nonneg h1) (by linarith)

private lemma bwLocal330_aw_succ_le (i : ℕ) : bwLocal330_aw (i + 1) ≤ 4 * bwLocal330_aw i / (syl i : ℝ) := by
  have hpos : (0 : ℝ) < (syl i : ℝ) := by
    have := bwLocal330_syl_two_le' i
    exact_mod_cast (show (0 : ℕ) < syl i by omega)
  have hlog_nonneg : 0 ≤ Real.log (syl i : ℝ) := by
    apply Real.log_nonneg
    have := bwLocal330_syl_two_le' i
    exact_mod_cast (show (1 : ℕ) ≤ syl i by omega)
  have hpos' : (0 : ℝ) < (syl (i + 1) : ℝ) := by
    have := bwLocal330_syl_two_le' (i + 1)
    exact_mod_cast (show (0 : ℕ) < syl (i + 1) by omega)
  have hlog : Real.log (syl (i + 1) : ℝ) ≤ 2 * Real.log (syl i : ℝ) := by
    have h : Real.log (syl (i + 1) : ℝ) ≤ Real.log ((syl i : ℝ) ^ 2) :=
      Real.log_le_log hpos' (bwLocal330_syl_succ_le_sq i)
    rwa [Real.log_pow] at h
  have hnum : 0 ≤ Real.log (syl (i + 1) : ℝ) := by
    apply Real.log_nonneg
    have := bwLocal330_syl_two_le' (i + 1)
    exact_mod_cast (show (1 : ℕ) ≤ syl (i + 1) by omega)
  have hden_pos : 0 < (syl i : ℝ) ^ 2 / 2 := by positivity
  have hden : (syl i : ℝ) ^ 2 / 2 ≤ (syl (i + 1) : ℝ) := by linarith [bwLocal330_syl_sq_le_succ i]
  calc bwLocal330_aw (i + 1) = Real.log (syl (i + 1) : ℝ) / (syl (i + 1) : ℝ) := rfl
    _ ≤ (2 * Real.log (syl i : ℝ)) / ((syl i : ℝ) ^ 2 / 2) :=
        div_le_div₀ (by linarith) hlog hden_pos hden
    _ = 4 * bwLocal330_aw i / (syl i : ℝ) := by
        rw [bwLocal330_aw]
        field_simp
        ring

private lemma bwLocal330_aw_succ_le_half {i : ℕ} (hi : 4 ≤ i) : bwLocal330_aw (i + 1) ≤ (1 / 2) * bwLocal330_aw i := by
  have h := bwLocal330_aw_succ_le i
  have h1807 : (1807 : ℝ) ≤ (syl i : ℝ) := by
    have := bwLocal330_syl_ge_1807 hi
    exact_mod_cast this
  have haw : 0 ≤ bwLocal330_aw i := bwLocal330_aw_nonneg i
  have hstep : 4 * bwLocal330_aw i / (syl i : ℝ) ≤ (4 / 1807) * bwLocal330_aw i := by
    have h1 : 4 * bwLocal330_aw i / (syl i : ℝ) ≤ 4 * bwLocal330_aw i / 1807 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h1807
    have h2 : 4 * bwLocal330_aw i / (1807 : ℝ) = (4 / 1807) * bwLocal330_aw i := by ring
    linarith [h1, h2]
  have h3 : (4 / 1807 : ℝ) * bwLocal330_aw i ≤ (1 / 2) * bwLocal330_aw i := by nlinarith
  linarith [h, hstep, h3]

private lemma bwLocal330_log7_le : Real.log 7 ≤ (73 / 26 : ℝ) * Real.log 2 := by
  have h : (7 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 73 := by norm_num
  have hlog : (26 : ℝ) * Real.log 7 ≤ (73 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (7 : ℝ) ^ 26) h
    rwa [Real.log_pow, Real.log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 26)]
  linarith

private lemma bwLocal330_log43_le : Real.log 43 ≤ (38 / 7 : ℝ) * Real.log 2 := by
  have h : (43 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 38 := by norm_num
  have hlog : (7 : ℝ) * Real.log 43 ≤ (38 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (43 : ℝ) ^ 7) h
    rwa [Real.log_pow, Real.log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
  linarith

private lemma bwLocal330_log1807_le : Real.log 1807 ≤ (65 / 6 : ℝ) * Real.log 2 := by
  have h : (1807 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 65 := by norm_num
  have hlog : (6 : ℝ) * Real.log 1807 ≤ (65 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (1807 : ℝ) ^ 6) h
    rwa [Real.log_pow, Real.log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
  linarith

private def bwLocal330_C0 : ℝ := 0.6931471808 / 2
private def bwLocal330_C1 : ℝ := 1.0986122888 / 3
private def bwLocal330_C2 : ℝ := (73 / 26) * 0.6931471808 / 7
private def bwLocal330_C3 : ℝ := (38 / 7) * 0.6931471808 / 43
private def bwLocal330_C4 : ℝ := (65 / 6) * 0.6931471808 / 1807
private def bwLocal330_B5 : ℝ := (65 / 3) * 0.6931471808 / 3263443

private lemma bwLocal330_B5_nonneg : 0 ≤ bwLocal330_B5 := by unfold bwLocal330_B5; norm_num

private lemma bwLocal330_aw0_le : bwLocal330_aw 0 ≤ bwLocal330_C0 := by
  have h : syl 0 = 2 := rfl
  have haw : bwLocal330_aw 0 = Real.log 2 / 2 := by simp only [bwLocal330_aw, h]; norm_num
  rw [haw, bwLocal330_C0]
  linarith [Real.log_two_lt_d9]

private lemma bwLocal330_aw1_le : bwLocal330_aw 1 ≤ bwLocal330_C1 := by
  have h : syl 1 = 3 := rfl
  have haw : bwLocal330_aw 1 = Real.log 3 / 3 := by simp only [bwLocal330_aw, h]; norm_num
  rw [haw, bwLocal330_C1]
  linarith [Real.log_three_lt_d9]

private lemma bwLocal330_aw2_le : bwLocal330_aw 2 ≤ bwLocal330_C2 := by
  have h : syl 2 = 7 := rfl
  have haw : bwLocal330_aw 2 = Real.log 7 / 7 := by simp only [bwLocal330_aw, h]; norm_num
  have h1 : (73 / 26 : ℝ) * Real.log 2 ≤ (73 / 26 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  rw [haw, bwLocal330_C2]
  linarith [bwLocal330_log7_le, h1]

private lemma bwLocal330_aw3_le : bwLocal330_aw 3 ≤ bwLocal330_C3 := by
  have h : syl 3 = 43 := rfl
  have haw : bwLocal330_aw 3 = Real.log 43 / 43 := by simp only [bwLocal330_aw, h]; norm_num
  have h1 : (38 / 7 : ℝ) * Real.log 2 ≤ (38 / 7 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  rw [haw, bwLocal330_C3]
  linarith [bwLocal330_log43_le, h1]

private lemma bwLocal330_aw4_le : bwLocal330_aw 4 ≤ bwLocal330_C4 := by
  have h : syl 4 = 1807 := rfl
  have haw : bwLocal330_aw 4 = Real.log 1807 / 1807 := by simp only [bwLocal330_aw, h]; norm_num
  have h1 : (65 / 6 : ℝ) * Real.log 2 ≤ (65 / 6 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  rw [haw, bwLocal330_C4]
  linarith [bwLocal330_log1807_le, h1]

private lemma bwLocal330_aw5_le : bwLocal330_aw 5 ≤ bwLocal330_B5 := by
  have h : syl 5 = 3263443 := rfl
  have haw : bwLocal330_aw 5 = Real.log 3263443 / 3263443 := by simp only [bwLocal330_aw, h]; norm_num
  have hle : (3263443 : ℝ) ≤ (1807 : ℝ) ^ 2 := by norm_num
  have hlog : Real.log (3263443 : ℝ) ≤ 2 * Real.log 1807 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3263443) hle
    rwa [Real.log_pow] at hh
  have h1 : (65 / 6 : ℝ) * Real.log 2 ≤ (65 / 6 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  have h2 : (2 : ℝ) * Real.log 1807 ≤ (2 : ℝ) * ((65 / 6) * 0.6931471808) :=
    mul_le_mul_of_nonneg_left (by linarith [bwLocal330_log1807_le, h1]) (by norm_num)
  have h3 : Real.log (3263443 : ℝ) ≤ (65 / 3) * 0.6931471808 := by linarith
  rw [haw, bwLocal330_B5]
  linarith

private lemma bwLocal330_aw_geo (j : ℕ) : bwLocal330_aw (5 + j) ≤ bwLocal330_B5 * (1 / 2) ^ j := by
  induction j with
  | zero => simpa using bwLocal330_aw5_le
  | succ j ih =>
      have hstep : 5 + (j + 1) = (5 + j) + 1 := by omega
      rw [hstep]
      have h1 : bwLocal330_aw ((5 + j) + 1) ≤ (1 / 2) * bwLocal330_aw (5 + j) := bwLocal330_aw_succ_le_half (by omega)
      have h2 : (1 / 2) * bwLocal330_aw (5 + j) ≤ (1 / 2) * (bwLocal330_B5 * (1 / 2) ^ j) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc bwLocal330_aw ((5 + j) + 1) ≤ (1 / 2) * bwLocal330_aw (5 + j) := h1
        _ ≤ (1 / 2) * (bwLocal330_B5 * (1 / 2) ^ j) := h2
        _ = bwLocal330_B5 * (1 / 2) ^ (j + 1) := by rw [pow_succ]; ring

private lemma bwLocal330_tail_le (m : ℕ) : (∑ j ∈ Finset.range m, bwLocal330_aw (5 + j)) ≤ 2 * bwLocal330_B5 := by
  have h1 : (∑ j ∈ Finset.range m, bwLocal330_aw (5 + j)) ≤ ∑ j ∈ Finset.range m, bwLocal330_B5 * (1 / 2) ^ j :=
    Finset.sum_le_sum (fun j _ => bwLocal330_aw_geo j)
  have h2 : (∑ j ∈ Finset.range m, bwLocal330_B5 * (1 / 2) ^ j) = bwLocal330_B5 * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
  have h3 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) ≤ 2 - 2 * (1 / 2) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hpow : (0 : ℝ) < (1 / 2) ^ k := by positivity
          linarith
    have hp : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
    linarith [hgeom m]
  have h5 : bwLocal330_B5 * (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ bwLocal330_B5 * 2 :=
    mul_le_mul_of_nonneg_left h3 bwLocal330_B5_nonneg
  linarith [h1, h2, h5]

private lemma bwLocal330_prefix_le : (∑ i ∈ Finset.range 5, bwLocal330_aw i) ≤ bwLocal330_C0 + bwLocal330_C1 + bwLocal330_C2 + bwLocal330_C3 + bwLocal330_C4 := by
  have h0 := bwLocal330_aw0_le
  have h1 := bwLocal330_aw1_le
  have h2 := bwLocal330_aw2_le
  have h3 := bwLocal330_aw3_le
  have h4 := bwLocal330_aw4_le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

private def bwLocal330_K : ℝ := bwLocal330_C0 + bwLocal330_C1 + bwLocal330_C2 + bwLocal330_C3 + bwLocal330_C4 + 2 * bwLocal330_B5

private lemma bwLocal330_K_le : bwLocal330_K ≤ 1.0826 := by
  unfold bwLocal330_K bwLocal330_C0 bwLocal330_C1 bwLocal330_C2 bwLocal330_C3 bwLocal330_C4 bwLocal330_B5
  norm_num

private lemma bwLocal330_sum_le (N : ℕ) : (∑ i ∈ Finset.range N, bwLocal330_aw i) ≤ bwLocal330_K := by
  rcases le_or_gt N 5 with hN | hN
  · have hsub : Finset.range N ⊆ Finset.range 5 := Finset.range_subset_range.mpr hN
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => bwLocal330_aw_nonneg i)
    have hpre := bwLocal330_prefix_le
    have hB5 := bwLocal330_B5_nonneg
    unfold bwLocal330_K
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, N = 5 + m := ⟨N - 5, by omega⟩
    rw [Finset.sum_range_add]
    have h1 := bwLocal330_prefix_le
    have h2 := bwLocal330_tail_le m
    unfold bwLocal330_K
    linarith

/-- Numeric facts for the Sylvester weights (`Lw n = ∑_{syl i ≤ n} log (syl i)/syl i`, with `syl`
Sylvester's sequence from `Submission/Work/BW/ulcm_le_three_pow.lean`):
`1.0986 ≤ log 3 ≤ 1.0987`, `log 2 ≤ 0.6932`, and `Lw n ≤ 1.0826` for every `n`
(the first four terms give `1.07824`, then `log 1807/1807 < 0.00416`, `log 3263443/3263443 < 5·10⁻⁶`
and the tail decays doubly exponentially since `syl (i+1) ≥ syl i ^ 2 / 2`). -/
private theorem bwLocal330_syl_log_facts :
    (1.0986 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.0987 ∧ Real.log 2 ≤ 0.6932 ∧
      (∀ n : ℕ, Lw n ≤ 1.0826) := by
  refine ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9],
    by linarith [Real.log_two_lt_d9], ?_⟩
  intro n
  have hle : Lw n ≤ ∑ i ∈ Finset.range (n + 1), bwLocal330_aw i := by
    unfold Lw
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => ?_)
    exact bwLocal330_aw_nonneg i
  exact le_trans hle (le_trans (bwLocal330_sum_le (n + 1)) bwLocal330_K_le)

end


/-! ## Inlined proofs of the delegated numeric sub-lemmas -/

/-- `x ↦ (log x)^2 / x` is antitone for `x ≥ exp 2`.

This is the key monotonicity: on `[exp 2, ∞)` the derivative `log x (2 - log x)/x^2`
is nonpositive.  We instead derive it from `Real.log_div_sqrt_antitoneOn` for
`g x = log x / √x`: for `x > 0`, `(log x)^2 / x = (log x / √x)^2`, and the square of
a nonnegative antitone function is antitone. -/
lemma logsq_div_antitoneOn :
    AntitoneOn (fun x : ℝ => (Real.log x) ^ 2 / x) (Set.Ici (Real.exp 2)) := by
  intro x hx y hy hxy
  have hx2 : Real.exp 2 ≤ x := hx
  have hy2 : Real.exp 2 ≤ y := hy
  have hxpos : 0 < x := (Real.exp_pos 2).trans_le hx2
  have hypos : 0 < y := (Real.exp_pos 2).trans_le hy2
  have hlogy : 0 ≤ Real.log y := by
    have h2 : 2 ≤ Real.log y := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hy2
    linarith
  have hgy : 0 ≤ Real.log y / Real.sqrt y :=
    div_nonneg hlogy (Real.sqrt_nonneg y)
  have hg : Real.log y / Real.sqrt y ≤ Real.log x / Real.sqrt x :=
    Real.log_div_sqrt_antitoneOn hx2 hy2 hxy
  have hsq : (Real.log y / Real.sqrt y) ^ 2 ≤ (Real.log x / Real.sqrt x) ^ 2 := by
    have := mul_self_le_mul_self hgy hg
    simpa [pow_two] using this
  have hyeq : (Real.log y) ^ 2 / y = (Real.log y / Real.sqrt y) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hypos.le]
  have hxeq : (Real.log x) ^ 2 / x = (Real.log x / Real.sqrt x) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hxpos.le]
  simpa only [hyeq, hxeq] using hsq

/-- For `n ≥ 2^20`, the function `x ↦ (log x)^2 / x` is at most its value at `2^20`:
`2^20 * (log n)^2 ≤ n * (log 2^20)^2`. -/
theorem logsq_le_of_ge_N (n : ℕ) (hn : 1048576 ≤ n) :
    (1048576 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) * (Real.log 1048576) ^ 2 := by
  have hNpos : (0 : ℝ) < 1048576 := by norm_num
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 1048576 := by norm_num
    exact this.trans_le (by exact_mod_cast hn)
  -- `log 2^20 = 20 log 2 ≥ 2`, hence `2^20 ≥ exp 2` and also `n ≥ exp 2`.
  have hlogN : Real.log 1048576 = 20 * Real.log 2 := by
    rw [show (1048576 : ℝ) = 2 ^ 20 by norm_num, Real.log_pow]
    norm_num
  have hN2 : (2 : ℝ) ≤ Real.log 1048576 := by
    rw [hlogN]; nlinarith [Real.log_two_gt_d9]
  have hexp2N : Real.exp 2 ≤ (1048576 : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mp hN2
  have hexp2n : Real.exp 2 ≤ (n : ℝ) := hexp2N.trans (by exact_mod_cast hn)
  have hle : (Real.log n) ^ 2 / n ≤ (Real.log 1048576) ^ 2 / 1048576 :=
    logsq_div_antitoneOn hexp2N hexp2n (by exact_mod_cast hn)
  rw [div_le_div_iff₀ hnpos hNpos] at hle
  linarith [hle]

/-- Tangent-line bound at `N = 2^20`: for `n ≥ N`, `log n ≤ log N + n/N - 1 ≤ (log N)·(n/N)`. -/
theorem log_le_logN_mul (n : ℕ) (hn : 1048576 ≤ n) :
    Real.log n ≤ Real.log 1048576 * ((n : ℝ) / 1048576) := by
  have hNpos : (0 : ℝ) < 1048576 := by norm_num
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  -- tangent-line (concavity) bound for `log` at `x = n / N`
  have hx : (0 : ℝ) < (n : ℝ) / 1048576 := by positivity
  have ht := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (ne_of_gt hnpos) (ne_of_gt hNpos)] at ht
  -- `log N ≥ 1` since `N = 2^20 = exp(log 2)^20` and `log 2 > 0.69`
  have hlogN : (1 : ℝ) ≤ Real.log 1048576 := by
    have h2 : (1048576 : ℝ) = 2 ^ 20 := by norm_num
    rw [h2, Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  -- `n / N ≥ 1`
  have hB : (1 : ℝ) ≤ (n : ℝ) / 1048576 := by
    rw [le_div_iff₀ hNpos]
    have : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- `(log N + n/N - 1) ≤ (log N)·(n/N)` because `(log N - 1)(n/N - 1) ≥ 0`
  have hprod : 0 ≤ (Real.log 1048576 - 1) * ((n : ℝ) / 1048576 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [ht, hprod]

/-- Tangent-line (concavity) bound for the logarithm at the point `4096`:
for every `x > 0`, `log x ≤ log 4096 + (x - 4096) / 4096`.
This follows from `Real.log_le_sub_one_of_pos` applied to `x / 4096`. -/
lemma log_le_log4096_add {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ Real.log 4096 + (x - 4096) / 4096 := by
  have h4096 : (4096 : ℝ) ≠ 0 := by norm_num
  have h := Real.log_le_sub_one_of_pos (x := x / 4096) (by positivity)
  rw [Real.log_div (ne_of_gt hx) h4096] at h
  have hx' : x / 4096 - 1 = (x - 4096) / 4096 := by ring
  linarith [h, hx']

theorem num_regime1 (n : ℕ) (hn : 4096 ≤ n) :
    6 * Real.log n + Real.log (n + 1) + 1 + 1.0826 * n ≤ n * Real.log 3 := by
  have hnR : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : Real.log n ≤ Real.log 4096 + ((n : ℝ) - 4096) / 4096 :=
    log_le_log4096_add hnpos
  have h2 : Real.log (n + 1) ≤ Real.log 4096 + ((n : ℝ) + 1 - 4096) / 4096 := by
    have h := log_le_log4096_add (x := (n : ℝ) + 1) hn1pos
    simpa using h
  have hlog4096 : Real.log 4096 = 12 * Real.log 2 := by
    have h : (4096 : ℝ) = 2 ^ 12 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have h4 : Real.log 4096 ≤ 8.3184 := by
    rw [hlog4096]
    have hlt := Real.log_two_lt_d9
    nlinarith
  have h5 : (1.0986122885 : ℝ) ≤ Real.log 3 := le_of_lt Real.log_three_gt_d9
  -- The linear part: substitute the two tangent bounds and the bound on `log 4096`.
  have hmain : 6 * Real.log n + Real.log (n + 1) + 1 + 1.0826 * n
      ≤ (n : ℝ) * 1.0986122885 := by
    linarith [h1, h2, h4, hnR]
  -- Multiply the lower bound on `log 3` by the nonnegative factor `n`.
  have hmult : (n : ℝ) * 1.0986122885 ≤ (n : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_left h5 (le_of_lt hnpos)
  linarith [hmain, hmult]

/-- For `n < 3263443 = syl 5`, at most `5` Sylvester terms are `≤ n`:
`#{i ≤ n : syl i ≤ n} ≤ 5`.
Route: the filtered set is a subset of `Finset.range 5`, since `syl i ≤ n` with `i ≥ 5` gives
`syl 5 ≤ syl i ≤ n` by `Work.BW.syl_mono`, contradicting `n < 3263443 = syl 5` (`syl 5` is `rfl`). -/
theorem syl_card_le_five (n : ℕ) (hn : n < 3263443) :
    ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card ≤ 5 := by
  have hsyl5 : syl 5 = 3263443 := by decide
  calc ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card
      ≤ (Finset.range 5).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        simp only [Finset.mem_range]
        by_contra hcon
        have h5i : 5 ≤ i := by omega
        have hle : syl 5 ≤ syl i := syl_mono h5i
        omega
    _ = 5 := Finset.card_range 5

open _root_.Finset

/-- `2 ^ i ≤ syl i` for every `i`: from `syl_prod`, `syl i - 1 = ∏_{j<i} syl j ≥ ∏_{j<i} 2 = 2^i`. -/
lemma syl_two_pow_le (i : ℕ) : 2 ^ i ≤ syl i := by
  have hprod : (∏ j ∈ Finset.range i, syl j) = syl i - 1 := syl_prod i
  have h2 : 2 ^ i ≤ ∏ j ∈ Finset.range i, syl j := by
    calc 2 ^ i = ∏ _j ∈ Finset.range i, (2 : ℕ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range i, syl j := Finset.prod_le_prod' (fun j _ => syl_two_le j)
  omega

/-- The number of Sylvester terms `≤ n` is at most `log₂ n + 1`:
`#{i ≤ n : syl i ≤ n} ≤ log n / log 2 + 1`.
Route: from `Work.BW.syl_prod`, `syl i - 1 = ∏_{j<i} syl j ≥ 2^i` (`syl_two_le`), so `2^i ≤ syl i` for
all `i`.  Hence any `i` in the filtered set satisfies `2^i ≤ n` (or `i = 0`), i.e. `i ≤ Nat.floor (log n / log 2)`;
the filtered set is contained in `Finset.range (Nat.floor (Real.log n / Real.log 2) + 1)`
(`Nat.le_floor`), and `Nat.floor_le`. -/
theorem syl_card_le_log (n : ℕ) :
    (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  set S := (Finset.range (n + 1)).filter (fun i => syl i ≤ n) with hS
  set m := Nat.floor (Real.log n / Real.log 2) with hm
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro i hi
    rw [hS, Finset.mem_filter] at hi
    obtain ⟨hirange, hsyl⟩ := hi
    rw [Finset.mem_range] at hirange ⊢
    have h2i : 2 ^ i ≤ syl i := syl_two_pow_le i
    have hle : (2 : ℝ) ^ i ≤ (n : ℝ) := by
      have : ((2 ^ i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans h2i hsyl
      simpa using this
    have hlog : ((i : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ i) hle
      rwa [Real.log_pow] at h
    have hile : ((i : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      linarith
    have : i ≤ m := by
      rw [hm]
      exact Nat.le_floor hile
    omega
  have hcard_nat : S.card ≤ m + 1 := by
    simpa using Finset.card_le_card hsub
  have hcard : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
    have h : ((S.card : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    push_cast at h
    linarith
  have hmle : (m : ℝ) ≤ Real.log n / Real.log 2 := by
    apply Nat.floor_le
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [Real.log_zero]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (le_of_lt hlog2pos)
  linarith

/-- Numeric inequality for the regime `n ≥ 2^20 = 1048576`:
`(log n)^2 / log 2 + 2 log n + log (n+1) + 1 + 1.0826 n ≤ n log 3`.
Route: put `N = 1048576 = 2^20`, `u = log N = 20 log 2`, `t = n/N ≥ 1`.
(a) `x ↦ (log x)^2/x` is antitone on `[N,∞)`: the step `n (log (n+1))^2 ≤ (n+1) (log n)^2` follows
from `log (n+1) ≤ log n + 1/n` and `log n ≥ 13`; conclude `(log n)^2 / n ≤ u^2 / N`.
(b) tangent bound at `N`: `log n ≤ u + t - 1 ≤ u t` and `log (n+1) + 1 ≤ (u+1) t + 1/N`.
Then the LHS is `≤ t (u^2/log 2 + 3u + 1 + 1/N)`, and `u ≤ 13.864`, `u^2/log 2 = 400 log 2 ≤ 277.28`,
so `u^2/log 2 + 3u + 1 + 1/N ≤ 0.016 · N`; hence LHS `≤ 0.016 n ≤ n (log 3 - 1.0826)`
(`Real.log_three_gt_d9`, `Real.log_two_lt_d9`). -/
theorem num_regime2 (n : ℕ) (hn : 1048576 ≤ n) :
    (Real.log n) ^ 2 / Real.log 2 + 2 * Real.log n + Real.log (n + 1) + 1 + 1.0826 * n
      ≤ n * Real.log 3 := by
  have hNpos : (0:ℝ) < 1048576 := by norm_num
  have hnR : (1048576:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  have hnnonneg : (0:ℝ) ≤ (n:ℝ) := le_of_lt hnpos
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2half : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlog2one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at this; linarith
  have hlogN : Real.log (1048576:ℝ) = 20 * Real.log 2 := by
    have h : (1048576:ℝ) = (2:ℝ)^20 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hu_le : Real.log (1048576:ℝ) ≤ 20 := by rw [hlogN]; nlinarith [hlog2one]
  have hu_nonneg : 0 ≤ Real.log (1048576:ℝ) := by rw [hlogN]; positivity
  have hu_sq_le : (Real.log (1048576:ℝ))^2 ≤ 400 := by nlinarith [hu_le, hu_nonneg]
  have hlogmono : Real.log (1048576:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnR
  have hLn_ge : (10:ℝ) ≤ Real.log (n:ℝ) := by
    rw [hlogN] at hlogmono; nlinarith [Real.log_two_gt_d9, hlogmono]
  have hlogNP2 := logsq_le_of_ge_N n hn
  have htan := log_le_logN_mul n hn
  have h1 : (Real.log n)^2 / Real.log 2 ≤ 2*(Real.log n)^2 := by
    rw [div_le_iff₀ hlog2pos]; nlinarith [sq_nonneg (Real.log n)]
  have h2 : Real.log (n+1) ≤ 2 * Real.log n := by
    have hle : Real.log ((n:ℝ)+1) ≤ Real.log (2*(n:ℝ)) := by
      apply Real.log_le_log (by positivity)
      linarith
    rw [Real.log_mul (by norm_num) (ne_of_gt hnpos)] at hle
    have hlog2L : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h3 : (1:ℝ) ≤ Real.log (n:ℝ)/10 := by linarith
  have h4 : (Real.log n)^2 ≤ 400 * ((n:ℝ)/1048576) := by
    have step1 : (n:ℝ) * (Real.log (1048576:ℝ))^2 ≤ 400 * (n:ℝ) := by
      calc (n:ℝ) * (Real.log (1048576:ℝ))^2 ≤ (n:ℝ) * 400 :=
            mul_le_mul_of_nonneg_left hu_sq_le hnnonneg
        _ = 400 * (n:ℝ) := by ring
    have hNL : (1048576:ℝ) * (Real.log n)^2 ≤ 400 * (n:ℝ) := le_trans hlogNP2 step1
    have hNL' : (Real.log n)^2 * (1048576:ℝ) ≤ 400 * (n:ℝ) := by
      calc (Real.log n)^2 * (1048576:ℝ) = (1048576:ℝ) * (Real.log n)^2 := by ring
        _ ≤ 400 * (n:ℝ) := hNL
    have hdiv : (Real.log n)^2 ≤ 400 * (n:ℝ) / 1048576 := (le_div_iff₀ hNpos).mpr hNL'
    calc (Real.log n)^2 ≤ 400 * (n:ℝ) / 1048576 := hdiv
      _ = 400 * ((n:ℝ)/1048576) := by ring
  have h5 : Real.log (n:ℝ) ≤ 20 * ((n:ℝ)/1048576) := by
    have ht : (0:ℝ) ≤ (n:ℝ)/1048576 := by positivity
    have := mul_le_mul_of_nonneg_right hu_le ht
    linarith [htan, this]
  have hNnum : (882:ℝ)/1048576 ≤ 0.016 := by norm_num
  have ht : (0:ℝ) ≤ (n:ℝ)/1048576 := by positivity
  have hlog3 : (1.0986122885:ℝ) < Real.log 3 := Real.log_three_gt_d9
  nlinarith [h1, h2, h3, h4, h5, hNnum, ht, hnnonneg, hlog3]

open _root_.Finset

/-- Numeric inequality for the main estimate: for `n ≥ 4096`,
`bwLocal330_K * log n + log n + log (n+1) + 1 + 1.0826 n ≤ n * log 3`, where `bwLocal330_K = #{i ≤ n : syl i ≤ n}` is the
number of Sylvester terms `syl i ≤ n` (`syl` is defined in
`Submission/Work/BW/ulcm_le_three_pow.lean`: `syl 0 = 2`, `syl (n+1) = syl n * (syl n - 1) + 1`).

Route.  `bwLocal330_K ≤ 5` for `n < 3263443` (since `syl 0,1,2,3,4 = 2,3,7,43,1807` and `syl 5 = 3263443`), and
in general `bwLocal330_K ≤ log₂ n + 1` because `syl i ≥ 2 ^ (i-1)` for `i ≥ 1`.  Hence it suffices to prove
`5 log n + log n + log (n+1) + 1 + 1.0826 n ≤ n log 3` on `[4096, 3263443)` and
`(log₂ n + 1) log n + log n + log (n+1) + 1 + 1.0826 n ≤ n log 3` for `n ≥ 3263443`; in both regimes
the gap `n log 3 - (… )` has a positive increment, so a single check at the left endpoint of each
regime suffices, using only `log 2 ≤ 0.6932` and `log 3 ≥ 1.0986`
(`Real.log_le_iff_le_exp`, `Real.sum_le_exp_of_nonneg`, `Real.log_two_lt_d9` may help). -/
theorem num_syl_ineq (n : ℕ) (hn : 4096 ≤ n) :
    (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) * Real.log n
      + Real.log n + Real.log (n + 1) + 1 + n * 1.0826 ≤ n * Real.log 3 := by
  set bwLocal330_K : ℕ := ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card with hK
  have hn1 : 1 ≤ n := by omega
  have hlogpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rcases lt_or_ge n 1048576 with hlt | hge
  · -- regime 1: `bwLocal330_K ≤ 5`
    have hK5 : bwLocal330_K ≤ 5 := syl_card_le_five n (by omega)
    have hK5r : (bwLocal330_K : ℝ) ≤ 5 := by exact_mod_cast hK5
    have hmul : (bwLocal330_K : ℝ) * Real.log n ≤ 5 * Real.log n :=
      mul_le_mul_of_nonneg_right hK5r hlogpos
    have hr := num_regime1 n hn
    linarith [hmul, hr]
  · -- regime 2: `bwLocal330_K ≤ log₂ n + 1`
    have hKl : (bwLocal330_K : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
      rw [hK]; exact syl_card_le_log n
    have hmul : (bwLocal330_K : ℝ) * Real.log n ≤ (Real.log n / Real.log 2 + 1) * Real.log n :=
      mul_le_mul_of_nonneg_right hKl hlogpos
    have hr := num_regime2 n hge
    have hid : (Real.log n / Real.log 2 + 1) * Real.log n
        = (Real.log n) ^ 2 / Real.log 2 + Real.log n := by ring
    linarith [hmul, hr, hid.le, hid.ge]


/-! ## Inlined proof of the delegated entropy (size) bound -/

/-! # Notation for the Sylvester entropy bound

The index set `Kset n = {i ≤ n : syl i ≤ n}` (an initial segment of `ℕ`, since `syl` is strictly
increasing) and the floor sum `Ssum n = ∑_{i ∈ Kset n} n / syl i` that the proof of
`Work.BW.syl_entropy_bound` controls. -/


open _root_.Finset

/-- The index set `{i ≤ n : syl i ≤ n}`. -/
def Kset (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun i => syl i ≤ n)

/-- `Ssum n = ∑_{i ∈ Kset n} n / syl i`. -/
def Ssum (n : ℕ) : ℕ := ∑ i ∈ Kset n, n / syl i

@[simp] lemma mem_Kset {n i : ℕ} : i ∈ Kset n ↔ i ≤ n ∧ syl i ≤ n := by
  simp [Kset, Nat.lt_succ_iff]

lemma Lw_eq_Kset (n : ℕ) :
    Lw n = ∑ i ∈ Kset n, Real.log (syl i) / (syl i) := rfl

/-- `Kset n` is downward closed. -/
lemma Kset_downclosed {n i j : ℕ} (hi : i ∈ Kset n) (hj : j ≤ i) : j ∈ Kset n := by
  rw [mem_Kset] at hi ⊢
  exact ⟨le_trans hj hi.1, le_trans (syl_mono hj) hi.2⟩

/-! # The logarithm of `sylBlocks`

`sylBlocks n = ∏_{i ≤ n} (n / syl i)!` is a product over *all* indices `i ≤ n`, while the sum in
`Work.BW.Lw` runs only over `Kset n = {i ≤ n : syl i ≤ n}`.  The two agree because the extra
factors are trivial: if `syl i > n` then `n / syl i = 0` and `0! = 1`, so `log 1 = 0`.

This file records that identity:

  `log (sylBlocks n) = ∑_{i ∈ Kset n} log ((n / syl i)!)`. -/


open _root_.Finset

lemma log_sylBlocks_eq (n : ℕ) :
    Real.log (sylBlocks n : ℝ) = ∑ i ∈ Kset n, Real.log ((n / syl i).factorial : ℝ) := by
  -- every factor of the product is a nonzero (real) factorial
  have hpos : ∀ i : ℕ, ((n / syl i).factorial : ℝ) ≠ 0 := fun i => by
    exact_mod_cast Nat.factorial_ne_zero (n / syl i)
  -- rewrite `sylBlocks` as a product of real factorials
  have hcast : (sylBlocks n : ℝ) = ∏ i ∈ Finset.range (n + 1),
      ((n / syl i).factorial : ℝ) := by
    rw [sylBlocks, Nat.cast_prod]
  -- turn the log of the product into a sum of logs
  rw [hcast, Real.log_prod (fun i _ => hpos i)]
  -- and drop the terms with `syl i > n`, which are `log 1 = 0`
  refine (Finset.sum_subset ?hsub ?hzero).symm
  · intro x hx
    rw [Kset, Finset.mem_filter] at hx
    exact hx.1
  · intro x hx hxn
    rw [Finset.mem_range, Nat.lt_succ_iff] at hx
    have hsyl : n < syl x := by
      by_contra hcon
      exact hxn (by
        rw [Kset, Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hx), not_lt.mp hcon⟩)
    rw [Nat.div_eq_of_lt hsyl, Nat.factorial_zero, Nat.cast_one, Real.log_one]

lemma per_term_log_factorial (n i : ℕ) (hi : i ∈ Kset n) :
    ((n / syl i : ℕ) : ℝ) * (Real.log n - Real.log (syl i))
      - ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ))
      - ((n / syl i : ℕ) : ℝ) + 1
    ≤ Real.log ((n / syl i).factorial : ℝ) := by
  rw [mem_Kset] at hi
  obtain ⟨hin, hsin⟩ := hi
  have hspos : (0:ℕ) < syl i := by have := syl_two_le i; omega
  have hm1 : 1 ≤ n / syl i := by
    rw [Nat.one_le_div_iff hspos]; exact hsin
  set m := n / syl i with hm
  set x := (n:ℝ)/(syl i:ℝ) with hx
  have hmpos : (0:ℝ) < (m:ℝ) := by
    have : (0:ℕ) < m := by omega
    exact_mod_cast this
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmpos
  have hnne : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsne : ((syl i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxne : x ≠ 0 := by rw [hx]; exact div_ne_zero hnne hsne
  have hxm : (m:ℝ) ≤ x := by rw [hx, hm]; exact Nat.cast_div_le
  have hlogx : Real.log x = Real.log (n:ℝ) - Real.log ((syl i:ℕ):ℝ) := by
    rw [hx]; exact Real.log_div hnne hsne
  rw [← hlogx]
  have hsplit : (m:ℝ) * Real.log x
      = (m:ℝ) * Real.log (m:ℝ) + (m:ℝ) * Real.log (x/(m:ℝ)) := by
    have hxx : Real.log x = Real.log (m:ℝ) + Real.log (x/(m:ℝ)) := by
      have h := Real.log_mul hmne (div_ne_zero hxne hmne)
      rw [mul_div_cancel₀ x hmne] at h
      exact h
    rw [hxx]; ring
  have hlast : (m:ℝ) * Real.log (x/(m:ℝ)) - (x - (m:ℝ)) ≤ 0 := by
    have hlog1 : Real.log (1 + (x - (m:ℝ))/(m:ℝ)) ≤ (x - (m:ℝ))/(m:ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + (x-(m:ℝ))/(m:ℝ) by
        have : (0:ℝ) ≤ (x - (m:ℝ))/(m:ℝ) := div_nonneg (by linarith) (le_of_lt hmpos)
        linarith)
      linarith
    have hxmm : x/(m:ℝ) = 1 + (x - (m:ℝ))/(m:ℝ) := by field_simp; ring
    rw [hxmm]
    have h1 := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hmpos)
    have hcancel : (m:ℝ) * ((x - (m:ℝ))/(m:ℝ)) = x - (m:ℝ) := mul_div_cancel₀ _ hmne
    linarith
  calc (m:ℝ) * Real.log x - (x - (m:ℝ)) - (m:ℝ) + 1
      = ((m:ℝ) * Real.log (m:ℝ) - (m:ℝ) + 1)
        + ((m:ℝ) * Real.log (x/(m:ℝ)) - (x - (m:ℝ))) := by rw [hsplit]; ring
    _ ≤ Real.log (m.factorial:ℝ) + 0 := add_le_add (log_factorial_ge m hm1) hlast
    _ = Real.log (m.factorial:ℝ) := by ring

open _root_.Finset

/-- Each floor `n / syl i` is at most the real quotient `n / syl i`, and `log (syl i) ≥ 0`
(`syl i ≥ 2`), so termwise
`(n / syl i) · log (syl i) ≤ n · (log (syl i) / syl i)`; summing over `Kset n` gives the claim,
since `Lw n = ∑_{i ∈ Kset n} log (syl i) / syl i`. -/
lemma sum_div_mul_log_syl_le (n : ℕ) :
    ∑ i ∈ Kset n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i) ≤ (n : ℝ) * Lw n := by
  rw [Lw_eq_Kset, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hlog : 0 ≤ Real.log (syl i : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := syl_two_le i; omega : 1 ≤ syl i))
  calc ((n / syl i : ℕ) : ℝ) * Real.log (syl i)
      ≤ ((n : ℝ) / (syl i : ℝ)) * Real.log (syl i) :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le hlog
    _ = (n : ℝ) * (Real.log (syl i) / (syl i : ℝ)) := by ring

open _root_.Finset

/-- The fractional part `a / k - ⌊a / k⌋` of the quotient of two naturals is `< 1`:
writing `a = k * (a / k) + a % k` (`Nat.div_add_mod`) and recalling `a % k < k`. -/
lemma cast_div_frac_lt_one (a k : ℕ) :
    (a : ℝ) / (k : ℝ) - ((a / k : ℕ) : ℝ) < 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hmodR : ((a % k : ℕ) : ℝ) < (k : ℝ) := by
      exact_mod_cast Nat.mod_lt a hk
    have hdecomp : (a : ℝ) = (k : ℝ) * ((a / k : ℕ) : ℝ) + ((a % k : ℕ) : ℝ) := by
      have h := Nat.div_add_mod a k
      have h2 : ((k * (a / k) + a % k : ℕ) : ℝ) = (a : ℝ) := by rw [h]
      push_cast at h2
      linarith [h2]
    have hsplit : (a : ℝ) / (k : ℝ) = ((a / k : ℕ) : ℝ) + ((a % k : ℕ) : ℝ) / (k : ℝ) := by
      rw [hdecomp, add_div, mul_div_cancel_left₀ _ (ne_of_gt hkR)]
    rw [hsplit]
    have : ((a % k : ℕ) : ℝ) / (k : ℝ) < 1 := by
      rw [div_lt_one hkR]; exact hmodR
    linarith

lemma sum_frac_le_card (n : ℕ) :
    ∑ i ∈ Kset n, ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ)) ≤ ((Kset n).card : ℝ) := by
  calc ∑ i ∈ Kset n, ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ))
      ≤ ∑ _i ∈ Kset n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => le_of_lt (cast_div_frac_lt_one n (syl i))
    _ = ((Kset n).card : ℝ) := by simp

open _root_.Finset

private lemma bwLocal330_syl_pos_aux (i : ℕ) : 0 < syl i := by
  have := syl_two_le i; omega

/-- `Kset n` is an initial segment of `ℕ`: it equals `Finset.range (Kset n).card`. -/
lemma Kset_eq_range_aux (n : ℕ) : Kset n = Finset.range (Kset n).card := by
  set I := Kset n with hI
  have hmem : ∀ i, i ∈ I ↔ i ≤ n ∧ syl i ≤ n := fun i => by rw [hI]; exact mem_Kset
  have hsub : I ⊆ Finset.range I.card := by
    intro i hi
    have hi' : i ≤ n ∧ syl i ≤ n := (hmem i).mp hi
    rw [Finset.mem_range]
    by_contra hcon
    push_neg at hcon
    have h1 : Finset.range (i + 1) ⊆ I := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hmem]
      exact ⟨by omega, le_trans (syl_mono (by omega)) hi'.2⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

/-- The Egyptian-fraction identity for the Sylvester sequence, over `ℝ`. -/
lemma syl_sum_inv_real_aux (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 : ℝ) / (syl i : ℝ)) = 1 - 1 / ((syl m : ℝ) - 1) := by
  induction m with
  | zero => norm_num [syl_zero]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 ≤ syl m := syl_two_le m
      have hcast : ((syl (m + 1) : ℕ) : ℝ) - 1 = (syl m : ℝ) * ((syl m : ℝ) - 1) := by
        rw [syl_succ]
        push_cast [Nat.cast_sub (show 1 ≤ syl m by omega)]
        ring
      have hne : (syl m : ℝ) - 1 ≠ 0 := by
        have h3 : (2 : ℝ) ≤ (syl m : ℝ) := by exact_mod_cast h2
        intro h; linarith
      rw [hcast]
      field_simp
      ring

lemma Ssum_ge (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) - (1 + (Kset n).card) ≤ (Ssum n : ℝ) := by
  classical
  set I : Finset ℕ := Kset n with hI
  set k : ℕ := I.card with hk
  have hIrange : I = Finset.range k := by
    have h := Kset_eq_range_aux n
    rw [← hI] at h
    rw [← hk] at h
    exact h
  have hmem : ∀ i, i ∈ I ↔ i ≤ n ∧ syl i ≤ n := fun i => by rw [hI]; exact mem_Kset
  -- `Ssum n`, cast to `ℝ`, is the sum of the floors `n / syl i`.
  have hsum_eq : ((Ssum n : ℕ) : ℝ) = ∑ i ∈ I, ((n / syl i : ℕ) : ℝ) := by
    rw [Ssum, hI]
    push_cast
    rfl
  -- Termwise: `n / syl i - 1 ≤ ⌊n / syl i⌋`.
  have hfloor : ∀ i ∈ I, (n : ℝ) / (syl i : ℝ) - 1 ≤ ((n / syl i : ℕ) : ℝ) := by
    intro i _
    have hs : 0 < syl i := bwLocal330_syl_pos_aux i
    have hsi : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast hs
    have hmod : n % syl i < syl i := Nat.mod_lt n hs
    have hdecomp : (n : ℝ) = (syl i : ℝ) * ((n / syl i : ℕ) : ℝ) + ((n % syl i : ℕ) : ℝ) := by
      have h := Nat.div_add_mod n (syl i)
      have h' : (n : ℝ) = ((syl i * (n / syl i) + n % syl i : ℕ) : ℝ) := by rw [h]
      push_cast at h'
      exact h'
    have hlt : ((n % syl i : ℕ) : ℝ) < (syl i : ℝ) := by exact_mod_cast hmod
    have hle : (n : ℝ) / (syl i : ℝ) ≤ ((n / syl i : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hsi]
      nlinarith [hdecomp, hlt]
    linarith
  have hstep1 : ∑ i ∈ I, ((n : ℝ) / (syl i : ℝ) - 1) ≤ (Ssum n : ℝ) := by
    rw [hsum_eq]
    exact Finset.sum_le_sum hfloor
  -- Evaluate the left-hand sum.
  have hsum_inv : (∑ i ∈ I, (1 : ℝ) / (syl i : ℝ)) = 1 - 1 / ((syl k : ℝ) - 1) := by
    rw [hIrange]
    exact syl_sum_inv_real_aux k
  have hconst : (∑ _i ∈ I, (1 : ℝ)) = (k : ℝ) := by
    rw [Finset.sum_const, hk]
    simp
  have hsplit : (∑ i ∈ I, ((n : ℝ) / (syl i : ℝ) - 1))
      = (n : ℝ) * (1 - 1 / ((syl k : ℝ) - 1)) - (k : ℝ) := by
    rw [Finset.sum_sub_distrib, ← hsum_inv, ← hconst, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_one_div]
  -- `n + 1 ≤ syl k`.
  have hnsyl : n + 1 ≤ syl k := by
    have hk_notin : k ∉ I := by rw [hIrange]; simp
    have hnot : n < k ∨ n < syl k := by
      by_contra hcon
      push_neg at hcon
      exact hk_notin ((hmem k).mpr hcon)
    rcases hnot with h | h
    · have := syl_ge k; omega
    · omega
  have hdenpos : (0 : ℝ) < (syl k : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (syl k : ℝ) := by exact_mod_cast syl_two_le k
    linarith
  have hdiv1 : (n : ℝ) / ((syl k : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hdenpos]
    have h3 : (n : ℝ) + 1 ≤ (syl k : ℝ) := by exact_mod_cast hnsyl
    linarith
  have hmain : (n : ℝ) - (1 + (k : ℝ)) ≤ (Ssum n : ℝ) := by
    have h1 := hstep1
    rw [hsplit] at h1
    have heq : (n : ℝ) * (1 - 1 / ((syl k : ℝ) - 1)) - (k : ℝ)
        = (n : ℝ) - (n : ℝ) / ((syl k : ℝ) - 1) - (k : ℝ) := by
      field_simp
    linarith [h1, hdiv1]
  exact hmain

open _root_.Finset

/-- `Ssum n = ∑_{i ∈ Kset n} ⌊n / syl i⌋ ≤ n`, where `Kset n = {i ≤ n : syl i ≤ n}`.

This is the easy half of the Sylvester entropy estimate: the floor lemma
`Work.BW.syl_div_sum_le` gives `∑_{i ≤ n} ⌊n / syl i⌋ + 1 ≤ n`, and `Kset n` is a subset of
`Finset.range (n + 1)`, so restricting the sum to `Kset n` can only decrease it. -/
lemma Ssum_le (n : ℕ) : (Ssum n : ℝ) ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Ssum]
  · -- `Kset n ⊆ Finset.range (n + 1)`
    have hsub : Kset n ⊆ Finset.range (n + 1) := by
      intro i hi
      rw [mem_Kset] at hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.1)
    -- Restricting the sum to `Kset n` only decreases it.
    have hle : Ssum n ≤ ∑ i ∈ Finset.range (n + 1), n / syl i := by
      rw [Ssum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
    -- The full floor sum is at most `n - 1`.
    have hkey := syl_div_sum_le (m := n) (N := n) hn le_rfl
    have hbound : (∑ i ∈ Finset.range (n + 1), n / syl i) ≤ n := by omega
    exact_mod_cast le_trans hle hbound

open _root_.Finset

/-- Splitting a sum of the expression `P i - Q i - R i - S i + 1` into the constituent sums. -/
private lemma bwLocal330_sum_split_four {ι : Type*} (s : Finset ι) (P Q R S : ι → ℝ) :
    (∑ i ∈ s, (P i - Q i - R i - S i + 1))
      = (∑ i ∈ s, P i) - (∑ i ∈ s, Q i) - (∑ i ∈ s, R i) - (∑ i ∈ s, S i)
        + (s.card : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The lower bound on `log (sylBlocks n)` feeding the entropy bound:
`S n · log n - n · Lw n - S n ≤ log (sylBlocks n)`, where `S n = ∑_{i ∈ Kset n} n / syl i`. -/
lemma log_sylBlocks_ge (n : ℕ) :
    (Ssum n : ℝ) * Real.log n - (n : ℝ) * Lw n - (Ssum n : ℝ)
      ≤ Real.log (sylBlocks n : ℝ) := by
  rw [log_sylBlocks_eq n]
  have hpoint : ∀ i ∈ Kset n,
      ((n / syl i : ℕ) : ℝ) * Real.log n - ((n / syl i : ℕ) : ℝ) * Real.log (syl i)
        - ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ))
        - ((n / syl i : ℕ) : ℝ) + 1 ≤ Real.log ((n / syl i).factorial : ℝ) := by
    intro i hi
    have h := per_term_log_factorial n i hi
    have heq : ((n / syl i : ℕ) : ℝ) * (Real.log n - Real.log (syl i))
        = ((n / syl i : ℕ) : ℝ) * Real.log n
          - ((n / syl i : ℕ) : ℝ) * Real.log (syl i) := by ring
    rw [heq] at h
    exact h
  have hsum_le : (∑ i ∈ Kset n,
        (((n / syl i : ℕ) : ℝ) * Real.log n - ((n / syl i : ℕ) : ℝ) * Real.log (syl i)
          - ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ))
          - ((n / syl i : ℕ) : ℝ) + 1))
      ≤ ∑ i ∈ Kset n, Real.log ((n / syl i).factorial : ℝ) :=
    Finset.sum_le_sum hpoint
  have h2 : (∑ i ∈ Kset n,
        (((n / syl i : ℕ) : ℝ) * Real.log n - ((n / syl i : ℕ) : ℝ) * Real.log (syl i)
          - ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ))
          - ((n / syl i : ℕ) : ℝ) + 1))
      = (Ssum n : ℝ) * Real.log n
        - (∑ i ∈ Kset n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i))
        - (∑ i ∈ Kset n, ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ)))
        - (Ssum n : ℝ) + ((Kset n).card : ℝ) := by
    rw [bwLocal330_sum_split_four (Kset n)
      (fun i => ((n / syl i : ℕ) : ℝ) * Real.log n)
      (fun i => ((n / syl i : ℕ) : ℝ) * Real.log (syl i))
      (fun i => ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ)))
      (fun i => ((n / syl i : ℕ) : ℝ))]
    have hS : ((Ssum n : ℕ) : ℝ) = ∑ i ∈ Kset n, ((n / syl i : ℕ) : ℝ) := by
      simp [Ssum]
    rw [← Finset.sum_mul]
    simp only [← hS]
  have h4 := sum_div_mul_log_syl_le n
  have h5 := sum_frac_le_card n
  have hX : (Ssum n : ℝ) * Real.log n - (n : ℝ) * Lw n - (Ssum n : ℝ)
      ≤ (Ssum n : ℝ) * Real.log n
        - (∑ i ∈ Kset n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i))
        - (∑ i ∈ Kset n, ((n : ℝ) / (syl i : ℝ) - ((n / syl i : ℕ) : ℝ)))
        - (Ssum n : ℝ) + ((Kset n).card : ℝ) := by
    linarith [h4, h5]
  rw [← h2] at hX
  exact le_trans hX hsum_le

/-- **The size bound for Hanson's multinomial-type integer**: with
`sylBlocks n = ∏_{i ≤ n} (n / syl i)!` (`syl` Sylvester's sequence) and
`Lw n = ∑_{syl i ≤ n} log (syl i)/syl i` (both defined in `Submission/Work/BW/ulcm_le_three_pow.lean`),
for `n ≥ 1`
`log (n!/sylBlocks n) ≤ log n + log (n+1) + 1 + n * Lw n + bwLocal330_K * log n`,
where `bwLocal330_K = #{i ≤ n : syl i ≤ n}` is the number of Sylvester terms not exceeding `n`.

Route.  `log n! ≤ n log n - n + log (n+1) + 1` (proved in the same workspace from
`∑_{i<n} log (i+1) ≤ (n+1) log (n+1) - n`) and `log m! ≥ m log m - m + 1` for `m ≥ 1`
(`Work.BW.log_factorial_ge`).  Writing `m_i = n / syl i` (so `m_i = 0` for `syl i > n`) and
`r = n - ∑_i m_i`, concavity of `log` (`log u - log v ≤ (u - v)/v` for `0 < v ≤ u`) gives
`m_i log m_i ≥ m_i (log n - log (syl i)) - (n/syl i - m_i)`.  Hence
`log (n!/sylBlocks n) ≤ r log n + log (n+1) + 1 + ∑_i m_i log (syl i) + ∑_{m_i ≥ 1} (n/syl i - m_i) - bwLocal330_K`,
the last sum `- bwLocal330_K` is `≤ 0` (each fractional part is `< 1`), and
`∑_i m_i log (syl i) ≤ ∑_{syl i ≤ n} (n/syl i) log (syl i) = n * Lw n`.
Finally `r ≤ 1 + bwLocal330_K`: `∑_{i: syl i ≤ n} 1/syl i = 1 - 1/(syl (bwLocal330_K+1) - 1)` with `syl (bwLocal330_K+1) - 1 ≥ n`
(use `Work.BW.syl_sum_inv_lt_one`, `Work.BW.syl_prod`), so `∑_{i: syl i ≤ n} n/syl i ≥ n - 1`, and
each floor `n / syl i` loses at most `1`.  (The naive claim `r ≤ 1` is FALSE: at `n = 5`, `r = 2`.) -/
theorem syl_entropy_bound (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ)) ≤
      Real.log n + Real.log (n + 1) + 1 + n * Lw n
        + (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) * Real.log n := by
  show Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ)) ≤
      Real.log n + Real.log (n + 1) + 1 + (n : ℝ) * Lw n
        + ((Kset n).card : ℝ) * Real.log n
  have hfac_nz : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hblk_nz : (sylBlocks n : ℝ) ≠ 0 := by
    have h : 0 < sylBlocks n := by
      rw [sylBlocks]
      exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    exact_mod_cast h.ne'
  have hlog := Real.log_div hfac_nz hblk_nz
  have hfac := log_factorial_le' n hn
  have hblk := log_sylBlocks_ge n
  have hS := Ssum_ge n hn
  have hSle := Ssum_le n
  have hnlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hX0 : 0 ≤ (n : ℝ) - (Ssum n : ℝ) := by linarith
  have hXK : (n : ℝ) - (Ssum n : ℝ) ≤ 1 + ((Kset n).card : ℝ) := by linarith
  calc
    Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ))
        = Real.log (Nat.factorial n : ℝ) - Real.log (sylBlocks n : ℝ) := hlog
    _ ≤ ((n : ℝ) * Real.log n - n + Real.log (n + 1) + 1)
          - ((Ssum n : ℝ) * Real.log n - (n : ℝ) * Lw n - (Ssum n : ℝ)) := by
          linarith [hfac, hblk]
    _ = ((n : ℝ) - (Ssum n : ℝ)) * Real.log n - ((n : ℝ) - (Ssum n : ℝ))
          + (n : ℝ) * Lw n + Real.log (n + 1) + 1 := by ring
    _ ≤ ((n : ℝ) - (Ssum n : ℝ)) * Real.log n + (n : ℝ) * Lw n + Real.log (n + 1) + 1 := by
          linarith [hX0]
    _ ≤ (1 + ((Kset n).card : ℝ)) * Real.log n + (n : ℝ) * Lw n + Real.log (n + 1) + 1 := by
          have hml := mul_le_mul_of_nonneg_right hXK hnlog
          linarith [hml]
    _ = Real.log n + Real.log (n + 1) + 1 + (n : ℝ) * Lw n
          + ((Kset n).card : ℝ) * Real.log n := by ring

/-! ## The finitely many small cases (kernel-checked) -/

/-- `ulcmChk fuel k l p` checks `l ≤ p` and recurses with `lcm(l, k+1)`, `3p`; started at
`l = ulcm k`, `p = 3^k` it certifies `lcm(1..j) ≤ 3^j` for `k ≤ j < k + fuel`. -/
def ulcmChk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, k, l, p => Nat.ble l p && ulcmChk fuel (k + 1) (Nat.lcm l (k + 1)) (3 * p)

theorem ulcm_succ_lcm (k : ℕ) : ulcm (k + 1) = Nat.lcm (ulcm k) (k + 1) := by
  rw [ulcm, ulcm, Finset.range_add_one, Finset.lcm_insert]
  exact Nat.lcm_comm _ _

theorem ulcmChk_sound : ∀ (fuel k : ℕ), ulcmChk fuel k (ulcm k) (3 ^ k) = true →
    ∀ j, k ≤ j → j < k + fuel → ulcm j ≤ 3 ^ j := by
  intro fuel
  induction fuel with
  | zero => intro k _ j h1 h2; omega
  | succ n ih =>
    intro k h j h1 h2
    simp only [ulcmChk, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · have h' : ulcmChk n (k + 1) (ulcm (k + 1)) (3 ^ (k + 1)) = true := by
        rw [ulcm_succ_lcm, pow_succ, mul_comm]; exact h.2
      exact ih (k + 1) h' j hlt (by omega)

theorem ulcmChk_4096 : ulcmChk 4096 0 1 1 = true := by decide +kernel

/-- For `k < 4096`, `lcm(1,…,k) ≤ 3^k` (kernel check). -/
theorem ulcm_le_three_pow_small (j : ℕ) (hj : j < 4096) : ulcm j ≤ 3 ^ j :=
  ulcmChk_sound 4096 0 (by simpa [ulcm] using ulcmChk_4096) j (Nat.zero_le _) (by omega)

/-! ## The theorem -/

/-- BW §12: `u(k) = lcm(1,…,k) ≤ 3^k` (Hanson 1972; BW cite Yu). Shared with `aux_poly`; the `4^k` bound in the workspace is not enough for (13). -/
theorem ulcm_le_three_pow (k : ℕ) : (ulcm k : ℝ) ≤ 3 ^ k := by
  rcases lt_or_ge k 4096 with hk | hk
  · -- finitely many small cases, checked in the kernel
    have h := ulcm_le_three_pow_small k hk
    have : ((ulcm k : ℕ) : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast h
    simpa using this
  · -- Hanson's multinomial argument
    have hMpos : 0 < sylBlocks k := by
      rw [sylBlocks]
      exact Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hdvd_raw : ulcm k * sylBlocks k ∣ k.factorial := syl_divisibility k
    have hdvd : sylBlocks k ∣ k.factorial := (dvd_mul_left (sylBlocks k) (ulcm k)).trans hdvd_raw
    have hle : ulcm k ≤ k.factorial / sylBlocks k := by
      rw [Nat.le_div_iff_mul_le hMpos]
      exact Nat.le_of_dvd (Nat.factorial_pos k) hdvd_raw
    have hcast : ((k.factorial / sylBlocks k : ℕ) : ℝ) = (k.factorial : ℝ) / (sylBlocks k : ℝ) :=
      Nat.cast_div hdvd (by positivity)
    have hcastle : (ulcm k : ℝ) ≤ (k.factorial : ℝ) / (sylBlocks k : ℝ) := by
      rw [← hcast]; exact_mod_cast hle
    have hlog1 : Real.log (ulcm k : ℝ) ≤ Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) :=
      Real.log_le_log (by exact_mod_cast ulcm_pos k) hcastle
    have hlog2 : Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) ≤
        Real.log k + Real.log (k + 1) + 1 + k * Lw k
          + (((Finset.range (k + 1)).filter (fun i => syl i ≤ k)).card : ℝ) * Real.log k := by
      exact syl_entropy_bound k (by omega)
    have hlog3 : Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) ≤ k * Real.log 3 := by
      have hL : Lw k ≤ 1.0826 := bwLocal330_syl_log_facts.2.2.2 k
      have hnum := num_syl_ineq k hk
      have hLk : (k:ℝ) * Lw k ≤ (k:ℝ) * 1.0826 :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      linarith [hlog2, hLk, hnum]
    have hfinal : Real.log (ulcm k : ℝ) ≤ Real.log (3 ^ k : ℝ) := by
      rw [Real.log_pow]
      exact le_trans hlog1 hlog3
    exact (Real.log_le_log_iff (by exact_mod_cast ulcm_pos k) (by positivity)).mp hfinal

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_ulcm_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary definitions for Hanson's bound on `lcm(1,…,n)` in logarithmic form

This file collects the definitions used by `Submission/Work/BW/log_ulcm_le.lean`
(the Hanson bound `log (ulcm k) ≤ 1.1 * k` for `k ≥ 19`).

Everything here is definitional: the Sylvester sequence `syl` and the log-weight `Lw`
come from `Submission.Work.BW.ulcm_le_three_pow`.
-/

namespace Work.BW

open Finset

/-- The set of *active* Sylvester indices for `n`: those `i ≤ n` with `syl i ≤ n`.
These are exactly the indices whose factorial occurs nontrivially in Hanson's integer
`n ! / ∏_{i ≤ n} ⌊n / syl i⌋ !`. -/
def sylAct (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun i => syl i ≤ n)

/-- The number of active Sylvester indices, i.e. `#{i : syl i ≤ n}`. -/
def sylK (n : ℕ) : ℕ := (sylAct n).card

@[simp] lemma sylAct_def (n : ℕ) :
    sylAct n = (Finset.range (n + 1)).filter (fun i => syl i ≤ n) := rfl

lemma sylK_eq (n : ℕ) : sylK n = ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card := rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_ulcm_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Hanson's bound for `lcm(1,…,k)` in logarithmic form

The target of this file is

`theorem log_ulcm_le (k : ℕ) (hk : 19 ≤ k) : Real.log (ulcm k) ≤ 1.1 * k`,

the form in which BW (13) consumes Hanson's bound `lcm(1,…,k) ≤ 3^k`.
The proof is Hanson's (Canad. Math. Bull. **15** (1972)):

* Hanson's divisibility `ulcm n * ∏_{i ≤ n} ⌊n/syl i⌋! ∣ n!` (`Work.BW.syl_divisibility`)
  turns the problem into bounding the logarithm of `C(n) = n!/∏_{i ≤ n}⌊n/syl i⌋!`.
* `log C(n) ≤ n * Lw n + (sylK n + 1) log n + log (n+1)`, where
  `Lw n = ∑_{i : syl i ≤ n} log (syl i)/syl i` and `sylK n = #{i : syl i ≤ n}`
  (the entropy bound below).
* `Lw n ≤ 1.083` (decreasing doubly-exponentially tail of the Sylvester weights) and
  `sylK n ≤ log n / log 2 + 1`; the explicit small logarithmic estimates finish the job
  (`6 log n + log (n+1) ≤ 0.017 n` etc.).
* `k < 4096` is a kernel-checked finite computation (`Work.BW.ulcm_le_three_pow_small`).
-/

namespace Work.BW

open Finset

/-! ## The active Sylvester index set -/

lemma mem_sylAct {n i : ℕ} : i ∈ sylAct n ↔ i ≤ n ∧ syl i ≤ n := by
  simp [sylAct]

lemma sylAct_downclosed {n i j : ℕ} (hi : i ∈ sylAct n) (hj : j ≤ i) : j ∈ sylAct n := by
  rw [mem_sylAct] at hi ⊢
  exact ⟨le_trans hj hi.1, le_trans (syl_mono hj) hi.2⟩

lemma range_sylK_subset_sylAct (n : ℕ) : Finset.range (sylK n) ⊆ sylAct n := by
  intro i hi
  by_contra hcon
  have hsub : sylAct n ⊆ Finset.range i := by
    intro j hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact hcon (sylAct_downclosed hj hji)
  have hcard : sylK n ≤ i := by
    have := Finset.card_le_card hsub
    simpa [sylK, Finset.card_range] using this
  have := Finset.mem_range.mp hi
  omega

lemma sylAct_subset_range_sylK (n : ℕ) : sylAct n ⊆ Finset.range (sylK n) := by
  intro j hj
  rw [Finset.mem_range]
  have hsub : Finset.range (j + 1) ⊆ sylAct n := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact sylAct_downclosed hj (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  simp only [sylK]
  omega

lemma sylAct_eq_range_sylK (n : ℕ) : sylAct n = Finset.range (sylK n) :=
  Finset.Subset.antisymm (sylAct_subset_range_sylK n) (range_sylK_subset_sylAct n)

lemma Lw_eq_sum_sylAct (n : ℕ) :
    Lw n = ∑ i ∈ sylAct n, Real.log (syl i) / (syl i : ℝ) := rfl

lemma sylAct_card_cast (n : ℕ) : (((sylAct n).card : ℕ) : ℝ) = (sylK n : ℝ) := rfl

lemma one_le_sylK {n : ℕ} (hn : 2 ≤ n) : 1 ≤ sylK n := by
  have h0 : 0 ∈ sylAct n := by
    rw [mem_sylAct]
    exact ⟨by omega, by simpa using hn⟩
  have := Finset.card_pos.mpr ⟨0, h0⟩
  simpa [sylK] using this

lemma syl_sylK_gt (n : ℕ) : n < syl (sylK n) := by
  by_contra h
  push_neg at h
  have hKmem : sylK n ∈ sylAct n := by
    rw [mem_sylAct]
    refine ⟨?_, h⟩
    have := syl_ge (sylK n)
    omega
  have := sylAct_subset_range_sylK n hKmem
  exact absurd (Finset.mem_range.mp this) (lt_irrefl _)

lemma sum_sylAct_inv_ge {n : ℕ} (hn : 2 ≤ n) :
    1 - 1 / (n : ℝ) ≤ ∑ i ∈ sylAct n, 1 / (syl i : ℝ) := by
  have hsub : Finset.range (sylK n) ⊆ sylAct n := range_sylK_subset_sylAct n
  have hmono : (∑ i ∈ Finset.range (sylK n), 1 / (syl i : ℝ)) ≤
      ∑ i ∈ sylAct n, 1 / (syl i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have hsum : (∑ i ∈ Finset.range (sylK n), 1 / (syl i : ℝ)) =
      1 - 1 / ((syl (sylK n) : ℝ) - 1) := by
    set K := sylK n with hK
    induction K with
    | zero => norm_num
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hsk : (syl k : ℝ) ≠ 0 := by
          have := syl_two_le k
          exact_mod_cast (by omega : syl k ≠ 0)
        have hsk1 : (syl k : ℝ) - 1 ≠ 0 := by
          have h2 : (1:ℝ) < (syl k : ℝ) := by
            have := syl_two_le k
            exact_mod_cast (by omega : (1:ℕ) < syl k)
          linarith
        have hsub : ((syl (k+1) : ℕ) : ℝ) - 1 = (syl k : ℝ) * ((syl k : ℝ) - 1) := by
          rw [show syl (k+1) = syl k * (syl k - 1) + 1 from rfl, Nat.cast_add, Nat.cast_mul,
            Nat.cast_one, Nat.cast_sub (by have := syl_two_le k; omega : 1 ≤ syl k)]
          ring
        rw [hsub]
        field_simp
        ring
  have hcast : (n : ℝ) ≤ (syl (sylK n) : ℝ) - 1 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ (syl (sylK n) : ℝ) := by
      exact_mod_cast (show (n + 1 : ℕ) ≤ syl (sylK n) by have := syl_sylK_gt n; omega)
    push_cast at h1
    linarith
  have hnpos : (0 : ℝ) < n := by positivity
  rw [hsum] at hmono
  have hle : 1 / ((syl (sylK n) : ℝ) - 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hnpos hcast
  linarith

/-! ## `sylK n` versus `log n` -/

lemma two_pow_le_syl : ∀ i : ℕ, 2 ^ i ≤ syl i := by
  intro i
  induction i with
  | zero => decide
  | succ i ih =>
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        decide
      · have hstep : 2 * syl i ≤ syl i * (syl i - 1) + 1 := by
          have h2 : 2 ≤ syl i - 1 := by have := syl_ge i; omega
          calc 2 * syl i = syl i * 2 := by ring
            _ ≤ syl i * (syl i - 1) := Nat.mul_le_mul_left _ h2
            _ ≤ syl i * (syl i - 1) + 1 := Nat.le_succ _
        calc 2 ^ (i + 1) = 2 ^ i * 2 := by rw [pow_succ]
          _ = 2 * 2 ^ i := by ring
          _ ≤ 2 * syl i := Nat.mul_le_mul_left 2 ih
          _ ≤ syl i * (syl i - 1) + 1 := hstep

lemma sylK_le_log (n : ℕ) (hn : 1 ≤ n) :
    (sylK n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  rcases Nat.eq_zero_or_pos (sylK n) with h0 | hpos
  · rw [h0]
    push_cast
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hnpos : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have : 0 ≤ Real.log n / Real.log 2 := div_nonneg hnpos (le_of_lt h2)
    linarith
  · have hmem : sylK n - 1 ∈ sylAct n :=
      range_sylK_subset_sylAct n (Finset.mem_range.mpr (by omega))
    have hsyl : syl (sylK n - 1) ≤ n := (mem_sylAct.mp hmem).2
    have h2 : 2 ^ (sylK n - 1) ≤ syl (sylK n - 1) := two_pow_le_syl _
    have h3 : (2:ℝ) ^ (sylK n - 1) ≤ (n:ℝ) := by
      have h4 : ((2 ^ (sylK n - 1) : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast le_trans h2 hsyl
      simpa using h4
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : ((sylK n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      have h6 := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ) ^ (sylK n - 1)) h3
      rwa [Real.log_pow] at h6
    have h7 : ((sylK n - 1 : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have h8 : ((sylK n - 1 : ℕ) : ℝ) = (sylK n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos]
      norm_num
    linarith

/-! ## The Sylvester log-weight is at most `1.083` -/

private noncomputable def bwLocal332_aw (i : ℕ) : ℝ := Real.log (syl i) / (syl i : ℝ)

private lemma bwLocal332_aw_nonneg (i : ℕ) : 0 ≤ bwLocal332_aw i := by
  have h1 : (1:ℝ) ≤ (syl i : ℝ) := by
    have := syl_two_le i
    exact_mod_cast (show (1:ℕ) ≤ syl i by omega)
  rw [bwLocal332_aw]
  exact div_nonneg (Real.log_nonneg h1) (by linarith)

private lemma bwLocal332_syl_zero_val : syl 0 = 2 := rfl
private lemma bwLocal332_syl_one_val : syl 1 = 3 := rfl
private lemma bwLocal332_syl_two_val : syl 2 = 7 := rfl
private lemma bwLocal332_syl_three_val : syl 3 = 43 := rfl
private lemma bwLocal332_syl_four_val : syl 4 = 1807 := rfl
private lemma bwLocal332_syl_five_val : syl 5 = 3263443 := rfl
private lemma bwLocal332_syl_six_val : syl 6 = 10650056950807 := rfl

private lemma bwLocal332_log7_le : Real.log 7 ≤ (73/26 : ℝ) * 0.6931471808 := by
  have hp : (7:ℝ)^26 ≤ (2:ℝ)^73 := by norm_num
  have h := Real.log_le_log (by norm_num : (0:ℝ) < (7:ℝ)^26) hp
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  nlinarith [h, Real.log_two_lt_d9]

private lemma bwLocal332_log43_le : Real.log 43 ≤ (38/7 : ℝ) * 0.6931471808 := by
  have hp : (43:ℝ)^7 ≤ (2:ℝ)^38 := by norm_num
  have h := Real.log_le_log (by norm_num : (0:ℝ) < (43:ℝ)^7) hp
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  nlinarith [h, Real.log_two_lt_d9]

private lemma bwLocal332_log1807_le : Real.log 1807 ≤ (65/6 : ℝ) * 0.6931471808 := by
  have hp : (1807:ℝ)^6 ≤ (2:ℝ)^65 := by norm_num
  have h := Real.log_le_log (by norm_num : (0:ℝ) < (1807:ℝ)^6) hp
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  nlinarith [h, Real.log_two_lt_d9]

private lemma bwLocal332_log3263443_le : Real.log 3263443 ≤ (65/3 : ℝ) * 0.6931471808 := by
  have hp : (3263443:ℝ)^3 ≤ (2:ℝ)^65 := by norm_num
  have h := Real.log_le_log (by norm_num : (0:ℝ) < (3263443:ℝ)^3) hp
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  nlinarith [h, Real.log_two_lt_d9]

private lemma bwLocal332_aw_zero_le : bwLocal332_aw 0 ≤ 0.6931471808 / 2 := by
  have h : Real.log (2:ℝ) ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  rw [bwLocal332_aw, bwLocal332_syl_zero_val]
  linarith

private lemma bwLocal332_aw_one_le : bwLocal332_aw 1 ≤ 1.0986122888 / 3 := by
  have h : Real.log (3:ℝ) ≤ 1.0986122888 := le_of_lt Real.log_three_lt_d9
  rw [bwLocal332_aw, bwLocal332_syl_one_val]
  linarith

private lemma bwLocal332_aw_two_le : bwLocal332_aw 2 ≤ ((73/26 : ℝ) * 0.6931471808) / 7 := by
  have h := bwLocal332_log7_le
  rw [bwLocal332_aw, bwLocal332_syl_two_val]
  linarith

private lemma bwLocal332_aw_three_le : bwLocal332_aw 3 ≤ ((38/7 : ℝ) * 0.6931471808) / 43 := by
  have h := bwLocal332_log43_le
  rw [bwLocal332_aw, bwLocal332_syl_three_val]
  linarith

private lemma bwLocal332_aw_four_le : bwLocal332_aw 4 ≤ ((65/6 : ℝ) * 0.6931471808) / 1807 := by
  have h := bwLocal332_log1807_le
  rw [bwLocal332_aw, bwLocal332_syl_four_val]
  linarith

private lemma bwLocal332_aw_five_le : bwLocal332_aw 5 ≤ ((65/3 : ℝ) * 0.6931471808) / 3263443 := by
  have h := bwLocal332_log3263443_le
  rw [bwLocal332_aw, bwLocal332_syl_five_val]
  linarith

private lemma bwLocal332_syl_succ_sq_le (i : ℕ) : (syl i : ℝ) ^ 2 ≤ 2 * (syl (i + 1) : ℝ) := by
  have h1 : 1 ≤ syl i := by have := syl_two_le i; omega
  have hcast : (syl (i+1) : ℝ) = (syl i : ℝ) * ((syl i : ℝ) - 1) + 1 := by
    rw [show syl (i+1) = syl i * (syl i - 1) + 1 from rfl, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_sub h1]
    ring
  rw [hcast]
  have h2 : (2:ℝ) ≤ (syl i : ℝ) := by exact_mod_cast syl_two_le i
  nlinarith [sq_nonneg ((syl i : ℝ) - 1)]

private lemma bwLocal332_syl_succ_le_sq (i : ℕ) : (syl (i + 1) : ℝ) ≤ (syl i : ℝ) ^ 2 := by
  have h1 : 1 ≤ syl i := by have := syl_two_le i; omega
  have hcast : (syl (i+1) : ℝ) = (syl i : ℝ) * ((syl i : ℝ) - 1) + 1 := by
    rw [show syl (i+1) = syl i * (syl i - 1) + 1 from rfl, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_sub h1]
    ring
  rw [hcast]
  have h2 : (1:ℝ) ≤ (syl i : ℝ) := by exact_mod_cast h1
  nlinarith [sq_nonneg ((syl i : ℝ) - 1)]

private lemma bwLocal332_aw_succ_le_half {i : ℕ} (hi : 4 ≤ i) : bwLocal332_aw (i + 1) ≤ (1/2) * bwLocal332_aw i := by
  have hsyl4 : (1807:ℝ) ≤ (syl i : ℝ) := by
    have h := syl_mono hi
    rw [bwLocal332_syl_four_val] at h
    exact_mod_cast h
  have hsi0 : (0:ℝ) < (syl i : ℝ) := by have := syl_two_le i; exact_mod_cast (by omega : 0 < syl i)
  have hlogi : 0 ≤ Real.log (syl i) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show (1:ℕ) ≤ syl i by have := syl_two_le i; omega)
  have hspos : (0:ℝ) < (syl (i+1) : ℝ) := by
    have := syl_two_le (i+1)
    exact_mod_cast (by omega : 0 < syl (i+1))
  have hlog : Real.log (syl (i+1)) ≤ 2 * Real.log (syl i) := by
    have h := Real.log_le_log hspos (bwLocal332_syl_succ_le_sq i)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hden : (syl i : ℝ) ^ 2 / 2 ≤ (syl (i+1) : ℝ) := by
    have := bwLocal332_syl_succ_sq_le i
    linarith
  have hcore : Real.log (syl (i+1)) * (syl i : ℝ)^2 ≤ 4 * Real.log (syl i) * (syl (i+1) : ℝ) := by
    nlinarith [hlog, hden, hlogi]
  have hgoal : Real.log (syl (i+1)) / (syl (i+1) : ℝ) ≤
      (4 / (syl i : ℝ)) * (Real.log (syl i) / (syl i : ℝ)) := by
    have hspos2 : (0:ℝ) < (syl i : ℝ)^2 := by nlinarith [hsi0]
    rw [div_le_iff₀ hspos]
    rw [show (4 / (syl i : ℝ) * (Real.log (syl i) / (syl i : ℝ))) * (syl (i+1) : ℝ) =
        4 * Real.log (syl i) * (syl (i+1) : ℝ) / (syl i : ℝ)^2 by
      field_simp]
    rw [le_div_iff₀ hspos2]
    linarith [hcore]
  have h4 : 4 / (syl i : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hsi0]
    linarith
  calc bwLocal332_aw (i+1) = Real.log (syl (i+1)) / (syl (i+1) : ℝ) := rfl
    _ ≤ (4 / (syl i : ℝ)) * (Real.log (syl i) / (syl i : ℝ)) := hgoal
    _ = (4 / (syl i : ℝ)) * bwLocal332_aw i := rfl
    _ ≤ (1/2) * bwLocal332_aw i := mul_le_mul_of_nonneg_right h4 (bwLocal332_aw_nonneg i)

private lemma bwLocal332_aw_geo (j : ℕ) : bwLocal332_aw (5 + j) ≤ (1/2:ℝ)^j * bwLocal332_aw 5 := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hstep : bwLocal332_aw (5 + j + 1) ≤ (1/2) * bwLocal332_aw (5 + j) := by
        have := bwLocal332_aw_succ_le_half (i := 5 + j) (by omega)
        simpa [show 5 + j + 1 = (5 + j) + 1 from rfl] using this
      calc bwLocal332_aw (5 + (j + 1)) = bwLocal332_aw (5 + j + 1) := by ring_nf
        _ ≤ (1/2) * bwLocal332_aw (5 + j) := hstep
        _ ≤ (1/2) * ((1/2:ℝ)^j * bwLocal332_aw 5) := by
            have := bwLocal332_aw_nonneg (5 + j)
            nlinarith [ih]
        _ = (1/2:ℝ)^(j+1) * bwLocal332_aw 5 := by rw [pow_succ]; ring

private lemma bwLocal332_geom_half (m : ℕ) : (∑ j ∈ Finset.range m, (1/2:ℝ)^j) = 2 - 2*(1/2)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma bwLocal332_geom_half_le (m : ℕ) : (∑ j ∈ Finset.range m, (1/2:ℝ)^j) ≤ 2 := by
  rw [bwLocal332_geom_half m]
  have h1 : (0:ℝ) ≤ 2*(1/2:ℝ)^m := by positivity
  linarith

private lemma bwLocal332_tail_le (m : ℕ) : (∑ j ∈ Finset.range m, bwLocal332_aw (5 + j)) ≤ 2 * bwLocal332_aw 5 := by
  have h1 : (∑ j ∈ Finset.range m, bwLocal332_aw (5+j)) ≤ ∑ j ∈ Finset.range m, (1/2:ℝ)^j * bwLocal332_aw 5 :=
    Finset.sum_le_sum fun j _ => bwLocal332_aw_geo j
  have h2 : (∑ j ∈ Finset.range m, (1/2:ℝ)^j * bwLocal332_aw 5) =
      (∑ j ∈ Finset.range m, (1/2:ℝ)^j) * bwLocal332_aw 5 := by
    rw [Finset.sum_mul]
  have h3 := bwLocal332_geom_half_le m
  have h4 := bwLocal332_aw_nonneg 5
  rw [h2] at h1
  nlinarith [h1, h3, h4]

private lemma bwLocal332_five_le : (∑ i ∈ Finset.range 5, bwLocal332_aw i) ≤ 1.0825 := by
  have h0 := bwLocal332_aw_zero_le
  have h1 := bwLocal332_aw_one_le
  have h2 := bwLocal332_aw_two_le
  have h3 := bwLocal332_aw_three_le
  have h4 := bwLocal332_aw_four_le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

private lemma bwLocal332_aw5_small : 2 * bwLocal332_aw 5 ≤ 0.00001 := by
  have h := bwLocal332_aw_five_le
  linarith

theorem Lw_le (n : ℕ) : Lw n ≤ 1.083 := by
  have hle : Lw n ≤ ∑ i ∈ Finset.range (n + 1), bwLocal332_aw i := by
    unfold Lw bwLocal332_aw
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro i _ _
    exact bwLocal332_aw_nonneg i
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have h2 : (∑ i ∈ Finset.range (n+1), bwLocal332_aw i) ≤ ∑ i ∈ Finset.range 5, bwLocal332_aw i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => bwLocal332_aw_nonneg i)
    linarith [hle, h2, bwLocal332_five_le]
  · obtain ⟨m, hm⟩ : ∃ m, n + 1 = 5 + m := ⟨n + 1 - 5, by omega⟩
    rw [hm, Finset.sum_range_add] at hle
    have h3 := bwLocal332_tail_le m
    have h5 := bwLocal332_aw5_small
    linarith [hle, bwLocal332_five_le, h3, h5]


/-! ## The entropy bound (Hanson's `log C(n)`) -/

private lemma bwLocal332_per_term_le {n i : ℕ} (hi : i ∈ sylAct n) :
    ((n / syl i : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n / syl i : ℕ) : ℝ))
      ≤ ((n / syl i : ℕ) : ℝ) * Real.log (syl i) + 1 := by
  have hsi : syl i ≤ n := (mem_sylAct.mp hi).2
  have hsinat : 0 < syl i := by have := syl_two_le i; omega
  have hsiR : (0:ℝ) < (syl i : ℝ) := by exact_mod_cast hsinat
  have hqposnat : 1 ≤ n / syl i := (Nat.le_div_iff_mul_le hsinat).mpr (by simpa using hsi)
  have hqR : (0:ℝ) < ((n / syl i : ℕ) : ℝ) := by
    have h2 : ((1:ℕ) : ℝ) ≤ ((n / syl i : ℕ) : ℝ) := by exact_mod_cast hqposnat
    linarith
  have hxlt : (n : ℝ) / (syl i : ℝ) < ((n / syl i : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hsiR]
    have h1 : n < (n / syl i + 1) * syl i :=
      (Nat.div_lt_iff_lt_mul hsinat).mp (Nat.lt_succ_self _)
    exact_mod_cast h1
  have hxq : ((n : ℝ) / (syl i : ℝ)) / ((n / syl i : ℕ) : ℝ) ≤
      1 + 1 / ((n / syl i : ℕ) : ℝ) := by
    rw [div_le_iff₀ hqR]
    have heq : (1 + 1 / ((n / syl i : ℕ) : ℝ)) * ((n / syl i : ℕ) : ℝ) =
        ((n / syl i : ℕ) : ℝ) + 1 := by
      field_simp
    rw [heq]
    exact le_of_lt hxlt
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have h2 := syl_two_le i
    exact_mod_cast (by omega : 0 < n)
  have hdivpos : (0:ℝ) < ((n : ℝ) / (syl i : ℝ)) / ((n / syl i : ℕ) : ℝ) :=
    div_pos (div_pos hnpos hsiR) hqR
  have hlog : Real.log (((n : ℝ) / (syl i : ℝ)) / ((n / syl i : ℕ) : ℝ)) ≤
      1 / ((n / syl i : ℕ) : ℝ) := by
    refine le_trans (Real.log_le_log hdivpos hxq) ?_
    exact log_one_add_le _ (one_div_pos.mpr hqR)
  have hdecomp : (n : ℝ) / ((n / syl i : ℕ) : ℝ) =
      (syl i : ℝ) * (((n : ℝ) / (syl i : ℝ)) / ((n / syl i : ℕ) : ℝ)) := by
    field_simp
  have hsplit : Real.log ((n : ℝ) / ((n / syl i : ℕ) : ℝ)) =
      Real.log (syl i) + Real.log (((n : ℝ) / (syl i : ℝ)) / ((n / syl i : ℕ) : ℝ)) := by
    rw [hdecomp, Real.log_mul (ne_of_gt hsiR) (ne_of_gt hdivpos)]
  calc ((n / syl i : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n / syl i : ℕ) : ℝ))
      = ((n / syl i : ℕ) : ℝ) * Real.log (syl i)
        + ((n / syl i : ℕ) : ℝ) *
          Real.log (((n : ℝ) / (syl i : ℝ)) / ((n / syl i : ℕ) : ℝ)) := by
        rw [hsplit]; ring
    _ ≤ ((n / syl i : ℕ) : ℝ) * Real.log (syl i) +
        ((n / syl i : ℕ) : ℝ) * (1 / ((n / syl i : ℕ) : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlog (le_of_lt hqR)
        linarith
    _ = ((n / syl i : ℕ) : ℝ) * Real.log (syl i) + 1 := by
        rw [mul_one_div, div_self (ne_of_gt hqR)]

theorem log_sylBlocks_le (n : ℕ) (hn : 3 ≤ n) :
    Real.log ((n.factorial : ℝ) / (sylBlocks n : ℝ))
      ≤ (n : ℝ) * Lw n + ((sylK n : ℝ) + 1) * Real.log n + Real.log ((n : ℝ) + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0:ℝ) < (n:ℝ) := by positivity
  have hlogk_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hnum := log_factorial_le' n hn1
  have hden : Real.log ((sylBlocks n : ℕ) : ℝ) =
      ∑ i ∈ sylAct n, Real.log (((n / syl i).factorial : ℕ) : ℝ) := by
    rw [sylBlocks, Nat.cast_prod]
    rw [Real.log_prod (fun i hi => by exact_mod_cast Nat.factorial_ne_zero (n / syl i))]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => syl i ≤ n)
      (fun i => Real.log (((n / syl i).factorial : ℕ) : ℝ))]
    have hzero : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ syl i ≤ n),
        Real.log (((n / syl i).factorial : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      have hlt : n < syl i := not_le.mp hi.2
      have hz : n / syl i = 0 := Nat.div_eq_of_lt hlt
      simp [hz]
    rw [hzero, add_zero]
    rfl
  have hterm : ∀ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ)
      - ((n / syl i : ℕ) : ℝ) + 1 ≤ Real.log (((n / syl i).factorial : ℕ) : ℝ) := by
    intro i hi
    have hsi : syl i ≤ n := (mem_sylAct.mp hi).2
    have hsinat : 0 < syl i := by have := syl_two_le i; omega
    have h1 : 1 ≤ n / syl i := (Nat.le_div_iff_mul_le hsinat).mpr (by simpa using hsi)
    exact log_factorial_ge (n / syl i) h1
  have hblocks_ge : (∑ i ∈ sylAct n, (((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ)
      - ((n / syl i : ℕ) : ℝ) + 1)) ≤ Real.log ((sylBlocks n : ℕ) : ℝ) := by
    rw [hden]
    exact Finset.sum_le_sum hterm
  have hsplit_sum : (∑ i ∈ sylAct n, (((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ)
      - ((n / syl i : ℕ) : ℝ) + 1))
      = (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ))
        - (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ)) + (sylK n : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      sylAct_card_cast]
  have hS_le : (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ)) ≤ (n:ℝ) - 1 := by
    have h1 : (∑ i ∈ sylAct n, n / syl i) + 1 ≤ n := by
      have h2 : (∑ i ∈ sylAct n, n / syl i) = ∑ i ∈ Finset.range (n + 1), n / syl i := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n+1)) (fun i => syl i ≤ n)]
        have hz : (∑ i ∈ (Finset.range (n+1)).filter (fun i => ¬ syl i ≤ n), n / syl i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_filter] at hi
          exact Nat.div_eq_of_lt (not_le.mp hi.2)
        rw [hz, add_zero]
        rfl
      rw [h2]
      exact syl_div_sum_le hn1 (le_refl n)
    have h3 : ((∑ i ∈ sylAct n, n / syl i : ℕ) : ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast h1
    have h4 : (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ)) = ((∑ i ∈ sylAct n, n / syl i : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    rw [h4]
    linarith
  have hK_low : (n:ℝ) - (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ)) ≤ (sylK n : ℝ) + 1 := by
    have hlow : ∀ i ∈ sylAct n, (n:ℝ)/(syl i : ℝ) - 1 ≤ ((n / syl i : ℕ) : ℝ) := by
      intro i hi
      have hsinat : 0 < syl i := by have := syl_two_le i; omega
      have hsiR : (0:ℝ) < (syl i : ℝ) := by exact_mod_cast hsinat
      have h1 : n < (n / syl i + 1) * syl i :=
        (Nat.div_lt_iff_lt_mul hsinat).mp (Nat.lt_succ_self _)
      have h2 : (n:ℝ) ≤ (((n / syl i : ℕ) : ℝ) + 1) * (syl i : ℝ) := by
        exact_mod_cast h1.le
      have h3 : (n:ℝ)/(syl i:ℝ) ≤ ((n / syl i : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hsiR]; linarith
      linarith
    have hsumlow : (∑ i ∈ sylAct n, ((n:ℝ)/(syl i : ℝ))) - (sylK n : ℝ) ≤
        ∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) := by
      have h := Finset.sum_le_sum hlow
      rw [Finset.sum_sub_distrib] at h
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, sylAct_card_cast] at h
      linarith
    have hinv := sum_sylAct_inv_ge hn2
    have hnR : (0:ℝ) < (n:ℝ) := by positivity
    have hbig : (n:ℝ) - 1 ≤ ∑ i ∈ sylAct n, ((n:ℝ)/(syl i : ℝ)) := by
      have h6 : (n:ℝ) * (1 - 1/(n:ℝ)) ≤ (n:ℝ) * ∑ i ∈ sylAct n, 1/(syl i : ℝ) :=
        mul_le_mul_of_nonneg_left hinv (le_of_lt hnR)
      have h7 : (n:ℝ) * (1 - 1/(n:ℝ)) = (n:ℝ) - 1 := by field_simp
      have h8 : (n:ℝ) * ∑ i ∈ sylAct n, 1/(syl i : ℝ) = ∑ i ∈ sylAct n, (n:ℝ)/(syl i : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_one_div]
      linarith
    linarith
  have hper_sum : (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) *
        Real.log ((n:ℝ)/((n / syl i : ℕ) : ℝ)))
      ≤ (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i)) + (sylK n : ℝ) := by
    have h := Finset.sum_le_sum (fun i hi => bwLocal332_per_term_le (n := n) hi)
    rw [Finset.sum_add_distrib] at h
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, sylAct_card_cast] at h
    exact h
  have hQid : (n:ℝ) * Real.log n -
        (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ))
      = (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n:ℝ)/((n / syl i : ℕ) : ℝ)))
        + ((n:ℝ) - ∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ)) * Real.log n := by
    have hper : ∀ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n:ℝ)/((n / syl i : ℕ) : ℝ))
        = ((n / syl i : ℕ) : ℝ) * Real.log n
          - ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ) := by
      intro i hi
      have hq : (0:ℝ) < ((n / syl i : ℕ) : ℝ) := by
        have hsi : syl i ≤ n := (mem_sylAct.mp hi).2
        have hsinat : 0 < syl i := by have := syl_two_le i; omega
        have h1 : 1 ≤ n / syl i := (Nat.le_div_iff_mul_le hsinat).mpr (by simpa using hsi)
        have h2 : ((1:ℕ) : ℝ) ≤ ((n / syl i : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [Real.log_div (by positivity) (ne_of_gt hq)]
      ring
    rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hW : (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i)) ≤ (n:ℝ) * Lw n := by
    have h1 : (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i))
        ≤ ∑ i ∈ sylAct n, ((n:ℝ)/(syl i : ℝ)) * Real.log (syl i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlogi : 0 ≤ Real.log (syl i) := by
        refine Real.log_nonneg ?_
        exact_mod_cast (show (1:ℕ) ≤ syl i by have := syl_two_le i; omega)
      have hq : ((n / syl i : ℕ) : ℝ) ≤ (n:ℝ)/(syl i : ℝ) := Nat.cast_div_le
      exact mul_le_mul_of_nonneg_right hq hlogi
    have h2 : (∑ i ∈ sylAct n, ((n:ℝ)/(syl i : ℝ)) * Real.log (syl i)) = (n:ℝ) * Lw n := by
      rw [Lw_eq_sum_sylAct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hblockspos : (0:ℝ) < ((sylBlocks n : ℕ) : ℝ) := by
    rw [sylBlocks, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hlogC : Real.log ((n.factorial : ℝ) / (sylBlocks n : ℝ)) =
      Real.log ((n.factorial:ℕ):ℝ) - Real.log ((sylBlocks n:ℕ):ℝ) := by
    rw [Real.log_div (by exact_mod_cast Nat.factorial_ne_zero n) (ne_of_gt hblockspos)]
  have hprod : ((n:ℝ) - ∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ)) * Real.log n ≤
      ((sylK n : ℝ) + 1) * Real.log n := mul_le_mul_of_nonneg_right hK_low hlogk_nonneg
  have hZA : Real.log ((n.factorial : ℝ) / (sylBlocks n : ℝ)) ≤
      ((n:ℝ) * Real.log n
        - (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ)))
      + Real.log ((n:ℝ) + 1) - (sylK n : ℝ) := by
    rw [hlogC]
    linarith [hnum, hblocks_ge, hsplit_sum, hS_le]
  have hZB : ((n:ℝ) * Real.log n
        - (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ)))
      ≤ (∑ i ∈ sylAct n, ((n / syl i : ℕ) : ℝ) * Real.log (syl i))
        + (sylK n : ℝ) + ((sylK n : ℝ) + 1) * Real.log n := by
    linarith [hQid, hper_sum, hprod]
  linarith [hZA, hZB, hW]


/-! ## Explicit logarithmic estimates -/

private lemma bwLocal332_log_le_div_490 : ∀ n : ℕ, 4096 ≤ n → Real.log n ≤ (n : ℝ) / 490 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      have h : Real.log ((4096 : ℕ) : ℝ) = 12 * Real.log 2 := by
        rw [show ((4096 : ℕ) : ℝ) = (2:ℝ)^12 by norm_num, Real.log_pow]
        norm_num
      have h2 := Real.log_two_lt_d9
      rw [h]
      norm_num
      linarith
  | succ n hn ih =>
      have hn0 : (0:ℝ) < (n:ℝ) := by positivity
      have h1 : Real.log ((n:ℝ) + 1) ≤ Real.log n + 1/(n:ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+1)/(n:ℝ) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have h2 : ((n:ℝ)+1)/(n:ℝ) - 1 = 1/(n:ℝ) := by field_simp; ring
        linarith
      have h2 : (1:ℝ)/(n:ℝ) ≤ 1/490 := by
        apply one_div_le_one_div_of_le (by norm_num)
        exact_mod_cast (show 490 ≤ n by omega)
      have hcast : ((n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

private lemma bwLocal332_log_le_sqrt_div : ∀ n : ℕ, 10^13 ≤ n → Real.log n ≤ Real.sqrt n / 100 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      have hlog : Real.log (((10:ℕ)^13 : ℕ) : ℝ) ≤ 30 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 30 by norm_num) 60
        have hsum : (((10:ℕ)^13 : ℕ) : ℝ) <
            ∑ i ∈ Finset.range 60, (30:ℝ)^i / ((i.factorial:ℕ):ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        exact le_of_lt (lt_of_lt_of_le hsum h)
      have hs : (30:ℝ) ≤ Real.sqrt (((10:ℕ)^13 : ℕ) : ℝ) / 100 := by
        rw [le_div_iff₀ (by norm_num)]
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      exact le_trans hlog hs
  | succ n hn ih =>
      have hn0 : (0:ℝ) < (n:ℝ) := by positivity
      have hcast : ((n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
      have h1 : Real.log ((n:ℝ) + 1) ≤ Real.log n + 1/(n:ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+1)/(n:ℝ) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have h2 : ((n:ℝ)+1)/(n:ℝ) - 1 = 1/(n:ℝ) := by field_simp; ring
        linarith
      have hbig : Real.sqrt ((n:ℝ) + 1) ≤ (n:ℝ)/1000000 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by norm_num : (0:ℝ) < (1000000:ℝ)^2)]
        have h13 : (10:ℕ)^13 ≤ n := by
          have : (4096:ℕ) ≤ n := by omega
          omega
        have h13' : ((10:ℝ)^13) ≤ (n:ℝ) := by exact_mod_cast h13
        nlinarith [h13']
      have hxle : Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ) ≤ 2 * (n:ℝ)/1000000 := by
        have hs := Real.sqrt_le_sqrt (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
        linarith
      have hdiff : Real.sqrt ((n:ℝ)+1) - Real.sqrt (n:ℝ) =
          1/(Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) := by
        have h1 : Real.sqrt ((n:ℝ)+1)^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n:ℝ)^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
        have hpos : 0 < Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ) := by
          have h3 := Real.sqrt_pos.mpr (show (0:ℝ) < (n:ℝ)+1 by positivity)
          have h4 := Real.sqrt_nonneg (n:ℝ)
          linarith
        rw [eq_div_iff (ne_of_gt hpos)]
        nlinarith
      have hx100 : (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) * 100 ≤ (n:ℝ) := by
        have h1 : (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) * 100 ≤ (2 * (n:ℝ)/1000000) * 100 := by
          nlinarith [hxle]
        have h2 : (2 * (n:ℝ)/1000000) * 100 ≤ (n:ℝ) := by nlinarith
        linarith
      have hstep : (Real.sqrt ((n:ℝ)+1) - Real.sqrt (n:ℝ))/100 ≥ 1/(n:ℝ) := by
        have hxpos : (0:ℝ) < (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) * 100 := by
          have h3 := Real.sqrt_pos.mpr (show (0:ℝ) < (n:ℝ)+1 by linarith)
          have h4 := Real.sqrt_nonneg (n:ℝ)
          nlinarith
        have hfin : (1:ℝ)/(n:ℝ) ≤ 1/((Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) * 100) :=
          one_div_le_one_div_of_le hxpos hx100
        rw [hdiff, div_div]
        exact hfin
      rw [hcast]
      linarith [h1, ih, hstep]

/-! ## The endgame -/

private lemma bwLocal332_sylK_le_five (n : ℕ) (h : n < syl 5) : sylK n ≤ 5 := by
  have hsub : sylAct n ⊆ Finset.range 5 := by
    intro i hi
    rw [Finset.mem_range]
    by_contra h5
    push_neg at h5
    have hs : syl 5 ≤ syl i := syl_mono h5
    have hi' := (mem_sylAct.mp hi).2
    rw [bwLocal332_syl_five_val] at h hs
    omega
  have := Finset.card_le_card hsub
  simpa [sylK, Finset.card_range] using this

private lemma bwLocal332_sylK_le_six (n : ℕ) (h : n < syl 6) : sylK n ≤ 6 := by
  have hsub : sylAct n ⊆ Finset.range 6 := by
    intro i hi
    rw [Finset.mem_range]
    by_contra h5
    push_neg at h5
    have hs : syl 6 ≤ syl i := syl_mono h5
    have hi' := (mem_sylAct.mp hi).2
    rw [bwLocal332_syl_six_val] at h hs
    omega
  have := Finset.card_le_card hsub
  simpa [sylK, Finset.card_range] using this

private lemma bwLocal332_caseA (k : ℕ) (hk : 4096 ≤ k) (hK : (sylK k : ℝ) ≤ 5) :
    (k:ℝ) * Lw k + ((sylK k : ℝ) + 1) * Real.log k + Real.log ((k:ℝ)+1) ≤ 1.1 * (k:ℝ) := by
  have hLw := Lw_le k
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkR : (4096:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hlogk := bwLocal332_log_le_div_490 k hk
  have hlogk1 := bwLocal332_log_le_div_490 (k+1) (by omega)
  have hcast : ((k+1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlogk1
  have h1 : (k:ℝ) * Lw k ≤ (k:ℝ) * 1.083 := mul_le_mul_of_nonneg_left hLw (le_of_lt hk0)
  have h2 : ((sylK k : ℝ) + 1) * Real.log k ≤ 6 * Real.log k := by
    have hlogknn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ k by omega))
    nlinarith
  have h3 : 6 * Real.log k ≤ 6 * ((k:ℝ)/490) := by linarith
  have h4 : Real.log ((k:ℝ)+1) ≤ ((k:ℝ)+1)/490 := hlogk1
  have h5 : 6 * ((k:ℝ)/490) + ((k:ℝ)+1)/490 ≤ 0.017 * (k:ℝ) := by linarith
  linarith [h1, h2, h3, h4, h5]

private lemma bwLocal332_caseB (k : ℕ) (hk : 3263443 ≤ k) (hK : (sylK k : ℝ) ≤ 6) :
    (k:ℝ) * Lw k + ((sylK k : ℝ) + 1) * Real.log k + Real.log ((k:ℝ)+1) ≤ 1.1 * (k:ℝ) := by
  have hLw := Lw_le k
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkR : (3263443:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hlogk := bwLocal332_log_le_div_490 k (by omega)
  have hlogk1 := bwLocal332_log_le_div_490 (k+1) (by omega)
  have hcast : ((k+1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlogk1
  have h1 : (k:ℝ) * Lw k ≤ (k:ℝ) * 1.083 := mul_le_mul_of_nonneg_left hLw (le_of_lt hk0)
  have h2 : ((sylK k : ℝ) + 1) * Real.log k ≤ 7 * Real.log k := by
    have hlogknn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ k by omega))
    nlinarith
  have h3 : 7 * Real.log k ≤ 7 * ((k:ℝ)/490) := by linarith
  have h4 : Real.log ((k:ℝ)+1) ≤ ((k:ℝ)+1)/490 := hlogk1
  have h5 : 7 * ((k:ℝ)/490) + ((k:ℝ)+1)/490 ≤ 0.017 * (k:ℝ) := by linarith
  linarith [h1, h2, h3, h4, h5]

private lemma bwLocal332_caseC (k : ℕ) (hk : 10650056950807 ≤ k)
    (hKlog : (sylK k : ℝ) ≤ Real.log k / Real.log 2 + 1) :
    (k:ℝ) * Lw k + ((sylK k : ℝ) + 1) * Real.log k + Real.log ((k:ℝ)+1) ≤ 1.1 * (k:ℝ) := by
  have hLw := Lw_le k
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkbig : (10650056950807:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hinv2 : 1 / Real.log 2 ≤ 1.4428 := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith [Real.log_two_gt_d9]
  have hlogknn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ k by omega))
  have hK1 : (sylK k : ℝ) + 1 ≤ 1.4428 * Real.log k + 2 := by
    have h : Real.log k / Real.log 2 ≤ 1.4428 * Real.log k := by
      calc Real.log k / Real.log 2 = (1 / Real.log 2) * Real.log k := by ring
        _ ≤ 1.4428 * Real.log k := mul_le_mul_of_nonneg_right hinv2 hlogknn
    linarith
  have hk13 : 10^13 ≤ k := by
    have : (10:ℕ)^13 ≤ 10650056950807 := by norm_num
    omega
  have hlogk := bwLocal332_log_le_sqrt_div k hk13
  have hsk : (0:ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hsq : Real.sqrt k * Real.sqrt k = (k:ℝ) := by
    rw [← sq]
    exact Real.sq_sqrt (by exact_mod_cast Nat.zero_le k)
  have hsk1 : (1:ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (by omega : 1 ≤ k)
  have hsk1000 : (1000:ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1000000:ℕ) ≤ k := by
      have : (10:ℕ)^13 ≤ k := hk13
      omega
    exact_mod_cast this
  have hskdiv : Real.sqrt k ≤ (k:ℝ)/1000 := by nlinarith [hsk1000, hsk, hsq]
  have h1 : (k:ℝ) * Lw k ≤ (k:ℝ) * 1.083 := mul_le_mul_of_nonneg_left hLw (le_of_lt hk0)
  have h2 : ((sylK k : ℝ) + 1) * Real.log k ≤ (1.4428 * Real.log k + 2) * Real.log k :=
    mul_le_mul_of_nonneg_right hK1 hlogknn
  have h3 : (1.4428 * Real.log k + 2) * Real.log k ≤
      (1.4428 * (Real.sqrt k/100) + 2) * (Real.sqrt k/100) := by
    apply mul_le_mul
    · linarith [hlogk]
    · exact hlogk
    · exact Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ k by omega))
    · positivity
  have hmid : (1.4428 * (Real.sqrt k/100) + 2) * (Real.sqrt k/100) ≤ 0.00017428 * (k:ℝ) := by
    nlinarith [hsq, hsk, hskdiv]
  have hcast : ((k+1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
  have h4 : Real.log ((k:ℝ)+1) ≤ Real.sqrt ((k:ℝ)+1)/100 := by
    have h := bwLocal332_log_le_sqrt_div (k+1) (by omega)
    rwa [hcast] at h
  have hsqrt1 : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt k + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h := Real.sq_sqrt (show (0:ℝ) ≤ (k:ℝ) by positivity)
    nlinarith [hsk]
  have h6 : Real.sqrt ((k:ℝ)+1)/100 ≤ 0.00001 * (k:ℝ) + 0.01 := by
    nlinarith [hsqrt1, hskdiv]
  linarith [h1, h2, h3, hmid, h4, h6, hkbig]

theorem log_ulcm_le (k : ℕ) (hk : 19 ≤ k) : Real.log (ulcm k) ≤ 1.1 * k := by
  rcases lt_or_ge k 4096 with hk' | hk'
  · have h := ulcm_le_three_pow_small k hk'
    have hpos : (0:ℝ) < (ulcm k : ℝ) := by exact_mod_cast ulcm_pos k
    have hcast : (ulcm k : ℝ) ≤ (3:ℝ)^k := by
      have h2 : ((ulcm k : ℕ):ℝ) ≤ ((3^k : ℕ):ℝ) := by exact_mod_cast h
      simpa using h2
    have hlog : Real.log (ulcm k) ≤ (k:ℝ) * Real.log 3 := by
      have := Real.log_le_log hpos hcast
      rwa [Real.log_pow] at this
    have h3 : Real.log 3 ≤ 1.1 := by
      have := Real.log_three_lt_d9
      linarith
    have hk0 : (0:ℝ) ≤ (k:ℝ) := by positivity
    nlinarith
  · have hk3 : 3 ≤ k := by omega
    have hdvd := syl_divisibility k
    have hMpos : 0 < sylBlocks k := by
      rw [sylBlocks]
      exact Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hle : (ulcm k : ℝ) ≤ (k.factorial : ℝ) / (sylBlocks k : ℝ) := by
      have h1 : ulcm k * sylBlocks k ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hdvd
      have h2 : (ulcm k : ℝ) * (sylBlocks k : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast h1
      rw [le_div_iff₀ (by exact_mod_cast hMpos)]
      exact h2
    have hlog1 : Real.log (ulcm k) ≤
        Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) :=
      Real.log_le_log (by exact_mod_cast ulcm_pos k) hle
    have hlog2 := le_trans hlog1 (log_sylBlocks_le k hk3)
    rcases lt_or_ge k 3263443 with hA | hB
    · exact le_trans hlog2 (bwLocal332_caseA k hk' (by exact_mod_cast bwLocal332_sylK_le_five k hA))
    · rcases lt_or_ge k 10650056950807 with hB1 | hB2
      · exact le_trans hlog2 (bwLocal332_caseB k hB (by exact_mod_cast bwLocal332_sylK_le_six k hB1))
      · exact le_trans hlog2 (bwLocal332_caseC k hB2 (sylK_le_log k (by omega)))

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_13 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num_13`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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


open Finset

/-! ### Numeric bounds for `exp`/`log` -/

lemma num13_log_17_lt : Real.log 1.7 < 0.532 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ (0.532:ℝ) by norm_num) 7
  have hsum : (1.7:ℝ) < ∑ i ∈ Finset.range 7, (0.532:ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma num13_log_three_lt : Real.log 3 < 1.1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ (1.1:ℝ) by norm_num) 9
  have hsum : (3:ℝ) < ∑ i ∈ Finset.range 9, (1.1:ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma num13_log_285_le : Real.log 28.5 ≤ 3.35 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ (3.35:ℝ) by norm_num) 14
  have hsum : (28.5:ℝ) ≤ ∑ i ∈ Finset.range 14, (3.35:ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma num13_log_le_point05 {x : ℝ} (hx : 1600 ≤ x) : Real.log x ≤ 0.05 * x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ 2 * Real.sqrt x := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    linarith
  have hs : 40 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hsn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [hs, hs2, hsn]

/-! ### Parameter facts -/

lemma num13_log_2rd_ge_1385 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (1.385:ℝ) ≤ Real.log (2 * r * d) := by
  have h4 : Real.log 4 ≤ Real.log (2 * r * d) :=
    Real.log_le_log (by norm_num) (two_rd_ge_four hr hd)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

lemma num13_pD_ge_1600 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : (1600:ℝ) ≤ pD r d σ := by
  have h := pD_low hr hd σ hσ
  have hL : (4:ℝ)/3 ≤ Real.log (2 * r * d) := log_2rd_ge hr hd
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : (4:ℝ) ≤ (r:ℝ)^r := by
    have h2 : (2:ℝ)^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hr2 2
    have h3 : (r:ℝ)^2 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) hr
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ (r:ℝ)^2 := h2
      _ ≤ (r:ℝ)^r := h3
  have h2 : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    have h3 : (3:ℕ) ≤ r+1 := by omega
    calc (32768:ℝ) = 32^3 := by norm_num
      _ ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) h3
  have hnn : (0:ℝ) ≤ 2 * (r:ℝ)^r := by positivity
  have s1 : (8:ℝ) ≤ 2 * (r:ℝ)^r := by linarith
  have s2 : (8*32768:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) := by
    have hh := mul_le_mul s1 h2 (by norm_num) hnn
    simpa using hh
  have hnn2 : (0:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) := by positivity
  have s3 : (8*32768:ℝ) * 1 ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) := by
    have hh := mul_le_mul s2 hd1 (by norm_num) hnn2
    simpa using hh
  have hnn3 : (0:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) := by positivity
  have s4 : (8*32768:ℝ) * ((4:ℝ)/3) ≤
      2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d) := by
    have hh := mul_le_mul s3 hL (by norm_num) hnn3
    simpa using hh
  linarith

lemma num13_rD_low {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (500000:ℝ) * Real.log (2 * r * d) ≤ (r:ℝ) * pD r d σ := by
  have h := pD_low hr hd σ hσ
  have hr0 : (0:ℝ) ≤ (r:ℝ) := by positivity
  have hkey : (r:ℝ) * (2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d))
      = 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d) := by
    rw [pow_succ]; ring
  have hmul : 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d)
      ≤ (r:ℝ) * pD r d σ := by
    have hh := mul_le_mul_of_nonneg_left h hr0
    rwa [hkey] at hh
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : (16:ℝ) ≤ 2 * (r:ℝ)^(r+1) := by
    have h3 : (3:ℕ) ≤ r+1 := by omega
    have h4 : (8:ℝ) ≤ (r:ℝ)^(r+1) := by
      calc (8:ℝ) = 2^3 := by norm_num
        _ ≤ (2:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) h3
        _ ≤ (r:ℝ)^(r+1) := pow_le_pow_left₀ (by norm_num) hr2 (r+1)
    linarith
  have h2 : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    have h3 : (3:ℕ) ≤ r+1 := by omega
    calc (32768:ℝ) = 32^3 := by norm_num
      _ ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) h3
  have hcoef : (500000:ℝ) ≤ 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) := by
    have hn1 : (0:ℝ) ≤ 2 * (r:ℝ)^(r+1) := by positivity
    have s2 : (16*32768:ℝ) ≤ 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) := by
      have hh := mul_le_mul h1 h2 (by norm_num) hn1
      simpa using hh
    have hn2 : (0:ℝ) ≤ 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) := by positivity
    have s3 : (16*32768:ℝ) * 1 ≤ 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) := by
      have hh := mul_le_mul s2 hd1 (by norm_num) hn2
      simpa using hh
    linarith
  have hLnn : (0:ℝ) ≤ Real.log (2 * r * d) := le_of_lt (log_2rd_pos hr hd)
  calc (500000:ℝ) * Real.log (2 * r * d)
      ≤ (2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ)) * Real.log (2 * r * d) :=
        mul_le_mul_of_nonneg_right hcoef hLnn
    _ = 2 * (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d) := by ring
    _ ≤ (r:ℝ) * pD r d σ := hmul

lemma num13_rD_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : (692000:ℝ) ≤ (r:ℝ) * pD r d σ := by
  have h := num13_rD_low hr hd σ hσ
  have hL := num13_log_2rd_ge_1385 hr hd
  nlinarith

lemma num13_r_le_pD {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : (r:ℝ) ≤ pD r d σ := by
  have h := pD_low hr hd σ hσ
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : (r:ℝ) ≤ 2 * (r:ℝ)^r := by
    have hrr : (r:ℝ)^1 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ r)
    rw [pow_one] at hrr
    linarith [hrr]
  have h2 : (1:ℝ) ≤ (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d) := by
    have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
    have hL : (1:ℝ) ≤ Real.log (2 * r * d) := by linarith [log_2rd_ge hr hd]
    have s1 : (1:ℝ) ≤ (32:ℝ)^(r+1) * (d:ℝ) := by
      have hh := mul_le_mul h32 hd1 (by norm_num) (by norm_num)
      simpa using hh
    have hh := mul_le_mul s1 hL (by norm_num) (by linarith)
    simpa using hh
  have hnn : (0:ℝ) ≤ 2 * (r:ℝ)^r := by positivity
  calc (r:ℝ) ≤ 2 * (r:ℝ)^r := h1
    _ ≤ 2 * (r:ℝ)^r * ((32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d)) := by nlinarith [h2, hnn]
    _ = 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2 * r * d) := by ring
    _ ≤ pD r d σ := h


lemma num13_hpart {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * ((pD0 r d σ : ℝ) + 1)
      ≤ 1.728 * (r : ℝ) * pD r d σ := by
  have hLpos : 0 < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hL1385 : (1.385:ℝ) ≤ Real.log (2 * r * d) := num13_log_2rd_ge_1385 hr hd
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD0 : (pD0 r d σ : ℝ) + 1
      ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1 := by
    have h := pD0_le hr hd σ hσ
    linarith
  have hRD : (500000:ℝ) * Real.log (2 * r * d) ≤ (r:ℝ) * pD r d σ :=
    num13_rD_low hr hd σ hσ
  have hlog57 : Real.log (57 * (r:ℝ) * (d:ℝ)) = Real.log 28.5 + Real.log (2 * (r:ℝ) * (d:ℝ)) := by
    have h1 : (57:ℝ) * (r:ℝ) * (d:ℝ) = 28.5 * (2 * (r:ℝ) * (d:ℝ)) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity)]
  have hmu : 2 / (57 * (r:ℝ) * (d:ℝ)) ≤ 0.0176 := by
    have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hrd : (2:ℝ) ≤ (r:ℝ) * (d:ℝ) := by
      simpa using mul_le_mul hr2 hd1 (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hA : Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))
      ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) + 3.3676 := by
    rw [hlog57]
    have h1 := num13_log_285_le
    linarith
  have hC2 : (3.3676:ℝ) ≤ 2.44 * Real.log (2 * r * d) := by linarith
  have hCdiv : (3.3676:ℝ) / (2 * Real.log (2 * r * d)) ≤ 1.22 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum : Real.log (2 * r * d) + (3.3676:ℝ) ≤ 0.008 * ((r:ℝ) * pD r d σ) := by
    have h1 : Real.log (2 * r * d) + 3.3676 ≤ 3.44 * Real.log (2 * r * d) := by linarith
    have h2 : (3.44:ℝ) * Real.log (2 * r * d) ≤ 0.008 * ((r:ℝ) * pD r d σ) := by
      have h3 : (0.008:ℝ) * (500000 * Real.log (2 * r * d))
          ≤ 0.008 * ((r:ℝ) * pD r d σ) := mul_le_mul_of_nonneg_left hRD (by norm_num)
      linarith
    linarith
  have hmul : (Real.log (2 * r * d) + 3.3676)
        * ((r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1)
      = (r:ℝ) * pD r d σ / 2 + ((r:ℝ) * pD r d σ) * 3.3676 / (2 * Real.log (2 * r * d))
        + Real.log (2 * r * d) + 3.3676 := by
    field_simp
    ring
  have hmid : ((r:ℝ) * pD r d σ) * 3.3676 / (2 * Real.log (2 * r * d))
      ≤ 1.22 * ((r:ℝ) * pD r d σ) := by
    rw [mul_div_assoc]
    have h1 : ((r:ℝ) * pD r d σ) * (3.3676 / (2 * Real.log (2 * r * d)))
        ≤ ((r:ℝ) * pD r d σ) * 1.22 :=
      mul_le_mul_of_nonneg_left hCdiv (by positivity)
    linarith
  have hchain : (Real.log (2 * r * d) + 3.3676)
        * ((r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1)
      ≤ 1.728 * ((r:ℝ) * pD r d σ) := by
    rw [hmul]
    nlinarith [hmid, hsum]
  calc (Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * ((pD0 r d σ : ℝ) + 1)
      ≤ (Real.log (2 * r * d) + 3.3676)
          * ((r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1) :=
        mul_le_mul hA hD0 (by positivity) (by linarith)
    _ ≤ 1.728 * ((r:ℝ) * pD r d σ) := hchain
    _ = 1.728 * (r:ℝ) * pD r d σ := by ring

lemma num13_xpart {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    ((pD0 r d σ : ℝ) + 1) ≤ 0.399 * ((r:ℝ) * pD r d σ) := by
  have hLpos : 0 < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hL43 : (4:ℝ)/3 ≤ Real.log (2 * r * d) := log_2rd_ge hr hd
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD0 : (pD0 r d σ : ℝ) + 1
      ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1 := by
    have h := pD0_le hr hd σ hσ
    linarith
  have hRD : (692000:ℝ) ≤ (r:ℝ) * pD r d σ := num13_rD_ge hr hd σ hσ
  have hup : (0:ℝ) < (r:ℝ) * pD r d σ := by positivity
  have h1 : (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d))
      ≤ 0.375 * ((r:ℝ) * pD r d σ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2L : (1:ℝ) ≤ 0.375 * (2 * Real.log (2 * r * d)) := by linarith
    calc (r:ℝ) * pD r d σ = 1 * ((r:ℝ) * pD r d σ) := by ring
      _ ≤ (0.375 * (2 * Real.log (2 * r * d))) * ((r:ℝ) * pD r d σ) :=
            mul_le_mul_of_nonneg_right h2L (le_of_lt hup)
      _ = 0.375 * ((r:ℝ) * pD r d σ) * (2 * Real.log (2 * r * d)) := by ring
  have h2 : (1:ℝ) ≤ 0.024 * ((r:ℝ) * pD r d σ) := by linarith
  linarith

lemma num13_logN {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    Real.log ((h : ℝ) * (pD0 r d σ + 1) * ∏ j, ((pDj r d σ j : ℝ) + 1))
      ≤ 0.001 * (h : ℝ) * (pT r d σ : ℝ) := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hhpos : (0:ℝ) < (h:ℝ) := by linarith
  have hLpos : 0 < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD1600 : (1600:ℝ) ≤ pD r d σ := num13_pD_ge_1600 hr hd σ hσ
  have hlogD : Real.log (pD r d σ) ≤ 0.05 * pD r d σ := num13_log_le_point05 hD1600
  have hDr : (r:ℝ) ≤ pD r d σ := num13_r_le_pD hr hd σ hσ
  have hlogr : Real.log (r:ℝ) ≤ Real.log (pD r d σ) := Real.log_le_log hrpos hDr
  have hRD : (692000:ℝ) ≤ (r:ℝ) * pD r d σ := num13_rD_ge hr hd σ hσ
  have hT : (11:ℝ) * (r:ℝ) * pD r d σ ≤ (pT r d σ : ℝ) := pT_ge hr hd σ hσ
  have hD0 : (pD0 r d σ : ℝ) + 1
      ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1 := by
    have h := pD0_le hr hd σ hσ
    linarith
  have hprod : ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1) ≤ (pD r d σ / (r:ℝ) + 1)^r := by
    have h1 : ∀ j : Fin r, ((pDj r d σ j : ℝ) + 1) ≤ pD r d σ / (r:ℝ) + 1 := by
      intro j
      have := pDj_le_r hr hd σ hσ j
      linarith
    calc ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1)
        ≤ ∏ _j : Fin r, (pD r d σ / (r:ℝ) + 1) :=
          prod_le_prod_of_nonneg (fun j _ => by positivity) (fun j _ => h1 j)
      _ = (pD r d σ / (r:ℝ) + 1)^r := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA2 : (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1 ≤ (r:ℝ) * pD r d σ := by
    have hL1 : (1:ℝ) ≤ Real.log (2 * r * d) := by linarith [log_2rd_ge hr hd]
    have h2 : (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) ≤ (r:ℝ) * pD r d σ / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith [h2, hRD]
  have hA3 : pD r d σ / (r:ℝ) + 1 ≤ pD r d σ := by
    have h1 : pD r d σ / (r:ℝ) ≤ pD r d σ / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hDpos) (by norm_num) (by linarith)
    linarith [h1, hD1600]
  have hAle : (h:ℝ) * ((pD0 r d σ : ℝ) + 1) * ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1)
      ≤ (h:ℝ) * ((r:ℝ) * pD r d σ) * (pD r d σ)^r := by
    have hh0 : (0:ℝ) ≤ (h:ℝ) := le_of_lt hhpos
    have hstep1 : (h:ℝ) * ((pD0 r d σ : ℝ) + 1) ≤ (h:ℝ) * ((r:ℝ) * pD r d σ) := by
      calc (h:ℝ) * ((pD0 r d σ : ℝ) + 1)
          ≤ (h:ℝ) * ((r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) + 1) :=
            mul_le_mul_of_nonneg_left hD0 hh0
        _ ≤ (h:ℝ) * ((r:ℝ) * pD r d σ) := mul_le_mul_of_nonneg_left hA2 hh0
    have hpnn : (0:ℝ) ≤ ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1) :=
      Finset.prod_nonneg (fun j _ => by positivity)
    have hstep2 : ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1) ≤ (pD r d σ)^r := by
      calc ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1) ≤ (pD r d σ / (r:ℝ) + 1)^r := hprod
        _ ≤ (pD r d σ)^r := pow_le_pow_left₀ (by positivity) hA3 r
    have hb : (0:ℝ) ≤ (h:ℝ) * ((r:ℝ) * pD r d σ) :=
      le_of_lt (mul_pos hhpos (mul_pos hrpos hDpos))
    exact mul_le_mul hstep1 hstep2 hpnn hb
  have hApos : 0 < (h:ℝ) * ((pD0 r d σ : ℝ) + 1) * ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1) := by
    have h1 : (0:ℝ) < (h:ℝ) * ((pD0 r d σ : ℝ) + 1) := by positivity
    have h2 : (0:ℝ) < ∏ j : Fin r, ((pDj r d σ j : ℝ) + 1) :=
      Finset.prod_pos (fun j _ => by positivity)
    exact mul_pos h1 h2
  have hBpos : 0 < (h:ℝ) * ((r:ℝ) * pD r d σ) * (pD r d σ)^r :=
    mul_pos (mul_pos hhpos (mul_pos hrpos hDpos)) (pow_pos hDpos r)
  have hlog1 : Real.log ((h:ℝ) * ((r:ℝ) * pD r d σ) * (pD r d σ)^r)
      = Real.log (h:ℝ) + Real.log (r:ℝ) + (1 + (r:ℝ)) * Real.log (pD r d σ) := by
    rw [Real.log_mul (mul_pos hhpos (mul_pos hrpos hDpos)).ne' (pow_pos hDpos r).ne']
    rw [Real.log_mul hhpos.ne' (mul_pos hrpos hDpos).ne']
    rw [Real.log_mul hrpos.ne' hDpos.ne']
    rw [Real.log_pow]
    ring
  have h1 : Real.log (h:ℝ) ≤ 0.0015 * ((h:ℝ) * ((r:ℝ) * pD r d σ)) := by
    have hlogh : Real.log (h:ℝ) ≤ (h:ℝ) := by
      have := Real.log_le_sub_one_of_pos hhpos
      linarith
    have h2 : (1:ℝ) ≤ 0.0015 * ((r:ℝ) * pD r d σ) := by linarith
    have hh0 : (0:ℝ) ≤ (h:ℝ) := le_of_lt hhpos
    nlinarith [hlogh, h2, hh0]
  have h2 : Real.log (r:ℝ) + ((r:ℝ) + 1) * Real.log (pD r d σ)
      ≤ 0.0085 * ((h:ℝ) * ((r:ℝ) * pD r d σ)) := by
    have hDnn : (0:ℝ) ≤ pD r d σ := le_of_lt hDpos
    have h3 : ((r:ℝ) + 2) * Real.log (pD r d σ)
        ≤ ((r:ℝ) + 2) * (0.05 * pD r d σ) :=
      mul_le_mul_of_nonneg_left hlogD (by linarith)
    have h4 : ((r:ℝ) + 2) * (0.05 * pD r d σ) ≤ 0.1 * ((r:ℝ) * pD r d σ) := by
      have h5 : (r:ℝ) + 2 ≤ 2 * (r:ℝ) := by linarith
      have h6 : (0:ℝ) ≤ 0.05 * pD r d σ := mul_nonneg (by norm_num) hDnn
      have h7 : ((r:ℝ) + 2) * (0.05 * pD r d σ) ≤ (2 * (r:ℝ)) * (0.05 * pD r d σ) :=
        mul_le_mul_of_nonneg_right h5 h6
      linarith [h7]
    have h6 : (0.1:ℝ) * ((r:ℝ) * pD r d σ) ≤ 0.0085 * ((h:ℝ) * ((r:ℝ) * pD r d σ)) := by
      have h7 : (0.1:ℝ) ≤ 0.0085 * (h:ℝ) := by linarith
      have h8 : (0:ℝ) ≤ (r:ℝ) * pD r d σ := mul_nonneg (le_of_lt hrpos) hDnn
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      linarith [h9]
    linarith [h3, h4, h6, hlogr]
  calc Real.log ((h : ℝ) * (pD0 r d σ + 1) * ∏ j, ((pDj r d σ j : ℝ) + 1))
      ≤ Real.log ((h:ℝ) * ((r:ℝ) * pD r d σ) * (pD r d σ)^r) :=
        Real.log_le_log hApos hAle
    _ = Real.log (h:ℝ) + Real.log (r:ℝ) + (1 + (r:ℝ)) * Real.log (pD r d σ) := hlog1
    _ ≤ 0.0015 * ((h:ℝ) * ((r:ℝ) * pD r d σ))
        + 0.0085 * ((h:ℝ) * ((r:ℝ) * pD r d σ)) := by linarith [h1, h2]
    _ = 0.01 * ((h:ℝ) * ((r:ℝ) * pD r d σ)) := by ring
    _ ≤ 0.011 * ((h:ℝ) * ((r:ℝ) * pD r d σ)) := by
        have hh0 : (0:ℝ) ≤ (h:ℝ) := le_of_lt hhpos
        have h9 : (0:ℝ) ≤ (r:ℝ) * pD r d σ := mul_nonneg (le_of_lt hrpos) (le_of_lt hDpos)
        have : (0:ℝ) ≤ (h:ℝ) * ((r:ℝ) * pD r d σ) := mul_nonneg hh0 h9
        linarith
    _ ≤ 0.001 * (h : ℝ) * (pT r d σ : ℝ) := by
        have hh0 : (0:ℝ) ≤ 0.001 * (h:ℝ) := by positivity
        have h9 := mul_le_mul_of_nonneg_left hT hh0
        linarith [h9]

/-- BW §13–14 decimals behind (13): `log 1·7 < 0·028h` (`h ≥ 19`); `(log u(h) − h)t₀ ≤ 0·1hT` (from `u(h) ≤ 3^h`); `μ = 57rd` gives `{(log μ + 2/μ)h + |z|/μ}(D₀+1) ≤ (0·108S + 0·007|z|)D/d`; (11) `log N ≤ 0·001hT`. Checked numerically (ratios ≤ 0·993). -/
theorem num_13 {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (t0 : ℕ) (ht0 : (t0 : ℝ) ≤ pT r d σ) (x : ℝ) (hx : 0 ≤ x) :
    Real.log 1.7 < 0.028 * h ∧
      (Real.log (ulcm h) - h) * t0 ≤ 0.1 * h * pT r d σ ∧
      ((Real.log (57 * r * d) + 2 / (57 * r * d)) * h + x / (57 * r * d)) * (pD0 r d σ + 1) ≤
        (0.108 * (pS r d h : ℝ) + 0.007 * x) * pD r d σ / d ∧
      Real.log ((h : ℝ) * (pD0 r d σ + 1) * ∏ j, ((pDj r d σ j : ℝ) + 1)) ≤
        0.001 * h * pT r d σ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h17 := num13_log_17_lt
    have h19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have h2 : (0.028:ℝ) * 19 ≤ 0.028 * (h:ℝ) := by linarith
    linarith
  · have hlogu : Real.log (ulcm h : ℝ) ≤ (h:ℝ) * 1.1 := by
      have h := log_ulcm_le h hh
      linarith
    have hkey : Real.log (ulcm h) - (h:ℝ) ≤ 0.1 * (h:ℝ) := by linarith
    have ht0nn : (0:ℝ) ≤ (t0:ℝ) := Nat.cast_nonneg _
    calc (Real.log (ulcm h) - (h:ℝ)) * (t0:ℝ)
        ≤ (0.1 * (h:ℝ)) * (t0:ℝ) := mul_le_mul_of_nonneg_right hkey ht0nn
      _ = 0.1 * (h:ℝ) * (t0:ℝ) := by ring
      _ ≤ 0.1 * (h:ℝ) * (pT r d σ : ℝ) := by
          have h2 : (t0:ℝ) ≤ (pT r d σ : ℝ) := ht0
          have h3 : (0:ℝ) ≤ 0.1 * (h:ℝ) := by positivity
          nlinarith [h2, h3]
  · have hpart := num13_hpart hr hd σ hσ
    have xpart := num13_xpart hr hd σ hσ
    have hh0 : (0:ℝ) ≤ (h:ℝ) := by positivity
    have hr0 : (0:ℝ) < (r:ℝ) := by
      have : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
      linarith
    have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
    have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
      simp only [pS]; push_cast; ring
    have h1 : (Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
          * ((pD0 r d σ : ℝ) + 1)
        ≤ 1.728 * (r:ℝ) * pD r d σ * (h:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hpart hh0
      linarith [h]
    have h2 : x / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
        ≤ 0.007 * x * pD r d σ / (d:ℝ) := by
      have hstep : x / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
          ≤ x / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ)) :=
        mul_le_mul_of_nonneg_left xpart (by positivity)
      have hxe : x / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ))
          = 0.007 * x * pD r d σ / (d:ℝ) := by
        field_simp
        ring
      rw [hxe] at hstep
      exact hstep
    rw [add_mul]
    have hS3 : (0.108:ℝ) * (pS r d h : ℝ) * pD r d σ / (d:ℝ)
        = 1.728 * (r:ℝ) * pD r d σ * (h:ℝ) := by
      rw [hS]; field_simp; ring
    have hRHS : (0.108 * (pS r d h : ℝ) + 0.007 * x) * pD r d σ / (d:ℝ)
        = 0.108 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) + 0.007 * x * pD r d σ / (d:ℝ) := by
      ring
    rw [hRHS, hS3]
    linarith [h1, h2]
  · exact num13_logN hr hd hh σ hσ

end Work.BW

end

/- SOURCE: Submission.Work.BW.syl_log_facts -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Numeric facts for the Sylvester weights -/

namespace Work.BW

open Finset

noncomputable section

private lemma bwLocal334_syl_two_le' : ∀ n : ℕ, 2 ≤ syl n := by
  intro n
  induction n with
  | zero => show 2 ≤ 2; norm_num
  | succ n ih =>
      show 2 ≤ syl n * (syl n - 1) + 1
      have h1 : 1 ≤ syl n - 1 := by omega
      have h2 : 0 < syl n * (syl n - 1) := Nat.mul_pos (by omega) (by omega)
      omega

private lemma bwLocal334_syl_mono' : Monotone syl := by
  apply monotone_nat_of_le_succ
  intro n
  show syl n ≤ syl n * (syl n - 1) + 1
  have h1 : 1 ≤ syl n - 1 := by have := bwLocal334_syl_two_le' n; omega
  have h2 : syl n * 1 ≤ syl n * (syl n - 1) := Nat.mul_le_mul_left _ h1
  omega

private lemma bwLocal334_syl_four : syl 4 = 1807 := rfl

private lemma bwLocal334_syl_ge_1807 {i : ℕ} (hi : 4 ≤ i) : 1807 ≤ syl i := by
  have h := bwLocal334_syl_mono' hi
  rwa [bwLocal334_syl_four] at h

private lemma bwLocal334_syl_succ_cast (i : ℕ) :
    (syl (i + 1) : ℝ) = (syl i : ℝ) * ((syl i : ℝ) - 1) + 1 := by
  have h1 : 1 ≤ syl i := by have := bwLocal334_syl_two_le' i; omega
  have h : syl (i + 1) = syl i * (syl i - 1) + 1 := rfl
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub h1]
  ring

private lemma bwLocal334_syl_succ_le_sq (i : ℕ) : (syl (i + 1) : ℝ) ≤ (syl i : ℝ) ^ 2 := by
  rw [bwLocal334_syl_succ_cast i]
  have h : (2 : ℝ) ≤ (syl i : ℝ) := by exact_mod_cast bwLocal334_syl_two_le' i
  nlinarith [sq_nonneg ((syl i : ℝ) - 1)]

private lemma bwLocal334_syl_sq_le_succ (i : ℕ) : (syl i : ℝ) ^ 2 ≤ 2 * (syl (i + 1) : ℝ) := by
  rw [bwLocal334_syl_succ_cast i]
  have h : (2 : ℝ) ≤ (syl i : ℝ) := by exact_mod_cast bwLocal334_syl_two_le' i
  nlinarith [sq_nonneg ((syl i : ℝ) - 1)]

private def bwLocal334_aw (i : ℕ) : ℝ := Real.log (syl i) / (syl i : ℝ)

private lemma bwLocal334_aw_nonneg (i : ℕ) : 0 ≤ bwLocal334_aw i := by
  have h1 : (1 : ℝ) ≤ (syl i : ℝ) := by
    have := bwLocal334_syl_two_le' i
    exact_mod_cast (show (1 : ℕ) ≤ syl i by omega)
  rw [bwLocal334_aw]
  exact div_nonneg (Real.log_nonneg h1) (by linarith)

private lemma bwLocal334_aw_succ_le (i : ℕ) : bwLocal334_aw (i + 1) ≤ 4 * bwLocal334_aw i / (syl i : ℝ) := by
  have hpos : (0 : ℝ) < (syl i : ℝ) := by
    have := bwLocal334_syl_two_le' i
    exact_mod_cast (show (0 : ℕ) < syl i by omega)
  have hlog_nonneg : 0 ≤ Real.log (syl i : ℝ) := by
    apply Real.log_nonneg
    have := bwLocal334_syl_two_le' i
    exact_mod_cast (show (1 : ℕ) ≤ syl i by omega)
  have hpos' : (0 : ℝ) < (syl (i + 1) : ℝ) := by
    have := bwLocal334_syl_two_le' (i + 1)
    exact_mod_cast (show (0 : ℕ) < syl (i + 1) by omega)
  have hlog : Real.log (syl (i + 1) : ℝ) ≤ 2 * Real.log (syl i : ℝ) := by
    have h : Real.log (syl (i + 1) : ℝ) ≤ Real.log ((syl i : ℝ) ^ 2) :=
      Real.log_le_log hpos' (bwLocal334_syl_succ_le_sq i)
    rwa [Real.log_pow] at h
  have hnum : 0 ≤ Real.log (syl (i + 1) : ℝ) := by
    apply Real.log_nonneg
    have := bwLocal334_syl_two_le' (i + 1)
    exact_mod_cast (show (1 : ℕ) ≤ syl (i + 1) by omega)
  have hden_pos : 0 < (syl i : ℝ) ^ 2 / 2 := by positivity
  have hden : (syl i : ℝ) ^ 2 / 2 ≤ (syl (i + 1) : ℝ) := by linarith [bwLocal334_syl_sq_le_succ i]
  calc bwLocal334_aw (i + 1) = Real.log (syl (i + 1) : ℝ) / (syl (i + 1) : ℝ) := rfl
    _ ≤ (2 * Real.log (syl i : ℝ)) / ((syl i : ℝ) ^ 2 / 2) :=
        div_le_div₀ (by linarith) hlog hden_pos hden
    _ = 4 * bwLocal334_aw i / (syl i : ℝ) := by
        rw [bwLocal334_aw]
        field_simp
        ring

private lemma bwLocal334_aw_succ_le_half {i : ℕ} (hi : 4 ≤ i) : bwLocal334_aw (i + 1) ≤ (1 / 2) * bwLocal334_aw i := by
  have h := bwLocal334_aw_succ_le i
  have h1807 : (1807 : ℝ) ≤ (syl i : ℝ) := by
    have := bwLocal334_syl_ge_1807 hi
    exact_mod_cast this
  have haw : 0 ≤ bwLocal334_aw i := bwLocal334_aw_nonneg i
  have hstep : 4 * bwLocal334_aw i / (syl i : ℝ) ≤ (4 / 1807) * bwLocal334_aw i := by
    have h1 : 4 * bwLocal334_aw i / (syl i : ℝ) ≤ 4 * bwLocal334_aw i / 1807 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h1807
    have h2 : 4 * bwLocal334_aw i / (1807 : ℝ) = (4 / 1807) * bwLocal334_aw i := by ring
    linarith [h1, h2]
  have h3 : (4 / 1807 : ℝ) * bwLocal334_aw i ≤ (1 / 2) * bwLocal334_aw i := by nlinarith
  linarith [h, hstep, h3]

private lemma bwLocal334_log7_le : Real.log 7 ≤ (73 / 26 : ℝ) * Real.log 2 := by
  have h : (7 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 73 := by norm_num
  have hlog : (26 : ℝ) * Real.log 7 ≤ (73 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (7 : ℝ) ^ 26) h
    rwa [Real.log_pow, Real.log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 26)]
  linarith

private lemma bwLocal334_log43_le : Real.log 43 ≤ (38 / 7 : ℝ) * Real.log 2 := by
  have h : (43 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 38 := by norm_num
  have hlog : (7 : ℝ) * Real.log 43 ≤ (38 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (43 : ℝ) ^ 7) h
    rwa [Real.log_pow, Real.log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
  linarith

private lemma bwLocal334_log1807_le : Real.log 1807 ≤ (65 / 6 : ℝ) * Real.log 2 := by
  have h : (1807 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 65 := by norm_num
  have hlog : (6 : ℝ) * Real.log 1807 ≤ (65 : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (1807 : ℝ) ^ 6) h
    rwa [Real.log_pow, Real.log_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
  linarith

private def bwLocal334_C0 : ℝ := 0.6931471808 / 2
private def bwLocal334_C1 : ℝ := 1.0986122888 / 3
private def bwLocal334_C2 : ℝ := (73 / 26) * 0.6931471808 / 7
private def bwLocal334_C3 : ℝ := (38 / 7) * 0.6931471808 / 43
private def bwLocal334_C4 : ℝ := (65 / 6) * 0.6931471808 / 1807
private def bwLocal334_B5 : ℝ := (65 / 3) * 0.6931471808 / 3263443

private lemma bwLocal334_B5_nonneg : 0 ≤ bwLocal334_B5 := by unfold bwLocal334_B5; norm_num

private lemma bwLocal334_aw0_le : bwLocal334_aw 0 ≤ bwLocal334_C0 := by
  have h : syl 0 = 2 := rfl
  have haw : bwLocal334_aw 0 = Real.log 2 / 2 := by simp only [bwLocal334_aw, h]; norm_num
  rw [haw, bwLocal334_C0]
  linarith [Real.log_two_lt_d9]

private lemma bwLocal334_aw1_le : bwLocal334_aw 1 ≤ bwLocal334_C1 := by
  have h : syl 1 = 3 := rfl
  have haw : bwLocal334_aw 1 = Real.log 3 / 3 := by simp only [bwLocal334_aw, h]; norm_num
  rw [haw, bwLocal334_C1]
  linarith [Real.log_three_lt_d9]

private lemma bwLocal334_aw2_le : bwLocal334_aw 2 ≤ bwLocal334_C2 := by
  have h : syl 2 = 7 := rfl
  have haw : bwLocal334_aw 2 = Real.log 7 / 7 := by simp only [bwLocal334_aw, h]; norm_num
  have h1 : (73 / 26 : ℝ) * Real.log 2 ≤ (73 / 26 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  rw [haw, bwLocal334_C2]
  linarith [bwLocal334_log7_le, h1]

private lemma bwLocal334_aw3_le : bwLocal334_aw 3 ≤ bwLocal334_C3 := by
  have h : syl 3 = 43 := rfl
  have haw : bwLocal334_aw 3 = Real.log 43 / 43 := by simp only [bwLocal334_aw, h]; norm_num
  have h1 : (38 / 7 : ℝ) * Real.log 2 ≤ (38 / 7 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  rw [haw, bwLocal334_C3]
  linarith [bwLocal334_log43_le, h1]

private lemma bwLocal334_aw4_le : bwLocal334_aw 4 ≤ bwLocal334_C4 := by
  have h : syl 4 = 1807 := rfl
  have haw : bwLocal334_aw 4 = Real.log 1807 / 1807 := by simp only [bwLocal334_aw, h]; norm_num
  have h1 : (65 / 6 : ℝ) * Real.log 2 ≤ (65 / 6 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  rw [haw, bwLocal334_C4]
  linarith [bwLocal334_log1807_le, h1]

private lemma bwLocal334_aw5_le : bwLocal334_aw 5 ≤ bwLocal334_B5 := by
  have h : syl 5 = 3263443 := rfl
  have haw : bwLocal334_aw 5 = Real.log 3263443 / 3263443 := by simp only [bwLocal334_aw, h]; norm_num
  have hle : (3263443 : ℝ) ≤ (1807 : ℝ) ^ 2 := by norm_num
  have hlog : Real.log (3263443 : ℝ) ≤ 2 * Real.log 1807 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3263443) hle
    rwa [Real.log_pow] at hh
  have h1 : (65 / 6 : ℝ) * Real.log 2 ≤ (65 / 6 : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (by norm_num)
  have h2 : (2 : ℝ) * Real.log 1807 ≤ (2 : ℝ) * ((65 / 6) * 0.6931471808) :=
    mul_le_mul_of_nonneg_left (by linarith [bwLocal334_log1807_le, h1]) (by norm_num)
  have h3 : Real.log (3263443 : ℝ) ≤ (65 / 3) * 0.6931471808 := by linarith
  rw [haw, bwLocal334_B5]
  linarith

private lemma bwLocal334_aw_geo (j : ℕ) : bwLocal334_aw (5 + j) ≤ bwLocal334_B5 * (1 / 2) ^ j := by
  induction j with
  | zero => simpa using bwLocal334_aw5_le
  | succ j ih =>
      have hstep : 5 + (j + 1) = (5 + j) + 1 := by omega
      rw [hstep]
      have h1 : bwLocal334_aw ((5 + j) + 1) ≤ (1 / 2) * bwLocal334_aw (5 + j) := bwLocal334_aw_succ_le_half (by omega)
      have h2 : (1 / 2) * bwLocal334_aw (5 + j) ≤ (1 / 2) * (bwLocal334_B5 * (1 / 2) ^ j) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc bwLocal334_aw ((5 + j) + 1) ≤ (1 / 2) * bwLocal334_aw (5 + j) := h1
        _ ≤ (1 / 2) * (bwLocal334_B5 * (1 / 2) ^ j) := h2
        _ = bwLocal334_B5 * (1 / 2) ^ (j + 1) := by rw [pow_succ]; ring

private lemma bwLocal334_tail_le (m : ℕ) : (∑ j ∈ Finset.range m, bwLocal334_aw (5 + j)) ≤ 2 * bwLocal334_B5 := by
  have h1 : (∑ j ∈ Finset.range m, bwLocal334_aw (5 + j)) ≤ ∑ j ∈ Finset.range m, bwLocal334_B5 * (1 / 2) ^ j :=
    Finset.sum_le_sum (fun j _ => bwLocal334_aw_geo j)
  have h2 : (∑ j ∈ Finset.range m, bwLocal334_B5 * (1 / 2) ^ j) = bwLocal334_B5 * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
  have h3 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) ≤ 2 - 2 * (1 / 2) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hpow : (0 : ℝ) < (1 / 2) ^ k := by positivity
          linarith
    have hp : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
    linarith [hgeom m]
  have h5 : bwLocal334_B5 * (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ bwLocal334_B5 * 2 :=
    mul_le_mul_of_nonneg_left h3 bwLocal334_B5_nonneg
  linarith [h1, h2, h5]

private lemma bwLocal334_prefix_le : (∑ i ∈ Finset.range 5, bwLocal334_aw i) ≤ bwLocal334_C0 + bwLocal334_C1 + bwLocal334_C2 + bwLocal334_C3 + bwLocal334_C4 := by
  have h0 := bwLocal334_aw0_le
  have h1 := bwLocal334_aw1_le
  have h2 := bwLocal334_aw2_le
  have h3 := bwLocal334_aw3_le
  have h4 := bwLocal334_aw4_le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

private def bwLocal334_K : ℝ := bwLocal334_C0 + bwLocal334_C1 + bwLocal334_C2 + bwLocal334_C3 + bwLocal334_C4 + 2 * bwLocal334_B5

private lemma bwLocal334_K_le : bwLocal334_K ≤ 1.0826 := by
  unfold bwLocal334_K bwLocal334_C0 bwLocal334_C1 bwLocal334_C2 bwLocal334_C3 bwLocal334_C4 bwLocal334_B5
  norm_num

private lemma bwLocal334_sum_le (N : ℕ) : (∑ i ∈ Finset.range N, bwLocal334_aw i) ≤ bwLocal334_K := by
  rcases le_or_gt N 5 with hN | hN
  · have hsub : Finset.range N ⊆ Finset.range 5 := Finset.range_subset_range.mpr hN
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => bwLocal334_aw_nonneg i)
    have hpre := bwLocal334_prefix_le
    have hB5 := bwLocal334_B5_nonneg
    unfold bwLocal334_K
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, N = 5 + m := ⟨N - 5, by omega⟩
    rw [Finset.sum_range_add]
    have h1 := bwLocal334_prefix_le
    have h2 := bwLocal334_tail_le m
    unfold bwLocal334_K
    linarith

/-- Numeric facts for the Sylvester weights (`Lw n = ∑_{syl i ≤ n} log (syl i)/syl i`, with `syl`
Sylvester's sequence from `Submission/Work/BW/ulcm_le_three_pow.lean`):
`1.0986 ≤ log 3 ≤ 1.0987`, `log 2 ≤ 0.6932`, and `Lw n ≤ 1.0826` for every `n`
(the first four terms give `1.07824`, then `log 1807/1807 < 0.00416`, `log 3263443/3263443 < 5·10⁻⁶`
and the tail decays doubly exponentially since `syl (i+1) ≥ syl i ^ 2 / 2`). -/
theorem syl_log_facts :
    (1.0986 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.0987 ∧ Real.log 2 ≤ 0.6932 ∧
      (∀ n : ℕ, Lw n ≤ 1.0826) := by
  refine ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9],
    by linarith [Real.log_two_lt_d9], ?_⟩
  intro n
  have hle : Lw n ≤ ∑ i ∈ Finset.range (n + 1), bwLocal334_aw i := by
    unfold Lw
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => ?_)
    exact bwLocal334_aw_nonneg i
  exact le_trans hle (le_trans (bwLocal334_sum_le (n + 1)) bwLocal334_K_le)

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.syl_floor_sum_lb -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

private lemma bwLocal335_syl_pos' (i : ℕ) : 0 < syl i := by
  have := syl_two_le i; omega

/-- The Egyptian-fraction identity for the Sylvester sequence, over `ℝ`. -/
private lemma bwLocal335_syl_sum_inv_real' (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 : ℝ) / (syl i : ℝ)) = 1 - 1 / ((syl m : ℝ) - 1) := by
  induction m with
  | zero => norm_num [syl_zero]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 ≤ syl m := syl_two_le m
      have hcast : ((syl (m + 1) : ℕ) : ℝ) - 1 = (syl m : ℝ) * ((syl m : ℝ) - 1) := by
        rw [syl_succ]
        push_cast [Nat.cast_sub (show 1 ≤ syl m by omega)]
        ring
      have hne : (syl m : ℝ) - 1 ≠ 0 := by
        have h3 : (2 : ℝ) ≤ (syl m : ℝ) := by exact_mod_cast h2
        intro h; linarith
      rw [hcast]
      field_simp
      ring

/-- **Floor-sum lower bound (Hanson's key floor estimate).**  For `n ≥ 1`, with `syl` Sylvester's
sequence (`syl 0 = 2`, `syl (i+1) = syl i * (syl i - 1) + 1`, defined in
`Submission/Work/BW/ulcm_le_three_pow.lean`),
`n ≤ ∑_{i ≤ n} ⌊n / syl i⌋ + K + 1`, where `K = #{i ≤ n : syl i ≤ n}` counts the Sylvester numbers
at most `n`.  (Equivalently `(n:ℝ) - 1 - K ≤ ∑_{i ≤ n} ((n / syl i : ℕ) : ℝ)`; this is the `r ≤ K + 1`
input of the entropy bound for `n!/sylBlocks n`, where `r = n - ∑_{i≤n} ⌊n/syl i⌋`.)

Route.  `S = {i ≤ n : syl i ≤ n}` is downward closed (`syl` strictly increasing:
`Work.BW.syl_lt_of_lt`, `Work.BW.syl_mono`; `Work.BW.Kset_downclosed` answers this directly) and
`S ⊆ range (n+1)`, so `S = range K` (each `i ∈ S` has `{0,…,i} ⊆ S`, so `i < K`; conversely any
`i < K` must lie in `S` since otherwise `S ⊆ range i` gives `K ≤ i`; cf. `Work.BW.Kset_eq_range_aux`).
Hence `∑_{i∈S} 1/syl i = ∑_{i<K} 1/syl i = 1 - 1/(syl K - 1)` (`Work.BW.syl_sum_inv`, stated over
`ℚ`; cast it to `ℝ` or redo the same induction in `ℝ`, cf. `Work.BW.syl_sum_inv_real_aux`), and
`syl K > n` (if `K ≤ n` then `K ∈ range (n+1)` and `K ∉ S`, so `syl K > n`; if `K > n` then
`Work.BW.syl_ge` gives `syl K ≥ K + 2 > n`).  So `syl K - 1 ≥ n` and
`∑_{i∈S} n/(syl i) = n·(1 - 1/(syl K - 1)) ≥ n - 1`.  Finally for `i ∈ S` one has
`⌊n/syl i⌋ ≥ n/syl i - 1` in `ℝ` (from `n = syl i * (n / syl i) + n % syl i`, `Nat.div_add_mod`,
`Nat.mod_lt` and `syl i > 0`), hence
`∑_{i≤n} ⌊n/syl i⌋ ≥ ∑_{i∈S} ⌊n/syl i⌋ ≥ ∑_{i∈S} n/syl i - K ≥ n - 1 - K`.

Use only sorry-free helpers (`syl_sum_inv`, `syl_prod`, `syl_mono`, `syl_lt_of_lt`, `syl_ge`,
`syl_two_le`); do NOT use anything whose proof contains `sorry`. -/
theorem syl_floor_sum_lb (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ (∑ i ∈ Finset.range (n + 1), ((n / syl i : ℕ) : ℝ))
      + (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) + 1 := by
  classical
  set B : Finset ℕ := (Finset.range (n + 1)).filter (fun i => syl i ≤ n) with hB
  set k : ℕ := B.card with hk
  have hmem : ∀ i, i ∈ B ↔ i ≤ n ∧ syl i ≤ n := by
    intro i
    rw [hB]
    simp [Nat.lt_succ_iff]
  -- `B` is an initial segment of `ℕ`.
  have hBrange : B = Finset.range k := by
    have hsub : B ⊆ Finset.range k := by
      intro i hi
      have hi' : i ≤ n ∧ syl i ≤ n := (hmem i).mp hi
      rw [Finset.mem_range]
      by_contra hcon
      push_neg at hcon
      have h1 : Finset.range (i + 1) ⊆ B := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [hmem]
        exact ⟨by omega, le_trans (syl_mono (by omega)) hi'.2⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_range] at h2
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])
  -- The full sum over `range (n+1)` collapses onto `B`.
  have hsum_swap : (∑ i ∈ Finset.range (n + 1), ((n / syl i : ℕ) : ℝ))
      = ∑ i ∈ B, ((n / syl i : ℕ) : ℝ) := by
    refine (Finset.sum_subset (s₁ := B) (s₂ := Finset.range (n + 1)) ?_ ?_).symm
    · intro x hx
      rw [hB] at hx
      exact (Finset.mem_filter.mp hx).1
    · intro x hx hxnB
      have hsyl : n < syl x := by
        by_contra hcon
        push_neg at hcon
        exact hxnB (by rw [hB]; exact Finset.mem_filter.mpr ⟨hx, hcon⟩)
      rw [Nat.div_eq_of_lt hsyl]
      norm_num
  -- `k = (Kset n).card` does not exceed `n`.
  have hk_le_n : k ≤ n := by
    have h1 : k ≤ n + 1 := by
      rw [hk]
      calc B.card = ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card := by rw [hB]
        _ ≤ (Finset.range (n + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n + 1 := Finset.card_range _
    rcases lt_or_ge k (n + 1) with h | h
    · omega
    · have hk' : k = n + 1 := le_antisymm h1 h
      have hmem_n : n ∈ B := by
        rw [hBrange, hk']
        exact Finset.mem_range.mpr (Nat.lt_succ_self n)
      have h1' := (hmem n).mp hmem_n
      have h2' := syl_ge n
      omega
  -- `syl k > n`.
  have hnsyl : n + 1 ≤ syl k := by
    have hk_notin : k ∉ B := by
      rw [hBrange]
      exact Finset.notMem_range_self
    have hnot : ¬ (syl k ≤ n) := fun h => hk_notin ((hmem k).mpr ⟨hk_le_n, h⟩)
    omega
  -- Termwise floor bound.
  have hfloor : ∀ i ∈ B, (n : ℝ) / (syl i : ℝ) - 1 ≤ ((n / syl i : ℕ) : ℝ) := by
    intro i _
    have hs : 0 < syl i := bwLocal335_syl_pos' i
    have hsi : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast hs
    have hmod : n % syl i < syl i := Nat.mod_lt n hs
    have hdecomp : (n : ℝ) = (syl i : ℝ) * ((n / syl i : ℕ) : ℝ) + ((n % syl i : ℕ) : ℝ) := by
      have h := Nat.div_add_mod n (syl i)
      have h' : (n : ℝ) = ((syl i * (n / syl i) + n % syl i : ℕ) : ℝ) := by rw [h]
      push_cast at h'
      exact h'
    have hlt : ((n % syl i : ℕ) : ℝ) < (syl i : ℝ) := by exact_mod_cast hmod
    have hle : (n : ℝ) / (syl i : ℝ) ≤ ((n / syl i : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hsi]
      nlinarith [hdecomp, hlt]
    linarith
  have hstep1 : ∑ i ∈ B, ((n : ℝ) / (syl i : ℝ) - 1)
      ≤ ∑ i ∈ B, ((n / syl i : ℕ) : ℝ) := Finset.sum_le_sum hfloor
  -- Evaluate the reciprocal sum.
  have hsum_inv : (∑ i ∈ B, (1 : ℝ) / (syl i : ℝ)) = 1 - 1 / ((syl k : ℝ) - 1) := by
    rw [hBrange]
    exact bwLocal335_syl_sum_inv_real' k
  have hconst : (∑ _i ∈ B, (1 : ℝ)) = (k : ℝ) := by
    rw [Finset.sum_const, ← hk]
    simp
  have hsplit : (∑ i ∈ B, ((n : ℝ) / (syl i : ℝ) - 1))
      = (n : ℝ) * (1 - 1 / ((syl k : ℝ) - 1)) - (k : ℝ) := by
    rw [Finset.sum_sub_distrib, ← hsum_inv, ← hconst, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_one_div]
  have hdenpos : (0 : ℝ) < (syl k : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (syl k : ℝ) := by exact_mod_cast syl_two_le k
    linarith
  have hdiv1 : (n : ℝ) / ((syl k : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hdenpos]
    have h3 : (n : ℝ) + 1 ≤ (syl k : ℝ) := by exact_mod_cast hnsyl
    linarith
  have hmain : (n : ℝ) - (1 + (k : ℝ)) ≤ ∑ i ∈ B, ((n / syl i : ℕ) : ℝ) := by
    have h1 := hstep1
    rw [hsplit] at h1
    have heq : (n : ℝ) * (1 - 1 / ((syl k : ℝ) - 1)) - (k : ℝ)
        = (n : ℝ) - (n : ℝ) / ((syl k : ℝ) - 1) - (k : ℝ) := by
      field_simp
    linarith [h1, hdiv1]
  rw [hsum_swap]
  linarith [hmain]

end Work.BW

end

/- SOURCE: Submission.Work.BW.syl_div_sum_lt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The Egyptian-fraction identity for the Sylvester sequence, over `ℝ`:
`∑_{i<k} 1/syl i = 1 - 1/(syl k - 1)`.  (Local copy, to keep this file's imports light.) -/
private lemma bwLocal336_syl_sum_inv_real_aux' (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 : ℝ) / (syl i : ℝ)) = 1 - 1 / ((syl m : ℝ) - 1) := by
  induction m with
  | zero => norm_num [syl_zero]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 ≤ syl m := syl_two_le m
      have hcast : ((syl (m + 1) : ℕ) : ℝ) - 1 = (syl m : ℝ) * ((syl m : ℝ) - 1) := by
        rw [syl_succ]
        push_cast [Nat.cast_sub (show 1 ≤ syl m by omega)]
        ring
      have hsm : (syl m : ℝ) ≠ 0 := by
        have h : (0 : ℝ) < (syl m : ℝ) := by exact_mod_cast (by omega : 0 < syl m)
        linarith
      have hne : (syl m : ℝ) - 1 ≠ 0 := by
        have h3 : (2 : ℝ) ≤ (syl m : ℝ) := by exact_mod_cast h2
        intro h; linarith
      rw [hcast]
      field_simp
      ring

/-- **Reciprocal Sylvester sum, real-division form.**  For `n ≥ 1`,
`∑_{i ≤ n} n / syl i < n` (real division), with `syl` Sylvester's sequence from
`Submission/Work/BW/ulcm_le_three_pow.lean`.  This is the `∑_i n/syl i - n < 0` input of the
entropy bound for `n!/sylBlocks n`.

Route.  `∑_{i≤n} n/syl i = n * ∑_{i≤n} 1/syl i` (`Finset.mul_sum`), and the Egyptian-fraction
identity `∑_{i<k} 1/syl i = 1 - 1/(syl k - 1)` (`Work.BW.syl_sum_inv`, over `ℚ`; cast it to `ℝ` or
redo the induction in `ℝ`, cf. `Work.BW.syl_sum_inv_real_aux`) at `k = n+1` gives
`∑_{i≤n} 1/syl i = 1 - 1/(syl (n+1) - 1) < 1` since `syl (n+1) - 1 > 0` (`syl_two_le`).  Multiply
by `n > 0`. -/
theorem syl_div_sum_lt (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (n + 1), (n : ℝ) / (syl i : ℝ)) < (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsplit : (∑ i ∈ Finset.range (n + 1), (n : ℝ) / (syl i : ℝ))
      = (n : ℝ) * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (syl i : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_one_div]
  rw [hsplit, bwLocal336_syl_sum_inv_real_aux' (n + 1)]
  have hpos : (0 : ℝ) < (syl (n + 1) : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ (syl (n + 1) : ℝ) := by exact_mod_cast syl_two_le (n + 1)
    linarith
  have hinv : (0 : ℝ) < 1 / ((syl (n + 1) : ℝ) - 1) := one_div_pos.mpr hpos
  nlinarith [mul_pos hnR hinv]

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_concavity_floor -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `t ↦ log t` lies below its tangent: for `0 < u ≤ v`,
`u * log v - (v - u) ≤ u * log u`, i.e. `u * log (v/u) ≤ v - u`. -/
lemma log_concavity_floor (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
    u * Real.log v - (v - u) ≤ u * Real.log u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hx : 0 < v / u := div_pos hv hu
  have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : u * Real.log (v / u) ≤ u * (v / u - 1) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hu)
  rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu)] at h2
  have h3 : u * (v / u - 1) = v - u := by
    field_simp
  linarith [h2, h3]

end Work.BW

end

/- SOURCE: Submission.Work.BW.floor_div_log_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Concavity bound for one Sylvester block.**  For `n ≥ 1` and any `i`, writing
`m = ⌊n / syl i⌋` (`syl` Sylvester's sequence from `Submission/Work/BW/ulcm_le_three_pow.lean`),
`m log n - m log (syl i) - n/syl i ≤ m log m - m` (all divisions of `ℝ`'s).

Route.  If `m = 0` both sides reduce: the left side is `-n/syl i ≤ 0` and `0 * Real.log 0 = 0`
(`Real.log_zero`) so the right side is `0`.  If `m ≥ 1`: `m ≤ n/syl i` (`Nat.cast_div_le`) and
`0 < n/syl i` (`n ≥ 1`, `syl i ≥ 2`), so with `x = (n/syl i)/m > 0` concavity
`Real.log_le_sub_one_of_pos` gives `log x ≤ x - 1`, i.e. `log (n/syl i) - log m ≤ (n/syl i)/m - 1`
(`Real.log_div`); multiplying by `m > 0` gives `m log(n/syl i) - m log m ≤ n/syl i - m`, and
`log (n/syl i) = log n - log (syl i)` (`Real.log_div`, `n ≠ 0`, `syl i ≠ 0`) finishes. -/
theorem floor_div_log_bound (n i : ℕ) (hn : 1 ≤ n) :
    ((n / syl i : ℕ) : ℝ) * Real.log (n : ℝ)
        - ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ) - (n : ℝ) / (syl i : ℝ)
      ≤ ((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ) - ((n / syl i : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hiR : (0 : ℝ) < (syl i : ℝ) := by
    have h := syl_two_le i
    exact_mod_cast (show 0 < syl i by omega)
  rcases Nat.eq_zero_or_pos (n / syl i) with h0 | hpos
  · -- `m = 0`: the left side is `-n/syl i ≤ 0` and the right side is `0`.
    rw [h0]
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_mul, sub_zero, zero_sub]
    exact neg_nonpos.mpr (div_nonneg (le_of_lt hnR) (le_of_lt hiR))
  · -- `m ≥ 1`: concavity of `log` at `m ≤ n/syl i`.
    have hmpos : (0 : ℝ) < ((n / syl i : ℕ) : ℝ) := by exact_mod_cast hpos
    have hcast : ((n / syl i : ℕ) : ℝ) ≤ (n : ℝ) / (syl i : ℝ) := Nat.cast_div_le
    have h := log_concavity_floor ((n / syl i : ℕ) : ℝ) ((n : ℝ) / (syl i : ℝ)) hmpos hcast
    have hlog : Real.log ((n : ℝ) / (syl i : ℝ))
        = Real.log (n : ℝ) - Real.log (syl i : ℝ) :=
      Real.log_div (ne_of_gt hnR) (ne_of_gt hiR)
    rw [hlog, mul_sub] at h
    linarith [h]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_hanson_entropy -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

lemma log_factorial_ge' (m : ℕ) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (m.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.log_zero]
  · have h := log_factorial_ge m hm
    linarith

lemma log_factorial_div_sylBlocks (n : ℕ) :
    Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ))
      = Real.log (Nat.factorial n : ℝ)
        - ∑ i ∈ Finset.range (n + 1), Real.log ((n / syl i).factorial : ℝ) := by
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hbl : (sylBlocks n : ℝ) ≠ 0 := by exact_mod_cast sylBlocks_ne_zero n
  have hcast : (sylBlocks n : ℝ)
      = ∏ i ∈ Finset.range (n + 1), (((n / syl i).factorial : ℕ) : ℝ) := by
    rw [sylBlocks, Nat.cast_prod]
  rw [Real.log_div hfac hbl, hcast,
    Real.log_prod (fun i _ => by exact_mod_cast Nat.factorial_ne_zero (n / syl i))]

lemma range_div_mul_log_le (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ))
      ≤ (n : ℝ) * Lw n := by
  rw [Lw]
  have hsub : (Finset.range (n + 1)).filter (fun i => syl i ≤ n) ⊆ Finset.range (n + 1) :=
    Finset.filter_subset _ _
  have hzero : ∀ x ∈ Finset.range (n + 1),
      x ∉ (Finset.range (n + 1)).filter (fun i => syl i ≤ n) →
      ((n / syl x : ℕ) : ℝ) * Real.log (syl x : ℝ) = 0 := by
    intro x hx hxn
    have hlt : n < syl x := by
      by_contra hcon
      exact hxn (Finset.mem_filter.mpr ⟨hx, not_lt.mp hcon⟩)
    rw [Nat.div_eq_of_lt hlt]
    norm_num
  rw [← Finset.sum_subset hsub hzero]
  calc ∑ i ∈ (Finset.range (n + 1)).filter (fun i => syl i ≤ n),
          ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ)
      ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i => syl i ≤ n),
          (n : ℝ) * (Real.log (syl i : ℝ) / (syl i : ℝ)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hlog : 0 ≤ Real.log (syl i : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by have := syl_two_le i; omega : 1 ≤ syl i))
        calc ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ)
            ≤ ((n : ℝ) / (syl i : ℝ)) * Real.log (syl i : ℝ) :=
              mul_le_mul_of_nonneg_right Nat.cast_div_le hlog
          _ = (n : ℝ) * (Real.log (syl i : ℝ) / (syl i : ℝ)) := by ring
    _ = (n : ℝ) * ∑ i ∈ (Finset.range (n + 1)).filter (fun i => syl i ≤ n),
          Real.log (syl i : ℝ) / (syl i : ℝ) := by rw [Finset.mul_sum]

/-! ### the theorem -/

/-- **Hanson's entropy bound** for the multinomial-type integer of Hanson (1972).

With `syl` Sylvester's sequence (`syl 0 = 2`, `syl (i+1) = syl i * (syl i - 1) + 1`),
`sylBlocks n = ∏_{i ≤ n} (n / syl i)!` and `Lw n = ∑_{syl i ≤ n} log (syl i) / syl i`
(all three defined in `Submission.Work.BW.ulcm_le_three_pow`), for `n ≥ 1`:
`log (n ! / sylBlocks n) ≤ log n + log (n+1) + 1 + n * Lw n + K * log n`,
where `K = #{i ≤ n : syl i ≤ n}` is the number of Sylvester terms not exceeding `n`.

Numerically verified (`math.lgamma`) with large slack for `n ≤ 10^7` and at the regime switches;
the statement is a standard Hanson estimate and is true.

Route. Write `m_i = n / syl i` (so `m_i = 0` for `syl i > n`) and `r = n - ∑_i m_i`.
Use the sorry-free helpers in `Submission.Work.BW.ulcm_le_three_pow`:
`log_factorial_le'` (`log n! ≤ n log n - n + log (n+1) + 1` for `n ≥ 1`),
`log_factorial_ge` (`m log m - m + 1 ≤ log m!` for `m ≥ 1`),
`Real.log_le_sub_one_of_pos` (concavity `log u - log v ≤ (u-v)/v` for `0 < v ≤ u`, applied to
`u = (n:ℝ)/syl i ≥ v = m_i`: `m_i log m_i ≥ m_i (log n - log (syl i)) - (n/syl i - m_i)`; for
`m_i = 0` this holds trivially since `m_i log m_i = 0 ≥ -(n/syl i)`),
`syl_sum_inv`, `syl_prod`, `syl_mono`, `syl_lt_of_lt`, `syl_ge` for `r ≤ K + 1`:
`{i : syl i ≤ n} = {0,…,K-1}` is an initial segment, `∑_{i<K} 1/syl i = 1 - 1/(syl K - 1)` and
`syl K - 1 ≥ n` (as `syl K > n`), so `∑_{syl i ≤ n} n/syl i ≥ n - 1`, and each floor loses `< 1`,
hence `r ≤ K + 1`.  Also `∑_{i ∈ range (n+1)} (n:ℝ)/syl i < n` because the partial reciprocal sum
`∑_{i ≤ n} 1/syl i = 1 - 1/(syl (n+1) - 1) < 1`.
Chain: `log (n!/sylBlocks n) = log n! - ∑_{i ≤ n} log m_i!` (log of a `Finset.prod` of positive
naturals) `≤ (n log n - n) + log (n+1) + 1 - ∑ (m_i log m_i - m_i) - K + K`
`≤ r log n + ∑ m_i log (syl i) + (∑_i n/syl i - n) - K + log (n+1) + 1`
`≤ (K+1) log n + n * Lw n + log (n+1) + 1` (`∑_i n/syl i - n < 0`, `-K ≤ 0`, and
`∑ m_i log (syl i) ≤ ∑_{syl i ≤ n} (n/syl i) log (syl i) = n * Lw n`).
NOTE: do not use the theorem `Work.BW.ulcm_le_three_pow` itself or `Work.BW.log_ulcm_le` /
`Work.BW.syl_entropy_bound` (proofs still contain `sorry`, so using them would taint the result
with `sorryAx`); every helper listed above is verified sorry-free. -/
theorem est14_hanson_entropy (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ)) ≤
      Real.log n + Real.log (n + 1) + 1 + n * Lw n
        + (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) * Real.log n := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set A1 : ℝ := ∑ i ∈ Finset.range (n + 1), ((n / syl i : ℕ) : ℝ) with hA1
  set A2 : ℝ := ∑ i ∈ Finset.range (n + 1), ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ) with hA2
  set A3 : ℝ := ∑ i ∈ Finset.range (n + 1), (n : ℝ) / (syl i : ℝ) with hA3
  set K : ℕ := ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card with hK
  have hL := log_factorial_div_sylBlocks n
  have hfac : Real.log (Nat.factorial n : ℝ)
      ≤ (n : ℝ) * Real.log n - n + Real.log (n + 1) + 1 := log_factorial_le' n hn
  have hblk : (∑ i ∈ Finset.range (n + 1),
        (((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ) - ((n / syl i : ℕ) : ℝ)))
      ≤ ∑ i ∈ Finset.range (n + 1), Real.log ((n / syl i).factorial : ℝ) :=
    Finset.sum_le_sum (fun i _ => log_factorial_ge' (n / syl i))
  have hcon : (∑ i ∈ Finset.range (n + 1),
        (((n / syl i : ℕ) : ℝ) * Real.log n - ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ)
          - (n : ℝ) / (syl i : ℝ)))
      ≤ ∑ i ∈ Finset.range (n + 1),
        (((n / syl i : ℕ) : ℝ) * Real.log ((n / syl i : ℕ) : ℝ) - ((n / syl i : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun i _ => floor_div_log_bound n i hn)
  have hsplit : (∑ i ∈ Finset.range (n + 1),
        (((n / syl i : ℕ) : ℝ) * Real.log n - ((n / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ)
          - (n : ℝ) / (syl i : ℝ)))
      = A1 * Real.log n - A2 - A3 := by
    rw [hA1, hA2, hA3, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  have hmain : Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ))
      ≤ (n : ℝ) * Real.log n - n + Real.log (n + 1) + 1 - (A1 * Real.log n - A2 - A3) := by
    rw [hL]
    linarith [hfac, le_trans hcon hblk, hsplit]
  have hR : (n : ℝ) - A1 ≤ (K : ℝ) + 1 := by
    have h := syl_floor_sum_lb n hn
    have h' : (n : ℝ) ≤ A1 + (K : ℝ) + 1 := by
      rw [hA1, hK]
      exact h
    linarith
  have hprod : (n : ℝ) * Real.log n - A1 * Real.log n ≤ ((K : ℝ) + 1) * Real.log n := by
    have h1 : ((n : ℝ) - A1) * Real.log n ≤ ((K : ℝ) + 1) * Real.log n :=
      mul_le_mul_of_nonneg_right hR hlogn
    have h2 : ((n : ℝ) - A1) * Real.log n = (n : ℝ) * Real.log n - A1 * Real.log n := by ring
    rwa [h2] at h1
  have hA2le : A2 ≤ (n : ℝ) * Lw n := by
    rw [hA2]; exact range_div_mul_log_le n
  have hA3lt : A3 < (n : ℝ) := by
    rw [hA3]; exact syl_div_sum_lt n hn
  have hgoal : Real.log ((Nat.factorial n : ℝ) / (sylBlocks n : ℝ))
      ≤ Real.log n + Real.log (n + 1) + 1 + n * Lw n + (K : ℝ) * Real.log n := by
    linarith [hmain, hprod, hA2le, hA3lt]
  exact hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_div_le_two_div_sqrt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `log x ≤ 2 * √x` for `x ≥ 1`, from `log (√x) ≤ √x` and `log x = 2 * log (√x)`. -/
lemma log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (le_of_lt hxpos)]
    ring
  have hself : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    Real.log_le_self (le_of_lt hspos)
  linarith

/-- `log x / x ≤ 2/√x` for `x ≥ 1`, immediate from `log x ≤ 2√x`. -/
theorem log_div_le_two_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  rw [div_le_div_iff₀ hxpos hspos]
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (le_of_lt hxpos)]
    ring
  have hself : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    Real.log_le_self (le_of_lt hspos)
  have hsq : Real.sqrt x * Real.sqrt x = x := by
    rw [← sq]; exact Real.sq_sqrt (le_of_lt hxpos)
  have h1 : 2 * Real.log (Real.sqrt x) ≤ 2 * Real.sqrt x := by linarith
  have h2 : (2 * Real.log (Real.sqrt x)) * Real.sqrt x ≤ (2 * Real.sqrt x) * Real.sqrt x :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt hspos)
  rw [hlog]
  calc (2 * Real.log (Real.sqrt x)) * Real.sqrt x ≤ (2 * Real.sqrt x) * Real.sqrt x := h2
    _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
    _ = 2 * x := by rw [hsq]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_regime2_step -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem est14_regime2_step (n : ℕ) (hn : 3263443 ≤ n) :
    ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2) / Real.log 2
      + 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
      + (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) ≤ 0.016 := by
  have hnR : (3263443 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  have hL0nn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  -- Difference bounds.
  have hd1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hx : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) + 1)) (ne_of_gt hnpos)] at h
    have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      field_simp
      ring
    linarith [h, heq]
  have hd2 : Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := by
    have hx : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
    have h := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) + 2))
      (ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) + 1))] at h
    have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hnpos (by linarith)
    linarith [h, heq, hle]
  -- Bound on the first term.
  have hterm1 : ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2) / Real.log 2
      ≤ 8 / Real.sqrt (n : ℝ) + 2 / (n : ℝ) := by
    have hBnn : 0 ≤ Real.log ((n : ℝ) + 1) + Real.log (n : ℝ) := by
      have h1 : (0 : ℝ) ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith
    have hBbound : Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)
        ≤ 2 * Real.log (n : ℝ) + 1 / (n : ℝ) := by linarith [hd1]
    have hipos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hs1 : (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ))
          * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hd1 hBnn
    have hs2 : (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)) * (1 / (n : ℝ))
        ≤ (2 * Real.log (n : ℝ) + 1 / (n : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hBbound hipos
    have hnum : (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ))
          * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ (2 * Real.log (n : ℝ) + 1 / (n : ℝ)) * (1 / (n : ℝ)) := le_trans hs1 hs2
    have hu : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) :=
      log_div_le_two_div_sqrt hn1
    have hYnn : (0 : ℝ) ≤ 2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
      have h3 : (0 : ℝ) ≤ (2 * Real.log (n : ℝ)) / (n : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hnpos)
      have h4 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      linarith
    have hYdiv : (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) / Real.log 2
        ≤ 2 * (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
      rw [div_le_iff₀ hlog2pos]
      have hprod : (0 : ℝ) ≤ (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2)
          * (2 * Real.log 2 - 1) := mul_nonneg hYnn (by linarith [hlog2half])
      nlinarith [hprod]
    have hnle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hn1]
    have hsq : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hnpos hnle
    have hB2 : 2 / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) := by
      simp only [div_eq_mul_inv] at hsq ⊢
      linarith
    have hA : 4 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 8 / Real.sqrt (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 4 by norm_num)
      calc 4 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 4 * (2 / Real.sqrt (n : ℝ)) := h
        _ = 8 / Real.sqrt (n : ℝ) := by ring
    have hfinal2 : 2 * (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2)
        ≤ 8 / Real.sqrt (n : ℝ) + 2 / (n : ℝ) := by
      simp only [div_eq_mul_inv] at hA hB2 ⊢
      nlinarith [hA, hB2]
    calc ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2) / Real.log 2
        = ((Real.log ((n : ℝ) + 1) + Real.log (n : ℝ))
            * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) / Real.log 2 := by
          rw [sq_sub_sq]
      _ ≤ ((2 * Real.log (n : ℝ) + 1 / (n : ℝ)) * (1 / (n : ℝ))) / Real.log 2 :=
          div_le_div_of_nonneg_right hnum (le_of_lt hlog2pos)
      _ = (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) / Real.log 2 := by ring
      _ ≤ 2 * (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) := hYdiv
      _ ≤ 8 / Real.sqrt (n : ℝ) + 2 / (n : ℝ) := hfinal2
  have hterm2 : 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 2 / (n : ℝ) := by
    simp only [div_eq_mul_inv] at hd1 ⊢
    linarith
  have htotal : ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2) / Real.log 2
      + 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
      + (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1))
      ≤ 8 / Real.sqrt (n : ℝ) + 5 / (n : ℝ) := by
    simp only [div_eq_mul_inv] at hterm1 hterm2 hd2 ⊢
    linarith
  have hsqrt : (1806 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt' (show (0 : ℝ) < 1806 by norm_num)]
    nlinarith [hnR]
  have hfin : 8 / Real.sqrt (n : ℝ) + 5 / (n : ℝ) ≤ 0.016 := by
    have h1 : 8 / Real.sqrt (n : ℝ) ≤ 8 / 1806 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt
    have h2 : 5 / (n : ℝ) ≤ 5 / 3263443 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    have h3 : (8 : ℝ) / 1806 + 5 / 3263443 ≤ 0.016 := by norm_num
    linarith [h1, h2, h3]
  linarith [htotal, hfin]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_regime2_base -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric base case of BW estimate (14) for the value `3263443`:
`(log n)^2/log 2 + 2 log n + log (n+1) + 1 + 1.0826 n ≤ n log 3` for `n = 3263443`.

The proof uses the standard Mathlib decimal bounds `0.6931471803 < log 2`,
`log 2 < 0.6931471808`, `1.0986122885 < log 3`, the monotonicity of `log`, and
`n ≤ 2^22` to obtain `log n ≤ 22 log 2 ≤ 15.25`; the rest is rational arithmetic. -/
theorem est14_regime2_base :
    (Real.log (3263443 : ℝ)) ^ 2 / Real.log 2 + 2 * Real.log (3263443 : ℝ)
      + Real.log (3263444 : ℝ) + 1 + 1.0826 * (3263443 : ℝ) ≤ (3263443 : ℝ) * Real.log 3 := by
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2low : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have h2up : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le
  have h3low : (1.0986 : ℝ) ≤ Real.log 3 := by
    have := Real.log_three_gt_d9; linarith
  have hA0 : 0 ≤ Real.log (3263443 : ℝ) := Real.log_nonneg (by norm_num)
  have hB0 : 0 ≤ Real.log (3263444 : ℝ) := Real.log_nonneg (by norm_num)
  have hA : Real.log (3263443 : ℝ) ≤ (15.25 : ℝ) := by
    have h1 : Real.log (3263443 : ℝ) ≤ Real.log ((2:ℝ)^22) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith [h1, h2up]
  have hB : Real.log (3263444 : ℝ) ≤ (15.25 : ℝ) := by
    have h1 : Real.log (3263444 : ℝ) ≤ Real.log ((2:ℝ)^22) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith [h1, h2up]
  have hA2div : (Real.log (3263443 : ℝ))^2 / Real.log 2 ≤ (336:ℝ) := by
    rw [div_le_iff₀ h2pos]
    have h1 : (Real.log (3263443 : ℝ))^2 ≤ (15.25:ℝ)^2 := by nlinarith [hA, hA0]
    have h2 : (15.25:ℝ)^2 ≤ (336:ℝ) * 0.6931471803 := by norm_num
    have h3 : (336:ℝ) * 0.6931471803 ≤ 336 * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2low (by norm_num)
    linarith
  nlinarith [hA, hB, hA0, hB0, hA2div, h3low, h2pos]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_hanson_num -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The Hanson numeric inequality `est14_hanson_num`

`K = #{i ≤ n : syl i ≤ n}` with `syl` Sylvester's sequence (`Submission.Work.BW.ulcm_le_three_pow`).
For `n ≥ 4096`, `K * log n + log n + log (n+1) + 1 + 1.0826 n ≤ n * log 3`.

Two regimes:

* `4096 ≤ n < 3263443`: `K ≤ 5` (only `syl 0,…,syl 4 = 2,3,7,43,1807` can be `≤ n`), so it
  suffices that `6 log n + log (n+1) + 1 + 1.0826 n ≤ n log 3` (`bwLocal343_est14_regime1`).
* `n ≥ 3263443`: `2 ^ i ≤ syl i` gives `K ≤ log n / log 2 + 1`, so it suffices that
  `(log n)^2 / log 2 + 2 log n + log (n+1) + 1 + 1.0826 n ≤ n log 3` (`est14_regime2`, whose
  forward difference is `≤ 1.0986 ≤ log 3`, with base case at `n = 3263443`).

The small helpers are re-proved here (privately) so the file depends only on the stable `syl`
API, not on the inlined copies living in `ulcm_le_three_pow` or the standalone
`syl_card_le_*`/`num_regime1` modules.
-/

namespace Work.BW

open Finset

/-! ## Elementary helpers (private copies) -/

private lemma bwLocal343_est14_log_le_log4096_add {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ Real.log 4096 + (x - 4096) / 4096 := by
  have h4096 : (4096 : ℝ) ≠ 0 := by norm_num
  have h := Real.log_le_sub_one_of_pos (x := x / 4096) (by positivity)
  rw [Real.log_div (ne_of_gt hx) h4096] at h
  have hx' : x / 4096 - 1 = (x - 4096) / 4096 := by ring
  linarith [h, hx']

/-- In the first regime only `syl 0 ≤ … ≤ syl 4 = 1807` can be `≤ n`. -/
private theorem bwLocal343_est14_K_le_five (n : ℕ) (hn : n < 3263443) :
    ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card ≤ 5 := by
  have hsyl5 : syl 5 = 3263443 := by decide
  calc ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card
      ≤ (Finset.range 5).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        simp only [Finset.mem_range]
        by_contra hcon
        have h5i : 5 ≤ i := by omega
        have hle : syl 5 ≤ syl i := syl_mono h5i
        omega
    _ = 5 := Finset.card_range 5

private lemma bwLocal343_est14_syl_two_pow_le (i : ℕ) : 2 ^ i ≤ syl i := by
  have hprod : (∏ j ∈ Finset.range i, syl j) = syl i - 1 := syl_prod i
  have h2 : 2 ^ i ≤ ∏ j ∈ Finset.range i, syl j := by
    calc 2 ^ i = ∏ _j ∈ Finset.range i, (2 : ℕ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range i, syl j := Finset.prod_le_prod' (fun j _ => syl_two_le j)
  omega

/-- `K ≤ log n / log 2 + 1`, because `syl i ≥ 2 ^ i`. -/
private theorem bwLocal343_est14_K_le_log (n : ℕ) :
    (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) ≤
      Real.log n / Real.log 2 + 1 := by
  set S := (Finset.range (n + 1)).filter (fun i => syl i ≤ n) with hS
  set m := Nat.floor (Real.log n / Real.log 2) with hm
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro i hi
    rw [hS, Finset.mem_filter] at hi
    obtain ⟨hirange, hsyl⟩ := hi
    rw [Finset.mem_range] at hirange ⊢
    have h2i : 2 ^ i ≤ syl i := bwLocal343_est14_syl_two_pow_le i
    have hle : (2 : ℝ) ^ i ≤ (n : ℝ) := by
      have : ((2 ^ i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans h2i hsyl
      simpa using this
    have hlog : ((i : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ i) hle
      rwa [Real.log_pow] at h
    have hile : ((i : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      linarith
    have : i ≤ m := by
      rw [hm]
      exact Nat.le_floor hile
    omega
  have hcard_nat : S.card ≤ m + 1 := by
    simpa using Finset.card_le_card hsub
  have hcard : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
    have h : ((S.card : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    push_cast at h
    linarith
  have hmle : (m : ℝ) ≤ Real.log n / Real.log 2 := by
    apply Nat.floor_le
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [Real.log_zero]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (le_of_lt hlog2pos)
  linarith

/-- First-regime inequality `6 log n + log (n+1) + 1 + 1.0826 n ≤ n log 3` for `n ≥ 4096`,
by the tangent bound `log x ≤ log 4096 + (x - 4096)/4096`. -/
private theorem bwLocal343_est14_regime1 (n : ℕ) (hn : 4096 ≤ n) :
    6 * Real.log n + Real.log (n + 1) + 1 + 1.0826 * n ≤ n * Real.log 3 := by
  have hnR : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : Real.log n ≤ Real.log 4096 + ((n : ℝ) - 4096) / 4096 :=
    bwLocal343_est14_log_le_log4096_add hnpos
  have h2 : Real.log (n + 1) ≤ Real.log 4096 + ((n : ℝ) + 1 - 4096) / 4096 := by
    have h := bwLocal343_est14_log_le_log4096_add (x := (n : ℝ) + 1) hn1pos
    simpa using h
  have hlog4096 : Real.log 4096 = 12 * Real.log 2 := by
    have h : (4096 : ℝ) = 2 ^ 12 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have h4 : Real.log 4096 ≤ 8.3184 := by
    rw [hlog4096]
    have hlt := Real.log_two_lt_d9
    nlinarith
  have h5 : (1.0986122885 : ℝ) ≤ Real.log 3 := le_of_lt Real.log_three_gt_d9
  have hmain : 6 * Real.log n + Real.log (n + 1) + 1 + 1.0826 * n
      ≤ (n : ℝ) * 1.0986122885 := by
    linarith [h1, h2, h4, hnR]
  have hmult : (n : ℝ) * 1.0986122885 ≤ (n : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_left h5 (le_of_lt hnpos)
  linarith [hmain, hmult]

/-! ## Second regime -/

/-- Regime-2 numerical inequality, obtained by induction on `n` from the base case
`est14_regime2_base` at `n = 3263443` and the increment estimate `est14_regime2_step`
(the forward difference of the left-hand side is at most `0.016 + 1.0826 = 1.0986 ≤ log 3`). -/
theorem est14_regime2 (n : ℕ) (hn : 3263443 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 / Real.log 2 + 2 * Real.log (n : ℝ) + Real.log ((n : ℝ) + 1)
      + 1 + 1.0826 * (n : ℝ) ≤ (n : ℝ) * Real.log 3 := by
  have hlog3 : (1.0986 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  refine Nat.le_induction ?base ?step n hn
  · -- base case at `n = 3263443`
    rw [show ((3263443 : ℕ) : ℝ) + 1 = (3263444 : ℝ) by norm_num]
    exact est14_regime2_base
  · -- inductive step: control the forward difference
    intro n hn ih
    push_cast
    have harg : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    simp only [harg]
    have hS := est14_regime2_step n hn
    have h1 : (Real.log ((n : ℝ) + 1)) ^ 2 / Real.log 2 + 2 * Real.log ((n : ℝ) + 1)
          + Real.log ((n : ℝ) + 2) + 1 + 1.0826 * ((n : ℝ) + 1)
        = ((Real.log (n : ℝ)) ^ 2 / Real.log 2 + 2 * Real.log (n : ℝ) + Real.log ((n : ℝ) + 1)
            + 1 + 1.0826 * (n : ℝ))
          + (((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2) / Real.log 2
              + 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
              + (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) + 1.0826) := by ring
    rw [show ((n : ℝ) + 1) * Real.log 3 = (n : ℝ) * Real.log 3 + Real.log 3 by ring]
    linarith [h1, hS, ih, hlog3]

/-! ## The target -/

/-- **Numeric inequality for Hanson's bound.** For `n ≥ 4096`,
`K * log n + log n + log (n+1) + 1 + 1.0826 n ≤ n * log 3`, where `K = #{i ≤ n : syl i ≤ n}`
is the number of Sylvester terms `syl i ≤ n` (`syl` is Sylvester's sequence, defined in
`Submission.Work.BW.ulcm_le_three_pow`). -/
theorem est14_hanson_num (n : ℕ) (hn : 4096 ≤ n) :
    (((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card : ℝ) * Real.log n
      + Real.log n + Real.log (n + 1) + 1 + n * 1.0826 ≤ n * Real.log 3 := by
  set K : ℕ := ((Finset.range (n + 1)).filter (fun i => syl i ≤ n)).card with hK
  have hn1 : 1 ≤ n := by omega
  have hlogpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rcases lt_or_ge n 3263443 with hlt | hge
  · -- Regime 1: at most five Sylvester terms are `≤ n`.
    have hK5 : K ≤ 5 := bwLocal343_est14_K_le_five n hlt
    have hK5r : (K : ℝ) ≤ 5 := by exact_mod_cast hK5
    have hmul : (K : ℝ) * Real.log n ≤ 5 * Real.log n :=
      mul_le_mul_of_nonneg_right hK5r hlogpos
    have hr := bwLocal343_est14_regime1 n hn
    linarith [hmul, hr]
  · -- Regime 2: `K ≤ log₂ n + 1`.
    have hKl : (K : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
      rw [hK]; exact bwLocal343_est14_K_le_log n
    have hmul : (K : ℝ) * Real.log n ≤ (Real.log n / Real.log 2 + 1) * Real.log n :=
      mul_le_mul_of_nonneg_right hKl hlogpos
    have hr := est14_regime2 n hge
    have hid : (Real.log n / Real.log 2 + 1) * Real.log n
        = (Real.log n) ^ 2 / Real.log 2 + Real.log n := by ring
    linarith [hmul, hr, hid.le, hid.ge]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_phibound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Every value of `φ ∘ p` is at most `exp (lnp φ p)`, where `lnp φ p = log (sup_i ‖φ (p i)‖)` (BW's `ln(p) = log max_λ |p(λ)|`). Needs `p ≠ 0` so that the supremum is positive. -/
theorem est14_phibound {K : Type*} [Field K] {ι : Type*} [Fintype ι] (φ : K →+* ℂ) (p : ι → K)
    (hp0 : p ≠ 0) (i : ι) : ‖φ (p i)‖ ≤ Real.exp (lnp φ p) := by
  -- the supremum of the norms is bounded (finitely many indices)
  have hbdd : BddAbove (Set.range fun i => ‖φ (p i)‖) := (Set.finite_range _).bddAbove
  have hle : ∀ j, ‖φ (p j)‖ ≤ ⨆ i, ‖φ (p i)‖ := fun j => le_ciSup hbdd j
  -- `p` is nonzero, so some value `p j` is nonzero, and `φ` is injective on the field `K`
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp0
  have hjne : φ (p j) ≠ 0 :=
    fun hc => hj (RingHom.injective φ (hc.trans (map_zero φ).symm))
  -- hence the supremum is strictly positive and `exp (log ·)` inverts it
  have hpos : 0 < ⨆ i, ‖φ (p i)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hjne) (hle j)
  rw [lnp, Real.exp_log hpos]
  exact hle i

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_thetaopt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The calculus step of BW (13): `h(1 + log(1 + x/h)) ≤ h (log μ + 2/μ) + x/μ` for `h, μ > 0`, `x ≥ 0` (maximise `log(1+u) - u/μ` at `u = x/h`). -/
theorem est14_thetaopt {mu h x : ℝ} (hmu : 0 < mu) (hh : 0 < h) (hx : 0 ≤ x) :
    h * (1 + Real.log (1 + x / h)) ≤ h * (Real.log mu + 2 / mu) + x / mu := by
  have h1u : 0 < 1 + x / h := by positivity
  -- Apply the tangent-line bound `log z ≤ z - 1` at `z = (1 + x/h)/μ`:
  -- `log(1 + x/h) - log μ ≤ (1 + x/h)/μ - 1 ≤ x/h/μ + 2/μ - 1`.
  have hlog : Real.log (1 + x / h) ≤ Real.log mu + 2 / mu + x / h / mu - 1 := by
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + x / h) / mu by positivity)
    rw [Real.log_div (ne_of_gt h1u) (ne_of_gt hmu)] at hl
    have hle : (1 + x / h) / mu - 1 ≤ 2 / mu + x / h / mu - 1 := by
      have hEq : (1 + x / h) / mu = 1 / mu + x / h / mu := by field_simp
      rw [hEq]
      have h2 : 1 / mu ≤ 2 / mu := by
        rw [div_le_div_iff_of_pos_right hmu]; norm_num
      linarith
    linarith
  have key : 1 + Real.log (1 + x / h) ≤ Real.log mu + 2 / mu + x / h / mu := by linarith
  calc h * (1 + Real.log (1 + x / h)) ≤ h * (Real.log mu + 2 / mu + x / h / mu) :=
        mul_le_mul_of_nonneg_left key (le_of_lt hh)
    _ = h * (Real.log mu + 2 / mu) + x / mu := by field_simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_torusbound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! BW §14, torus factor of one summand of `g^{(J)}`.

`g^{(J)}(z;t) = Q^{(J)}(z, α'^z;t)` is a sum over the index set `AuxIdx r h D₀ D` of a
coefficient (the `φ(p(λ))·Π·u(h)^{t₀}·Θ`-factor, handled elsewhere) times the torus factor

  `estTorus J (lamP …) z λ = ∏_j (e^{z·lamP_j})^{λ_j/2^J}`.

Here we only bound that torus factor. With `‖e^w‖ = e^{Re w} ≤ e^{‖w‖}` and
`‖w^k‖ = ‖w‖^k = e^{k·Re w}` for `k : ℕ`,

  `‖estTorus J (lamP…) z λ‖ = exp(Σ_j (λ_j/2^J)·Re(z·lamP_j))`
                            `≤ exp(‖z‖ · Σ_j (λ_j/2^J)·‖lamP_j‖)`.

BW §11 gives `hmod α'_j (lamP_j) ≤ σ_j`, hence `‖lamP_j‖ ≤ d·σ_j` (`d = [K:ℚ]`), and
`D_j = [D/(r d σ_j)]`, so `λ_j ≤ D_j` gives `λ_j‖lamP_j‖ ≤ D_j·d·σ_j ≤ D/r`
(since `D_j ≤ D/(r d σ_j)`). Summing over the `r` indices and dividing by `2^J`:

  `Σ_j (λ_j/2^J)·‖lamP_j‖ ≤ (1/2^J)·Σ_j D_j·d·σ_j ≤ D/2^J`,

and multiplying by `‖z‖` gives `‖estTorus J (lamP…) z λ‖ ≤ exp(‖z‖·D/2^J)`. -/

namespace Work.BW

/-- The torus factor is bounded by the exponential of the (scaled) sum of `‖z‖‖ℓ_j‖`:
`‖∏_j (e^{zℓ_j})^{n_j/2^J}‖ ≤ exp(Σ_j (n_j/2^J)‖z‖‖ℓ_j‖)`, the `n_j/2^J` being natural
quotients on both sides. -/
lemma estTorus_norm_le {r : ℕ} (J : ℕ) (ℓ : Fin r → ℂ) (z : ℂ) (n : Fin r → ℕ) :
    ‖estTorus J ℓ z n‖ ≤
      Real.exp (∑ j, (((n j / 2 ^ J : ℕ) : ℝ) * (‖z‖ * ‖ℓ j‖))) := by
  rw [estTorus, norm_prod]
  have h₂ : ∀ j : Fin r,
      ‖(Complex.exp (z * ℓ j)) ^ (n j / 2 ^ J)‖
        = Real.exp (((n j / 2 ^ J : ℕ) : ℝ) * ((z * ℓ j).re)) := by
    intro j
    rw [norm_pow, Complex.norm_exp]
    exact (Real.exp_nat_mul ((z * ℓ j).re) (n j / 2 ^ J)).symm
  rw [Finset.prod_congr rfl (fun j _ => h₂ j)]
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro j _
  have hre : (z * ℓ j).re ≤ ‖z‖ * ‖ℓ j‖ := by
    calc (z * ℓ j).re ≤ ‖z * ℓ j‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖ℓ j‖ := norm_mul _ _
  exact mul_le_mul_of_nonneg_left hre (Nat.cast_nonneg _)

/-- BW §11: from `BH`, the determination `lamP_j` of `log α'_j` satisfies
`‖lamP_j‖ ≤ d·σ_j`, `d = [K:ℚ]`. Indeed `‖lamP_j‖/d ≤ hmod α'_j (lamP_j) ≤ σ_j`. -/
lemma norm_lamP_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (j : Fin r) :
    ‖lamP φ α v L j‖ ≤ (dK K : ℝ) * σ j := by
  obtain ⟨-, -, -, -, -, hσ, -, -⟩ := H.hBH
  have hd : 0 < (dK K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have h1 : ‖lamP φ α v L j‖ / (dK K : ℝ) ≤ hmod (α' j) (lamP φ α v L j) := by
    rw [hmod]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : ‖lamP φ α v L j‖ ≤ hmod (α' j) (lamP φ α v L j) * (dK K : ℝ) := by
    rw [div_le_iff₀ hd] at h1
    exact h1
  calc ‖lamP φ α v L j‖ ≤ hmod (α' j) (lamP φ α v L j) * (dK K : ℝ) := h2
    _ ≤ σ j * (dK K : ℝ) := mul_le_mul_of_nonneg_right (hσ j) (le_of_lt hd)
    _ = (dK K : ℝ) * σ j := by ring

/-- `D_j·d·σ_j ≤ D/r` from `D_j = [D/(r d σ_j)]` and `σ_j ≥ 1/d`. -/
lemma pDj_mul_sigma_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (j : Fin r) :
    (pDj r d σ j : ℝ) * ((d : ℝ) * σ j) ≤ pD r d σ / r := by
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hσpos : 0 < σ j :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (d : ℝ)) (hσ j)
  have hden : 0 < (r : ℝ) * (d : ℝ) * σ j := mul_pos (mul_pos hrpos hdpos) hσpos
  have h1 := pDj_le hr hd σ hσ j
  rw [le_div_iff₀ hden] at h1
  rw [le_div_iff₀ hrpos]
  nlinarith [h1]

/-- The torus factor of one summand of `g^{(J)}` is bounded by `exp(‖z‖ D / 2^J)`: `∏_j |e^{z·lamP_j}|^{λ_j/2^J} ≤ exp(‖z‖ Σ_j (λ_j/2^J)‖lamP_j‖)`, and `Σ_j D_j σ_j ≤ D/d`, `‖lamP_j‖ ≤ d σ_j` (BW §11), `λ_j ≤ D_j`. -/
theorem est14_torusbound {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (z : ℂ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))‖ ≤
      Real.exp (‖z‖ * acD K σ / 2 ^ J) := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := Module.finrank_pos (R := ℚ) (M := K)
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hfac : ∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * (‖z‖ * ‖lamP φ α v L j‖))
      = ‖z‖ * ∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * ‖lamP φ α v L j‖) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hstep : ∀ j : Fin r,
      ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * ‖lamP φ α v L j‖)
        ≤ ((pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j)) / (2 : ℝ) ^ J := by
    intro j
    have hlam : (lm.2.2 j : ℕ) ≤ pDj r (dK K) σ j := Nat.lt_succ_iff.mp (lm.2.2 j).isLt
    have hk : (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) ≤ (pDj r (dK K) σ j : ℝ) / (2 : ℝ) ^ J := by
      calc (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ)
          ≤ (((pDj r (dK K) σ j) / 2 ^ J : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_le_div_right hlam)
        _ ≤ (pDj r (dK K) σ j : ℝ) / ((2 ^ J : ℕ) : ℝ) := Nat.cast_div_le
        _ = (pDj r (dK K) σ j : ℝ) / (2 : ℝ) ^ J := by rw [Nat.cast_pow]; norm_num
    calc ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * ‖lamP φ α v L j‖)
        ≤ ((pDj r (dK K) σ j : ℝ) / (2 : ℝ) ^ J) * ((dK K : ℝ) * σ j) :=
          mul_le_mul hk (norm_lamP_le H j) (norm_nonneg (lamP φ α v L j)) (by positivity)
      _ = ((pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j)) / (2 : ℝ) ^ J := by ring
  have hsum : (∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * ‖lamP φ α v L j‖))
      ≤ pD r (dK K) σ / (2 : ℝ) ^ J := by
    calc ∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * ‖lamP φ α v L j‖)
        ≤ ∑ j, ((pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j)) / (2 : ℝ) ^ J :=
          Finset.sum_le_sum (fun j _ => hstep j)
      _ = (∑ j, (pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j)) / (2 : ℝ) ^ J := by
          rw [Finset.sum_div]
      _ ≤ pD r (dK K) σ / (2 : ℝ) ^ J := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc ∑ j, (pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j)
              ≤ ∑ _j : Fin r, pD r (dK K) σ / (r : ℝ) :=
                Finset.sum_le_sum (fun j _ => pDj_mul_sigma_le hr hd σ hσ j)
            _ = (r : ℝ) * (pD r (dK K) σ / (r : ℝ)) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = pD r (dK K) σ := by
                have hr0 : (r : ℝ) ≠ 0 := by positivity
                field_simp
  calc ‖estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))‖
      ≤ Real.exp (∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * (‖z‖ * ‖lamP φ α v L j‖))) :=
        estTorus_norm_le J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
    _ = Real.exp (‖z‖ * ∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * ‖lamP φ α v L j‖)) := by
        rw [hfac]
    _ ≤ Real.exp (‖z‖ * (pD r (dK K) σ / (2 : ℝ) ^ J)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (norm_nonneg z))
    _ = Real.exp (‖z‖ * acD K σ / 2 ^ J) := by
        congr 1
        rw [show acD K σ = pD r (dK K) σ from rfl]
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14_sigbound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ### Auxiliary facts for the exponent bound of BW (14)

The exponent `δ_λ = Σ_j (λ_j/2^J) z (M_j − L_j)` of the `λ`-th summand of `f^{(J)} − g^{(J)}`
satisfies `|δ_λ| ≤ |Λ| · ‖z‖ D / 2^J`, because `M_j − L_j = −(L_{jk}/b_k) 2^{−v} Λ`, the §11
estimate `Σ_j D_j |L_{jk}| ≤ 2^v D` holds, and `|b_k| ≥ 1`. -/

/-- `‖((2 : ℂ) ^ v)⁻¹‖ = ((2 : ℝ) ^ v)⁻¹`. -/
private lemma bwLocal347_norm_inv_two_pow (v : ℕ) : ‖(((2 : ℂ) ^ v)⁻¹)‖ = ((2 : ℝ) ^ v)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.norm_ofNat]

/-- The exact value of `‖(x : ℂ) / (y : ℂ)‖` for integers `x`, `y`. -/
private lemma bwLocal347_norm_ratio_int (x y : ℤ) :
    ‖(x : ℂ) / (y : ℂ)‖ = |((x : ℤ) : ℝ)| / |((y : ℤ) : ℝ)| := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_intCast]

/-- Triangle inequality for the exponent: the constants `z`, `(2^v)⁻¹` and `Λ = lam φ α b` factor
out of the sum defining `estSig`. -/
private lemma bwLocal347_estSig_norm_aux {K : Type*} [Field K] {n r : ℕ} {h D0 : ℕ} {Dj : Fin r → ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (v : ℕ)
    (L : Fin r → Fin n → ℤ) (J : ℕ) (z : ℂ) (lm : AuxIdx r h D0 Dj) :
    ‖estSig φ α b k v L J z lm‖ ≤
      ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ *
        ∑ j : Fin r, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
          (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|) := by
  have hinner : ∀ j : Fin r,
      z * (ellM φ α b k v L j - lamP φ α v L j)
        = z * (-((((L j k : ℂ) / (b k : ℂ)) * ((2 : ℂ) ^ v)⁻¹) * lam φ α b)) := by
    intro j
    simp only [ellM]
    ring
  have hterm : ∀ j : Fin r,
      ‖((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ)) *
          (z * (ellM φ α b k v L j - lamP φ α v L j))‖
        = ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ *
            ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
              (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|)) := by
    intro j
    rw [hinner j]
    simp only [norm_mul, norm_neg, bwLocal347_norm_ratio_int, bwLocal347_norm_inv_two_pow, norm_natCast]
    ring
  unfold estSig
  calc ‖∑ j : Fin r, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ)) *
          (z * (ellM φ α b k v L j - lamP φ α v L j))‖
      ≤ ∑ j : Fin r, ‖((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ)) *
          (z * (ellM φ α b k v L j - lamP φ α v L j))‖ :=
        norm_sum_le Finset.univ _
    _ = ∑ j : Fin r, ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ *
          ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
            (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|)) :=
        Finset.sum_congr rfl (fun j _ => hterm j)
    _ = ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ *
          ∑ j : Fin r, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
            (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|)) := by
        rw [Finset.mul_sum]

/-- BW §11: the `λ`-weighted column estimate `Σ_j (λ_j/2^J)(|L_{jk}|/|b_k|) ≤ 2^v D / 2^J`. -/
private lemma bwLocal347_sig_sum_aux {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    (∑ j : Fin r, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
        (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|))
      ≤ (2 : ℝ) ^ v * acD K σ / 2 ^ J := by
  obtain ⟨_, hr, hBH, _, _, _, _, _⟩ := H
  obtain ⟨_, _, _, _, hσpos, hα'hmod, hrow, _⟩ := hBH
  have hdR1 : (1 : ℝ) ≤ (dK K : ℝ) := by
    rw [Nat.one_le_cast_iff_ne_zero]
    exact (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hd0 : (0 : ℝ) < (dK K : ℝ) := lt_of_lt_of_le zero_lt_one hdR1
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmh_ge : ∀ i : Fin n, 1 / (dK K : ℝ) ≤ BakerWustholz.modifiedHeight φ (α i) := by
    intro i
    simp only [BakerWustholz.modifiedHeight, dK]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hmh_nn : ∀ i : Fin n, 0 ≤ BakerWustholz.modifiedHeight φ (α i) :=
    fun i => le_trans (le_of_lt (one_div_pos.mpr hd0)) (hmh_ge i)
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := by
    intro j
    have h1 : 1 / (dK K : ℝ) ≤ hmod (α' j) (lamP φ α v L j) := by
      simp only [hmod, dK]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans h1 (hα'hmod j)
  have hDnn : 0 ≤ pD r (dK K) σ := by
    simp only [pD]
    have hlog : 0 ≤ Real.log (2 * ↑r * ↑(dK K)) := by
      apply Real.log_nonneg
      have h2 : (1 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hr)
      nlinarith [h2, hdR1]
    have hp : 0 ≤ ∏ j : Fin r, σ j := Finset.prod_nonneg (fun j _ => (hσpos j).le)
    have h1 : (0 : ℝ) ≤ 2 * (r : ℝ) ^ r := by positivity
    have h2 : (0 : ℝ) ≤ (32 * (dK K : ℝ)) ^ (r + 1) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) hlog) hp
  -- the per-column bound `D_j |L_{jk}| ≤ 2^v D / r`
  have hcol : ∀ j : Fin r,
      (pDj r (dK K) σ j : ℝ) * |((L j k : ℤ) : ℝ)| ≤ (2 : ℝ) ^ v * pD r (dK K) σ / (r : ℝ) := by
    intro j
    have hσj : 0 < σ j := hσpos j
    have hLjk : |((L j k : ℤ) : ℝ)| ≤ (2 : ℝ) ^ v * σ j * (dK K : ℝ) := by
      have hsingle : |((L j k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k)
          ≤ ∑ i : Fin n, |((L j i : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i) := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({k} : Finset (Fin n)))
          (f := fun i => |((L j i : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i))
          (Finset.subset_univ _) (fun x _ _ => mul_nonneg (abs_nonneg _) (hmh_nn x))
        rwa [Finset.sum_singleton] at hsub
      have h1 : |((L j k : ℤ) : ℝ)| / (dK K : ℝ) ≤ (2 : ℝ) ^ v * σ j := by
        calc |((L j k : ℤ) : ℝ)| / (dK K : ℝ)
            = |((L j k : ℤ) : ℝ)| * (1 / (dK K : ℝ)) := by ring
          _ ≤ |((L j k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k) :=
              mul_le_mul_of_nonneg_left (hmh_ge k) (abs_nonneg _)
          _ ≤ ∑ i : Fin n, |((L j i : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i) := hsingle
          _ ≤ (2 : ℝ) ^ v * σ j := hrow j
      rwa [div_le_iff₀ hd0] at h1
    have hfloor : (pDj r (dK K) σ j : ℝ) ≤ pD r (dK K) σ / ((r : ℝ) * (dK K : ℝ) * σ j) := by
      rw [pDj]
      refine Nat.floor_le ?_
      have hden : 0 < (r : ℝ) * (dK K : ℝ) * σ j := by positivity
      exact div_nonneg hDnn hden.le
    calc (pDj r (dK K) σ j : ℝ) * |((L j k : ℤ) : ℝ)|
        ≤ (pD r (dK K) σ / ((r : ℝ) * (dK K : ℝ) * σ j)) * ((2 : ℝ) ^ v * σ j * (dK K : ℝ)) :=
          mul_le_mul hfloor hLjk (abs_nonneg _) (div_nonneg hDnn (by positivity))
      _ = (2 : ℝ) ^ v * pD r (dK K) σ / (r : ℝ) := by
          rw [div_mul_eq_mul_div,
            div_eq_div_iff (by positivity : (r : ℝ) * (dK K : ℝ) * σ j ≠ 0)
              (ne_of_gt hr0)]
          ring
  have hDsum : (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * |((L j k : ℤ) : ℝ)|)
      ≤ (2 : ℝ) ^ v * acD K σ := by
    calc ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * |((L j k : ℤ) : ℝ)|
        ≤ ∑ _j : Fin r, (2 : ℝ) ^ v * pD r (dK K) σ / (r : ℝ) :=
          Finset.sum_le_sum (fun j _ => hcol j)
      _ = (r : ℝ) * ((2 : ℝ) ^ v * pD r (dK K) σ / (r : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (2 : ℝ) ^ v * acD K σ := by
          show (r : ℝ) * ((2 : ℝ) ^ v * pD r (dK K) σ / (r : ℝ))
              = (2 : ℝ) ^ v * pD r (dK K) σ
          rw [mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hr0)]
  -- assemble: `λ_j ≤ D_j` and `|b_k| ≥ 1`
  have hcast : (((2 : ℕ) ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; ring
  calc ∑ j : Fin r, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
          (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|)
      ≤ ∑ j : Fin r, ((pDj r (dK K) σ j : ℝ) / (2 : ℝ) ^ J) * |((L j k : ℤ) : ℝ)| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hDj : (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ)
            ≤ (pDj r (dK K) σ j : ℝ) / (2 : ℝ) ^ J := by
          have hle : (lm.2.2 j : ℕ) ≤ pDj r (dK K) σ j :=
            Nat.lt_succ_iff.mp (lm.2.2 j).isLt
          have hdiv := Nat.cast_div_le (α := ℝ) (m := (lm.2.2 j : ℕ)) (n := 2 ^ J)
          rw [hcast] at hdiv
          exact le_trans hdiv (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity))
        have habs : |((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)| ≤ |((L j k : ℤ) : ℝ)| := by
          rcases eq_or_ne (b k) 0 with hb | hb
          · rw [hb]; simp
          · have hb1 : (1 : ℝ) ≤ |((b k : ℤ) : ℝ)| := by
              have h1 : (1 : ℤ) ≤ |b k| := Int.one_le_abs hb
              calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
                _ ≤ ((|b k| : ℤ) : ℝ) := by exact_mod_cast h1
                _ = |((b k : ℤ) : ℝ)| := by rw [Int.cast_abs]
            calc |((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|
                ≤ |((L j k : ℤ) : ℝ)| / 1 :=
                  div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hb1
              _ = |((L j k : ℤ) : ℝ)| := by ring
        have hb0 : (0 : ℝ) ≤ (pDj r (dK K) σ j : ℝ) / (2 : ℝ) ^ J :=
          div_nonneg (by positivity) (by positivity)
        exact mul_le_mul hDj habs (div_nonneg (abs_nonneg _) (abs_nonneg _)) hb0
    _ = (1 / (2 : ℝ) ^ J) * ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * |((L j k : ℤ) : ℝ)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ ≤ (1 / (2 : ℝ) ^ J) * ((2 : ℝ) ^ v * acD K σ) :=
        mul_le_mul_of_nonneg_left hDsum (by positivity)
    _ = (2 : ℝ) ^ v * acD K σ / (2 : ℝ) ^ J := by ring

/-- The exponent `δ_λ = Σ_j (λ_j/2^J) z (M_j - L_j)` of the `λ`-th summand of `f^{(J)} - g^{(J)}` satisfies `|δ_λ| ≤ |Λ| · ‖z‖ D / 2^J`, because `M_j - L_j = -(L_{jk}/b_k) 2^{-v} Λ`, `Σ_j D_j |L_{jk}| ≤ 2^v D` (BW §11) and `|b_k| ≥ 1`. -/
theorem est14_sigbound {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (z : ℂ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖estSig φ α b k v L J z lm‖ ≤ ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) := by
  have hS := bwLocal347_estSig_norm_aux φ α b k v L J z lm
  have hA := bwLocal347_sig_sum_aux H J lm
  calc ‖estSig φ α b k v L J z lm‖
      ≤ ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ *
          ∑ j : Fin r, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) *
            (|((L j k : ℤ) : ℝ)| / |((b k : ℤ) : ℝ)|) := hS
    _ ≤ ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ * ((2 : ℝ) ^ v * acD K σ / 2 ^ J) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) := by
        have hx : ((2 : ℝ) ^ v) ≠ 0 := by positivity
        calc ‖z‖ * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ * ((2 : ℝ) ^ v * acD K σ / 2 ^ J)
            = (‖z‖ * ‖lam φ α b‖) * (((2 : ℝ) ^ v)⁻¹ * (2 : ℝ) ^ v) *
                (acD K σ / 2 ^ J) := by ring
          _ = (‖z‖ * ‖lam φ α b‖) * 1 * (acD K σ / 2 ^ J) := by
                simp only [inv_mul_cancel₀ hx]
          _ = ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est14 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester): BW (14) at descent level `J` (see the statement
below). The proof is assembled from the sibling nodes `acH_lower`, `est_Pi`, `est_Theta_yu`,
`num_T`, `sigma_ge`, `num_D_lower`, `card_auxIdx`, the shared evaluation algebra in
`est14_defs`, and the four helper lemmas `est14_phibound`, `est14_thetaopt`, `est14_torusbound`,
`est14_sigbound`. -/

namespace Work.BW

open MvPolynomial

section Bounds

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
  {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
  {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
  {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}

theorem est14_arith {SD v Q u T' t0 Tst P L h : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hQ : Q ≤ u)
    (hT : T' + t0 ≤ Tst)
    (hP : P * L ≤ 0.02058 * SD)
    (h1 : 0.1 * h * P ≤ 0.0735 * SD)
    (h2 : 0.001 * h * P ≤ 0.000735 * SD)
    (h3 : 0.007 * h * v ≤ 0.001185 * SD) :
    0.001 * h * P + h * T' + P * L + h * t0 + 0.1 * h * P
        + 0.108 * SD + 0.007 * Q + 0.007 * h * v + u + 0.001 * SD + 0.002 * u
      ≤ h * Tst + 0.205 * SD + 1.01 * u := by
  have hT' : h * (T' + t0) ≤ h * Tst := mul_le_mul_of_nonneg_left hT hh
  have hQ' : 0.007 * Q ≤ 0.007 * u := by linarith
  linarith

theorem est14_log_bound {t A : ℝ} (ht : 0 ≤ t) (hA : Real.log 1000 ≤ 0.001 * A) :
    t ≤ Real.exp (0.001 * A + 0.001 * t) := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0]; positivity
  · refine Real.le_exp_of_log_le ?_
    have h1 : Real.log (t / 1000) ≤ t / 1000 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num))
    rw [Real.log_div (ne_of_gt hpos) (by norm_num : (1000:ℝ) ≠ 0)] at h1
    linarith

/-- `d = [K:ℚ] ≥ 1`. -/
lemma one_le_dK : 1 ≤ dK K := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos
  simp only [dK]
  omega

lemma dK_pos_real : (0:ℝ) < (dK K : ℝ) := by
  have h : 0 < dK K := lt_of_lt_of_le Nat.zero_lt_one one_le_dK
  exact_mod_cast h

/-- `Λ ≠ 0` (from the `ℚ`-independence of the `log φ(αᵢ)` and `b k ≠ 0`). -/
lemma est14_lam_ne_zero (H : ACHyp φ α b k c v L α' σ ι p) : lam φ α b ≠ 0 := by
  intro h0
  have hlin := H.hst.2.2.1
  have hbk : b k ≠ 0 := H.hst.2.2.2.2.1
  have hsmul : ∀ i : Fin n,
      ((b i : ℚ) • Complex.log (φ (α i))) = (b i : ℂ) * Complex.log (φ (α i)) := by
    intro i
    rw [Algebra.smul_def]
    exact congrArg (· * Complex.log (φ (α i))) (Rat.cast_intCast (b i))
  have hsum : (∑ i, (b i : ℚ) • Complex.log (φ (α i))) = 0 := by
    calc (∑ i, (b i : ℚ) • Complex.log (φ (α i)))
        = ∑ i, (b i : ℂ) * Complex.log (φ (α i)) := Finset.sum_congr rfl (fun i _ => hsmul i)
      _ = lam φ α b := by rw [lam]
      _ = 0 := h0
  have hker := Fintype.linearIndependent_iff.mp hlin (fun i => (b i : ℚ)) hsum
  exact hbk (by exact_mod_cast hker k)

/-- BW (10): `‖Λ‖ ≤ exp(-9·2^r S D)`. -/
lemma est14_lambda_le (H : ACHyp φ α b k c v L α' σ ι p) :
    ‖lam φ α b‖ ≤ Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ)) := by
  have hne := est14_lam_ne_zero H
  have hpos : 0 < ‖lam φ α b‖ := norm_pos_iff.mpr hne
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr H.h10

/-- The Hanson bound in the logarithmic form needed here: `log (u(k)) ≤ 1·1 k` for `k ≥ 19`
(`u(k) = lcm(1,…,k)`), obtained from `est14_hanson_entropy` and `est14_hanson_num`. -/
lemma est14_log_ulcm_le (k : ℕ) (hk : 19 ≤ k) : Real.log (ulcm k) ≤ 1.1 * k := by
  have hlog3 : Real.log 3 ≤ 1.0987 := syl_log_facts.2.1
  have hLw : Lw k ≤ 1.0826 := syl_log_facts.2.2.2 k
  have hk0 : (0:ℝ) ≤ (k:ℝ) := by positivity
  have hupos : (0:ℝ) < (ulcm k : ℝ) := by exact_mod_cast ulcm_pos k
  rcases lt_or_ge k 4096 with hk' | hk'
  · have hsmall : (ulcm k : ℝ) ≤ (3:ℝ) ^ k := by
      have h := ulcm_le_three_pow_small k hk'
      have h2 : ((ulcm k : ℕ) : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast h
      simpa using h2
    calc Real.log (ulcm k) ≤ Real.log ((3:ℝ) ^ k) := Real.log_le_log hupos hsmall
      _ = (k:ℝ) * Real.log 3 := by rw [Real.log_pow]
      _ ≤ (k:ℝ) * 1.0987 := mul_le_mul_of_nonneg_left hlog3 hk0
      _ ≤ 1.1 * (k:ℝ) := by linarith
  · have hdvd : sylBlocks k ∣ k.factorial :=
      (dvd_mul_left (sylBlocks k) (ulcm k)).trans (syl_divisibility k)
    have hMpos : 0 < sylBlocks k := Nat.pos_of_ne_zero (sylBlocks_ne_zero k)
    have hnat : ulcm k ≤ k.factorial / sylBlocks k := by
      rw [Nat.le_div_iff_mul_le hMpos]
      exact Nat.le_of_dvd (Nat.factorial_pos k) (syl_divisibility k)
    have hcast : ((k.factorial / sylBlocks k : ℕ) : ℝ) = (k.factorial : ℝ) / (sylBlocks k : ℝ) :=
      Nat.cast_div hdvd (by positivity)
    have hle : (ulcm k : ℝ) ≤ (k.factorial : ℝ) / (sylBlocks k : ℝ) := by
      rw [← hcast]; exact_mod_cast hnat
    have hlog1 : Real.log (ulcm k) ≤ Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) :=
      Real.log_le_log hupos hle
    have hE := est14_hanson_entropy k (by omega)
    have hN := est14_hanson_num k hk'
    have hLk : (k:ℝ) * Lw k ≤ (k:ℝ) * 1.0826 := mul_le_mul_of_nonneg_left hLw hk0
    have hnum : (((Finset.range (k + 1)).filter (fun i => syl i ≤ k)).card : ℝ) * Real.log k
        + Real.log k + Real.log (k + 1) + 1 + (k:ℝ) * 1.0826 ≤ (k:ℝ) * Real.log 3 := hN
    have hmain : Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) ≤ (k:ℝ) * 1.0987 := by
      have hk3 : (k:ℝ) * Real.log 3 ≤ (k:ℝ) * 1.0987 := mul_le_mul_of_nonneg_left hlog3 hk0
      linarith [hE, hLk, hnum, hk3]
    linarith [hlog1, hmain, hk0]

/-- `(u(h))^{t₀} ≤ exp(h t₀ + 0·1 h T)` (BW §13, from `u(h) ≤ 3^h` = `est14_log_ulcm_le`). -/
lemma est14_ulcm_le (H : ACHyp φ α b k c v L α' σ ι p) {t0 : ℕ}
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ)) :
    ‖((ulcm (acH K b v) : ℂ) ^ t0)‖ ≤
      Real.exp ((acH K b v : ℝ) * (t0 : ℝ) + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
  have hlogu := est14_log_ulcm_le (acH K b v) (acH_lower H).1
  have ht0nn : (0:ℝ) ≤ (t0:ℝ) := Nat.cast_nonneg _
  have hlog : (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ)) * (t0:ℝ) ≤
      0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
    have h1 : Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) ≤ 0.1 * (acH K b v : ℝ) := by
      linarith [hlogu]
    calc (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ)) * (t0:ℝ)
        ≤ (0.1 * (acH K b v : ℝ)) * (t0:ℝ) := mul_le_mul_of_nonneg_right h1 ht0nn
      _ = 0.1 * (acH K b v : ℝ) * (t0:ℝ) := by ring
      _ ≤ 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
          have h3 : (0:ℝ) ≤ 0.1 * (acH K b v : ℝ) := by positivity
          nlinarith [ht0, h3]
  rw [Complex.norm_pow, Complex.norm_natCast]
  refine Real.le_exp_of_log_le ?_
  rw [Real.log_pow]
  nlinarith [hlog]

/-- The numeric factor of BW (13), assembled from the two sorry-free pieces `num13_hpart` and
`num13_xpart` of `Submission.Work.BW.num_13` (the `num_13` theorem itself is not used here: its
Hanson input `ulcm_le_three_pow` is still being completed). -/
lemma est14_num_CD {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (x : ℝ) (hx : 0 ≤ x) :
    ((Real.log (57 * (r : ℝ) * (d : ℝ)) + 2 / (57 * (r : ℝ) * (d : ℝ))) * (h : ℝ)
        + x / (57 * (r : ℝ) * (d : ℝ))) * ((pD0 r d σ : ℝ) + 1) ≤
      (0.108 * (pS r d h : ℝ) + 0.007 * x) * pD r d σ / (d : ℝ) := by
  have hpart := num13_hpart hr hd σ hσ
  have xpart := num13_xpart hr hd σ hσ
  have hh0 : (0:ℝ) ≤ (h:ℝ) := by positivity
  have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
    simp only [pS]; push_cast; ring
  have h1 : (Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
        * ((pD0 r d σ : ℝ) + 1)
      ≤ 1.728 * (r:ℝ) * pD r d σ * (h:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hpart hh0
    linarith [h]
  have h2 : x / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
      ≤ 0.007 * x * pD r d σ / (d:ℝ) := by
    have hstep : x / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
        ≤ x / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ)) :=
      mul_le_mul_of_nonneg_left xpart (by positivity)
    have hxe : x / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ))
        = 0.007 * x * pD r d σ / (d:ℝ) := by
      field_simp
      ring
    rw [hxe] at hstep
    exact hstep
  rw [add_mul]
  have hS3 : (0.108:ℝ) * (pS r d h : ℝ) * pD r d σ / (d:ℝ)
      = 1.728 * (r:ℝ) * pD r d σ * (h:ℝ) := by
    rw [hS]; field_simp; ring
  have hRHS : (0.108 * (pS r d h : ℝ) + 0.007 * x) * pD r d σ / (d:ℝ)
      = 0.108 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) + 0.007 * x * pD r d σ / (d:ℝ) := by
    ring
  rw [hRHS, hS3]
  linarith [h1, h2]

/-- The `Y₀`-part of a summand: `Θ(2^{-J}z + λ_{-1})` is at most
`exp((0·108 S + 0·007 (|z|/2^J + h))D/d)`. -/
lemma est14_aeval_le (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (t0 : ℕ) (z : ℂ)
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ))
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
        (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))‖ ≤
      Real.exp ((0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) *
        acD K σ / (dK K : ℝ)) := by
  have hHn : 0 < acH K b v := by have h := (acH_lower H).1; omega
  have hh1 : 1 ≤ acH K b v := by have h := (acH_lower H).1; omega
  have hHpos : (0:ℝ) < (acH K b v : ℝ) := by exact_mod_cast hHn
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hr2' : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
  have hdr : (0:ℝ) < (dK K : ℝ) := dK_pos_real
  have hmu : (0:ℝ) < 57 * (r : ℝ) * (dK K : ℝ) := by nlinarith [hr2', hdr]
  set w : ℂ := (((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ) with hwdef
  have hw : ‖w‖ ≤ ‖z‖ / 2 ^ J + (acH K b v : ℝ) := by
    have h1 : ‖(((2 : ℂ) ^ J)⁻¹) * z‖ = ‖z‖ / 2 ^ J := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_two, div_eq_mul_inv]
      ring
    have h2n : (lm.1 : ℕ) ≤ acH K b v := le_of_lt lm.1.isLt
    have h2 : ((lm.1 : ℕ) : ℝ) ≤ (acH K b v : ℝ) := by exact_mod_cast h2n
    calc ‖w‖ = ‖(((2 : ℂ) ^ J)⁻¹) * z + (((lm.1 : ℕ)) : ℂ)‖ := rfl
      _ ≤ ‖(((2 : ℂ) ^ J)⁻¹) * z‖ + ‖(((lm.1 : ℕ)) : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ / 2 ^ J + ((lm.1 : ℕ) : ℝ) := by rw [h1, Complex.norm_natCast]
      _ ≤ ‖z‖ / 2 ^ J + (acH K b v : ℝ) := by linarith
  have hbase1 : (1:ℝ) ≤ Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ)) := by
    have ha : (0:ℝ) ≤ ‖w‖ / (acH K b v : ℝ) := div_nonneg (norm_nonneg w) hHpos.le
    have hb : (1:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have hc : (1:ℝ) ≤ 1 + ‖w‖ / (acH K b v : ℝ) := by linarith
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ)) :=
          mul_le_mul hb hc (by norm_num) (Real.exp_pos 1).le
  have hlog : Real.log ((Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^
        ((acH K b v) * (pD0 r (dK K) σ + 1))) ≤
      ((pD0 r (dK K) σ : ℝ) + 1) *
        ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ)
          + (‖z‖ / 2 ^ J + (acH K b v : ℝ)) / (57 * (r : ℝ) * (dK K : ℝ))) := by
    have hpos1 : (0:ℝ) < 1 + ‖w‖ / (acH K b v : ℝ) := by
      have ha : (0:ℝ) ≤ ‖w‖ / (acH K b v : ℝ) := div_nonneg (norm_nonneg w) hHpos.le
      linarith
    have hb : Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ)) =
        Real.exp (1 + Real.log (1 + ‖w‖ / (acH K b v : ℝ))) := by
      rw [Real.exp_add, Real.exp_log hpos1]
    rw [hb, Real.log_pow, Real.log_exp]
    have hcast : ((↑((acH K b v) * (pD0 r (dK K) σ + 1)) : ℝ)) =
        (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hopt := est14_thetaopt (mu := 57 * (r : ℝ) * (dK K : ℝ)) (h := (acH K b v : ℝ))
      (x := ‖w‖) hmu hHpos (norm_nonneg w)
    have hcomm : (acH K b v : ℝ) *
          (Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ)))
        = (Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ))) *
          (acH K b v : ℝ) := mul_comm _ _
    have hopt' : (acH K b v : ℝ) * (1 + Real.log (1 + ‖w‖ / (acH K b v : ℝ))) ≤
        (Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ)
          + ‖w‖ / (57 * (r : ℝ) * (dK K : ℝ)) := by linarith [hopt]
    have hstep : (acH K b v : ℝ) * (1 + Real.log (1 + ‖w‖ / (acH K b v : ℝ))) ≤
        (Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ)
          + (‖z‖ / 2 ^ J + (acH K b v : ℝ)) / (57 * (r : ℝ) * (dK K : ℝ)) := by
      have h1 : ‖w‖ / (57 * (r : ℝ) * (dK K : ℝ)) ≤
          (‖z‖ / 2 ^ J + (acH K b v : ℝ)) / (57 * (r : ℝ) * (dK K : ℝ)) :=
        div_le_div_of_nonneg_right hw hmu.le
      linarith [hopt']
    calc (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1) *
            (1 + Real.log (1 + ‖w‖ / (acH K b v : ℝ)))
        = ((pD0 r (dK K) σ : ℝ) + 1) *
            ((acH K b v : ℝ) * (1 + Real.log (1 + ‖w‖ / (acH K b v : ℝ)))) := by ring
      _ ≤ ((pD0 r (dK K) σ : ℝ) + 1) *
            ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ)
              + (‖z‖ / 2 ^ J + (acH K b v : ℝ)) / (57 * (r : ℝ) * (dK K : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
  have hnum : ((pD0 r (dK K) σ : ℝ) + 1) *
        ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 2 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ)
          + (‖z‖ / 2 ^ J + (acH K b v : ℝ)) / (57 * (r : ℝ) * (dK K : ℝ))) ≤
      (0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) * acD K σ / (dK K : ℝ) := by
    have h := est14_num_CD (h := acH K b v) H.hr one_le_dK σ hσ
      (‖z‖ / 2 ^ J + (acH K b v : ℝ)) (by positivity)
    simpa only [acS, acD, mul_comm, mul_left_comm, mul_assoc] using h
  have hTheta : ‖Theta w (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖ ≤
      (Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1)) :=
    est_Theta_yu w (acH K b v) ((lm.2.1 : ℕ) + 1) t0 hh1
  have hpow : (Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1))
      ≤ (Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^ ((acH K b v) * (pD0 r (dK K) σ + 1)) :=
    pow_le_pow_right₀ hbase1
      (Nat.mul_le_mul_left (acH K b v) (Nat.succ_le_succ (Nat.lt_succ_iff.mp lm.2.1.isLt)))
  calc ‖Polynomial.aeval w (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))‖
      = ‖Theta w (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖ := rfl
    _ ≤ (Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1)) := hTheta
    _ ≤ (Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^ ((acH K b v) * (pD0 r (dK K) σ + 1)) := hpow
    _ ≤ Real.exp ((0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) *
          acD K σ / (dK K : ℝ)) := Real.le_exp_of_log_le (le_trans hlog hnum)

/-- The coefficient part `φ(p λ)·Π(t)·u(h)^{t₀}` of a summand. -/
lemma est14_coeff_le (H : ACHyp φ α b k c v L α' σ ι p) {t0 : ℕ} {t : Fin (r - 1) → ℕ}
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ)) (htT : ((∑ m, t m : ℕ) : ℝ) ≤ acT K σ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
        (ulcm (acH K b v) : ℂ) ^ t0‖ ≤
      Real.exp (lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
        + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
        + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
  have hlm : ∀ j, (fun i => (lm.2.2 i : ℕ)) j ≤ pDj r (dK K) σ j :=
    fun j => Nat.lt_succ_iff.mp (lm.2.2 j).isLt
  have hpi := est_Pi H (fun i => (lm.2.2 i : ℕ)) hlm t htT
  have hphi := est14_phibound φ p H.hp0 lm
  have hul := est14_ulcm_le H ht0
  have hexp17 : (1.7:ℝ) ^ (pT r (dK K) σ) =
      Real.exp ((pT r (dK K) σ : ℝ) * Real.log 1.7) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 1.7)]
    rw [← Real.exp_nat_mul]
  rw [norm_mul, norm_mul]
  calc ‖φ (p lm)‖ * ‖∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)‖ *
        ‖(ulcm (acH K b v) : ℂ) ^ t0‖
      ≤ Real.exp (lnp φ p)
          * (Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * (1.7:ℝ) ^ (pT r (dK K) σ))
          * Real.exp ((acH K b v : ℝ) * (t0 : ℝ) + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
        exact mul_le_mul (mul_le_mul hphi hpi (norm_nonneg _) (Real.exp_pos _).le) hul
          (norm_nonneg _) (by positivity)
    _ = Real.exp (lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
          + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
          + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
        rw [hexp17, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- The number of summands is at most `exp(0·001 h T)` (BW (11), via `num13_logN`). -/
lemma est14_count_le (H : ACHyp φ α b k c v L α' σ ι p) {t0 : ℕ}
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ)) :
    ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) ≤
      Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
  have hlog := num13_logN H.hr one_le_dK (acH_lower H).1 σ (fun j => sigma_ge H j)
  rw [card_auxIdx]
  refine Real.le_exp_of_log_le ?_
  push_cast
  exact hlog

/-- Numeric facts: `9·2^r S D ≥ 1000` and `log 1000 ≤ 0·001 S D/d`. -/
lemma est14_num_basic (H : ACHyp φ α b k c v L α' σ ι p) :
    1000 ≤ 9 * 2 ^ r * acS K r b v * acD K σ ∧
      Real.log 1000 ≤ 0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hS : (608:ℝ) ≤ acS K r b v :=
    (num_T H.hr one_le_dK (acH_lower H).1 σ hσ).2.2.2
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by linarith
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    calc (4:ℝ) = (2:ℝ)^2 := by norm_num
      _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) H.hr
      _ ≤ (r:ℝ)^r := pow_le_pow_left₀ (by norm_num) hr2 r
  have h32 : (32:ℝ)^3 ≤ (32:ℝ)^(r+1) := by
    have h3 : 3 ≤ r + 1 := Nat.succ_le_succ H.hr
    exact pow_le_pow_right₀ (by norm_num) h3
  have hd : (1:ℝ) ≤ (dK K : ℝ) := by
    exact_mod_cast one_le_dK
  have hl : (1:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h4 : (4:ℝ) ≤ 2 * (r:ℝ) * (dK K : ℝ) := by
      have hdr : (0:ℝ) < (dK K : ℝ) := dK_pos_real
      nlinarith [hdr, hr1]
    linarith [Real.exp_one_lt_three]
  have hD262 : (262144:ℝ) ≤ acD K σ := by
    have h := (num_D_lower H.hr one_le_dK σ hσ).1
    have hA : (2:ℝ) * 4 ≤ 2 * (r:ℝ)^r := mul_le_mul_of_nonneg_left hrr (by norm_num)
    have hB : (2:ℝ) * 4 * 32^3 ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) :=
      mul_le_mul hA h32 (by norm_num) (by positivity)
    have hC : (2:ℝ) * 4 * 32^3 * 1 ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (dK K : ℝ) :=
      mul_le_mul hB hd (by norm_num) (by positivity)
    have hE : (2:ℝ) * 4 * 32^3 * 1 * 1 ≤
        2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (dK K : ℝ) * Real.log (2 * (r:ℝ) * (dK K : ℝ)) :=
      mul_le_mul hC hl (by norm_num) (by positivity)
    exact le_trans (le_trans (by norm_num : (262144:ℝ) ≤ 2 * 4 * 32^3 * 1 * 1) hE) h
  have hh19 : (19:ℝ) ≤ (acH K b v : ℝ) := by
    have h := (acH_lower H).1
    exact_mod_cast h
  have hprod : acS K r b v = 16 * (r:ℝ) * (dK K : ℝ) * (acH K b v : ℝ) := by
    simp only [acS, pS]; push_cast; ring
  constructor
  · have h2r : (4:ℝ) ≤ (2:ℝ)^r := by
      calc (4:ℝ) = (2:ℝ)^2 := by norm_num
        _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) H.hr
    have hSD : (608:ℝ) * 262144 ≤ acS K r b v * acD K σ :=
      mul_le_mul hS hD262 (by norm_num) (by positivity)
    nlinarith [h2r, hSD]
  · have hbig : (1000000:ℝ) ≤ 16 * (r:ℝ) * (acH K b v : ℝ) * acD K σ := by
      have h4 : 16 * 2 * 19 * 262144 ≤ 16 * (r:ℝ) * (acH K b v : ℝ) * acD K σ := by
        have h1 : 16 * 2 ≤ 16 * (r:ℝ) := by linarith
        have h2 : 16 * 2 * 19 ≤ 16 * (r:ℝ) * (acH K b v : ℝ) :=
          mul_le_mul h1 hh19 (by norm_num) (by positivity)
        exact mul_le_mul h2 hD262 (by norm_num) (by positivity)
      linarith
    have hquot : acS K r b v * acD K σ / (dK K : ℝ) =
        16 * (r:ℝ) * (acH K b v : ℝ) * acD K σ := by
      rw [hprod, div_eq_iff (ne_of_gt dK_pos_real)]
      ring
    rw [hquot]
    have h1 : Real.log 1000 ≤ (1000:ℝ) := Real.log_le_self (by norm_num)
    linarith

/-- `Λ ≠ 0` and `‖Λ‖ ≤ 0·001` (BW (10)). -/
lemma est14_lam_small (H : ACHyp φ α b k c v L α' σ ι p) :
    lam φ α b ≠ 0 ∧ ‖lam φ α b‖ ≤ 0.001 := by
  refine ⟨est14_lam_ne_zero H, ?_⟩
  have hkey := (est14_num_basic H).1
  have hlog1000 : Real.log 1000 ≤ 9 * 2 ^ r * acS K r b v * acD K σ :=
    le_trans (Real.log_le_self (by norm_num)) hkey
  refine le_trans (est14_lambda_le H) ?_
  refine (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 0.001)).1 ?_
  have h1 : Real.log (0.001:ℝ) = -Real.log 1000 := by
    rw [show (0.001:ℝ) = (1000:ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h1]
  linarith [hlog1000]

/-- `‖e^{δ_λ} - 1‖ ≤ ‖Λ‖·t·exp(0.001 t)` with `t = ‖z‖ D / 2^J` (BW (14)). -/
lemma est14_expSig_le (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (z : ℂ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖ ≤
      ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) * Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J)) := by
  have hsig := est14_sigbound H J z lm
  have hs := (est14_lam_small H).2
  have hDDnn : (0:ℝ) ≤ acD K σ := by
    have hσpos : ∀ j, 0 < σ j := by
      intro j
      have h := sigma_ge H j
      have h2 : (0:ℝ) < 1 / (dK K : ℝ) := div_pos one_pos dK_pos_real
      linarith
    have hprod : (0:ℝ) ≤ ∏ j, σ j := le_of_lt (Finset.prod_pos (fun j _ => hσpos j))
    have h1 : (0:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
      have hr1 : (1:ℝ) ≤ (r:ℝ) := by
        have h := H.hr
        have h2 : 1 ≤ r := by omega
        exact_mod_cast h2
      have h2 : (1:ℝ) ≤ 2 * (r:ℝ) * (dK K : ℝ) := by
        have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast one_le_dK
        nlinarith [hd1, hr1]
      exact Real.log_nonneg h2
    simp only [acD, pD]
    positivity
  have h1 : ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖ ≤
      ‖estSig φ α b k v L J z lm‖ * Real.exp ‖estSig φ α b k v L J z lm‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (estSig φ α b k v L J z lm) 1
  have h2 : Real.exp ‖estSig φ α b k v L J z lm‖ ≤ Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J)) := by
    apply Real.exp_le_exp.mpr
    refine le_trans hsig ?_
    exact mul_le_mul_of_nonneg_right hs (div_nonneg (mul_nonneg (norm_nonneg z) hDDnn) (by positivity))
  calc ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖
      ≤ ‖estSig φ α b k v L J z lm‖ * Real.exp ‖estSig φ α b k v L J z lm‖ := h1
    _ ≤ ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) * Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J)) := by
        refine mul_le_mul hsig h2 (Real.exp_pos _).le ?_
        positivity


/-- The analytic bound for `log‖f^{(J)}(z) - g^{(J)}(z)‖`: the sum of all the pieces. -/
lemma est14_bound (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K))
    (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (z : ℂ) :
    ‖acf φ α b k L ι v σ p J μ t0 t z - acg φ α b k L ι v σ p J μ t0 t z‖ ≤
      Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
        + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
        + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + (0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) * acD K σ / (dK K : ℝ)
        + ‖z‖ * acD K σ / 2 ^ J
        - 9 * 2 ^ r * acS K r b v * acD K σ
        + 0.001 * (acS K r b v * acD K σ / (dK K : ℝ))
        + 0.002 * (‖z‖ * acD K σ / 2 ^ J)) := by
  classical
  have ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := by
    have h1 : ((t0 : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      have h1n : t0 ≤ t0 + ∑ m, t m := Nat.le_add_right t0 (∑ m, t m)
      exact_mod_cast h1n
    have h2 : (acT K σ) = (pT r (dK K) σ : ℝ) := rfl
    linarith [ht, hTst]
  have htT : ((∑ m, t m : ℕ) : ℝ) ≤ acT K σ := by
    have h1 : ((∑ m, t m : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      have h1n : (∑ m, t m) ≤ t0 + ∑ m, t m := Nat.le_add_left (∑ m, t m) t0
      exact_mod_cast h1n
    linarith [ht, hTst]
  have hDDnn : (0:ℝ) ≤ acD K σ := by
    have hσpos : ∀ j, 0 < σ j := by
      intro j
      have h := sigma_ge H j
      have h2 : (0:ℝ) < 1 / (dK K : ℝ) := div_pos one_pos dK_pos_real
      linarith
    have hprod : (0:ℝ) ≤ ∏ j, σ j := le_of_lt (Finset.prod_pos (fun j _ => hσpos j))
    have h1 : (0:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
      have hr1 : (1:ℝ) ≤ (r:ℝ) := by
        have h := H.hr
        have hω : 1 ≤ r := by omega
        exact_mod_cast hω
      have h2 : (1:ℝ) ≤ 2 * (r:ℝ) * (dK K : ℝ) := by
        have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast one_le_dK
        nlinarith [hd1, hr1]
      exact Real.log_nonneg h2
    simp only [acD, pD]
    positivity
  set A1 : ℝ := lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
      + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
      + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) with hA1
  set A2 : ℝ := (0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) *
      acD K σ / (dK K : ℝ) with hA2
  set A3 : ℝ := ‖z‖ * acD K σ / 2 ^ J with hA3
  have hterm : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      ‖estGT φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t
        (fun j => lamP φ α v L j) z lm‖ ≤ Real.exp (A1 + A2 + A3) := by
    intro lm
    have h1 : ‖φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
        (ulcm (acH K b v) : ℂ) ^ t0‖ ≤ Real.exp A1 := by
      rw [hA1]; exact est14_coeff_le H ht0 htT lm
    have h2 : ‖Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
        (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))‖ ≤ Real.exp A2 := by
      rw [hA2]; exact est14_aeval_le H J t0 z ht0 lm
    have h3 : ‖estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))‖ ≤ Real.exp A3 := by
      rw [hA3]; exact est14_torusbound H J z lm
    have hsplit : estGT φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t
          (fun j => lamP φ α v L j) z lm =
        (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
            (ulcm (acH K b v) : ℂ) ^ t0) *
          Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
            (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))) *
          estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ)) := rfl
    rw [hsplit, norm_mul, norm_mul]
    refine le_trans (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le) h3
      (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    simp only [← Real.exp_add]
  have hsigeq : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖ ≤
        ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) *
          Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J)) := fun lm => est14_expSig_le H J z lm
  have hnn : (0:ℝ) ≤ ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) *
      Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J)) := by
    refine mul_nonneg (mul_nonneg (norm_nonneg _) ?_) (Real.exp_pos _).le
    exact div_nonneg (mul_nonneg (norm_nonneg _) hDDnn) (by positivity)
  have hsum : ‖acf φ α b k L ι v σ p J μ t0 t z - acg φ α b k L ι v σ p J μ t0 t z‖ ≤
      ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) *
        Real.exp (A1 + A2 + A3) *
        (‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) *
          Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J))) := by
    rw [acf_sub_acg_eq_sum]
    refine le_trans (norm_sum_le _ _) ?_
    have hpoint : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        ‖(if estCond J μ lm then
            estCoeff φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t z lm *
              estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ)) *
              (Complex.exp (estSig φ α b k v L J z lm) - 1)
          else 0)‖ ≤ Real.exp (A1 + A2 + A3) *
          (‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) *
            Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J))) := by
      intro lm
      by_cases hc : estCond J μ lm
      · rw [if_pos hc]
        have hsplit : estCoeff φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t z lm *
              estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ)) *
              (Complex.exp (estSig φ α b k v L J z lm) - 1) =
            estGT φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J t0 t
              (fun j => lamP φ α v L j) z lm *
              (Complex.exp (estSig φ α b k v L J z lm) - 1) := rfl
        rw [hsplit, norm_mul]
        exact mul_le_mul (hterm lm) (hsigeq lm) (norm_nonneg _) (Real.exp_pos _).le
      · rw [if_neg hc, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le hnn
    refine le_trans (Finset.sum_le_sum (fun lm _ => hpoint lm)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hNle : ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) ≤
      Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := est14_count_le H ht0
  have hLamle : ‖lam φ α b‖ ≤ Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ)) :=
    est14_lambda_le H
  have hlog1000 : Real.log 1000 ≤ 0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) :=
    (est14_num_basic H).2
  have htle : ‖z‖ * acD K σ / 2 ^ J ≤
      Real.exp (0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) + 0.001 * (‖z‖ * acD K σ / 2 ^ J)) :=
    est14_log_bound (div_nonneg (mul_nonneg (norm_nonneg z) hDDnn) (by positivity)) hlog1000
  calc ‖acf φ α b k L ι v σ p J μ t0 t z - acg φ α b k L ι v σ p J μ t0 t z‖
      ≤ ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) *
          Real.exp (A1 + A2 + A3) *
          (‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) *
            Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J))) := hsum
    _ ≤ Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) * Real.exp (A1 + A2 + A3) *
          (Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ)) *
            Real.exp (0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) +
              0.001 * (‖z‖ * acD K σ / 2 ^ J)) *
            Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J))) := by
        refine mul_le_mul (mul_le_mul hNle (le_refl _) (Real.exp_pos _).le (Real.exp_pos _).le) ?_
          hnn (by positivity)
        refine mul_le_mul (mul_le_mul hLamle htle (by positivity) (by positivity)) (le_refl _)
          (Real.exp_pos _).le (by positivity)
    _ = Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) + (A1 + A2 + A3)
          + (-(9 * 2 ^ r * acS K r b v * acD K σ))
          + (0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) + 0.001 * (‖z‖ * acD K σ / 2 ^ J))
          + 0.001 * (‖z‖ * acD K σ / 2 ^ J)) := by
        simp only [← Real.exp_add]
        exact congrArg Real.exp (by ring)
    _ ≤ Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
        + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
        + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + (0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) * acD K σ / (dK K : ℝ)
        + ‖z‖ * acD K σ / 2 ^ J
        - 9 * 2 ^ r * acS K r b v * acD K σ
        + 0.001 * (acS K r b v * acD K σ / (dK K : ℝ))
        + 0.002 * (‖z‖ * acD K σ / 2 ^ J)) := by
        apply Real.exp_le_exp.mpr
        rw [hA1, hA2, hA3]
        first | (exact le_of_eq rfl) | (exact le_of_eq (by ring)) | ring_nf | linarith

/-- **BW (14) at level `J`.** -/
theorem est14 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (z : ℂ) :
    ‖acf φ α b k L ι v σ p J μ t0 t z - acg φ α b k L ι v σ p J μ t0 t z‖ ≤
      Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
        (0.205 * (1 / (dK K : ℝ)) + 1.01 * (‖z‖ / 2 ^ J) / acS K r b v - 9 * 2 ^ r) * acS K r b v * acD K σ) := by
  refine le_trans (est14_bound H J hJ μ Tst hTst t0 t ht z) ?_
  apply Real.exp_le_exp.mpr
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hh19n : 19 ≤ acH K b v := (acH_lower H).1
  have hh19 : (0:ℝ) ≤ (acH K b v : ℝ) := by
    have h : 0 ≤ acH K b v := le_trans (by norm_num : (0:ℕ) ≤ 19) hh19n
    exact_mod_cast h
  have ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := by
    have h1 : ((t0 : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      have h1n : t0 ≤ t0 + ∑ m, t m := Nat.le_add_right t0 (∑ m, t m)
      exact_mod_cast h1n
    linarith [ht, hTst, h1, (rfl : (acT K σ) = (pT r (dK K) σ : ℝ))]
  have hlog17 : Real.log 1.7 ≤ 0.028 * (acH K b v : ℝ) := by
    have h1 := num13_log_17_lt
    have h19 : (19:ℝ) ≤ (acH K b v : ℝ) := by exact_mod_cast hh19n
    linarith
  have hnumT3 : (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) ≤
      0.735 * acS K r b v * acD K σ := (num_T H.hr one_le_dK hh19n σ hσ).2.2.1
  have hd : (0:ℝ) < (dK K : ℝ) := dK_pos_real
  have hσpos : ∀ j, 0 < σ j := by
    intro j
    have h := hσ j
    have h2 : (0:ℝ) < 1 / (dK K : ℝ) := div_pos one_pos dK_pos_real
    linarith
  have hDDpos : (0:ℝ) < acD K σ := by
    have hprod : (0:ℝ) < ∏ j, σ j := Finset.prod_pos (fun j _ => hσpos j)
    have hlog : (0:ℝ) < Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
      rw [Real.log_pos_iff (by positivity)]
      have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
      have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast one_le_dK
      nlinarith [hd1, hr2]
    have h2 : (0:ℝ) < 2 := by norm_num
    have hr0 : (0:ℝ) < (r:ℝ) := by
      have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
      linarith
    have hrr : (0:ℝ) < (r:ℝ)^r := by positivity
    have h32 : (0:ℝ) < (32 * (dK K : ℝ))^(r+1) := by positivity
    simp only [acD, pD]
    exact mul_pos (mul_pos (mul_pos (mul_pos h2 hrr) h32) hlog) hprod
  have hSpos : (0:ℝ) < acS K r b v := by
    have h1 : 0 < acH K b v := lt_of_lt_of_le (by norm_num : (0:ℕ) < 19) hh19n
    have hr0 : 0 < r := by
      have h := H.hr; omega
    have hd0 : 0 < dK K := lt_of_lt_of_le Nat.zero_lt_one one_le_dK
    have h2 : 0 < 16 * r * dK K * acH K b v := by positivity
    rw [acS, pS]
    exact_mod_cast h2
  have hPhT : (acH K b v : ℝ) * (((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ)) ≤ (acH K b v : ℝ) * Tst := by
    have ht' : ((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ) ≤ Tst := by
      have h1 := ht
      rw [show ((t0 + ∑ m, t m : ℕ) : ℝ) = (t0 : ℝ) + ((∑ m, t m : ℕ) : ℝ) from by push_cast; ring] at h1
      linarith
    exact mul_le_mul_of_nonneg_left ht' hh19
  have hhP : (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) ≤
      0.735 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
    have heq : 0.735 * (acS K r b v * acD K σ / (dK K : ℝ)) =
        0.735 * (acS K r b v * acD K σ) / (dK K : ℝ) := by ring
    rw [heq, le_div_iff₀ hd]
    linarith [hnumT3]
  have hp17 : (pT r (dK K) σ : ℝ) * Real.log 1.7 ≤
      0.02058 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
    have hP0 : (0:ℝ) ≤ (pT r (dK K) σ : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hlog17 hP0
    have h3 := mul_le_mul_of_nonneg_left hhP (by norm_num : (0:ℝ) ≤ 0.028)
    linarith [h2, h3]
  have h01 : 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) ≤
      0.0735 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
    have h3 := mul_le_mul_of_nonneg_left hhP (by norm_num : (0:ℝ) ≤ 0.1)
    linarith [h3]
  have h001 : 0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) ≤
      0.000735 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
    have h3 := mul_le_mul_of_nonneg_left hhP (by norm_num : (0:ℝ) ≤ 0.001)
    linarith [h3]
  have hS_eq : acS K r b v = 16 * (r:ℝ) * (dK K : ℝ) * (acH K b v : ℝ) := by
    simp only [acS, pS]; push_cast; ring
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
  have h007h : 0.007 * (acH K b v : ℝ) * (acD K σ / (dK K : ℝ)) ≤
      0.001185 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
    have hdinv : (dK K : ℝ) * ((dK K : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hd)
    have hDD0 : (0:ℝ) ≤ acD K σ := le_of_lt hDDpos
    have hdinv0 : (0:ℝ) ≤ ((dK K : ℝ))⁻¹ := (inv_pos.mpr hd).le
    have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast one_le_dK
    rw [div_eq_mul_inv, div_eq_mul_inv, hS_eq]
    have hfac : 0.001185 * (16 * (r:ℝ) * (dK K : ℝ) * (acH K b v : ℝ) * acD K σ * ((dK K : ℝ))⁻¹)
        = 0.001185 * (16 * (r:ℝ) * (dK K : ℝ)) *
          ((acH K b v : ℝ) * (acD K σ * ((dK K : ℝ))⁻¹)) := by ring
    have hfac2 : 0.007 * (acH K b v : ℝ) * (acD K σ * ((dK K : ℝ))⁻¹)
        = 0.007 * ((acH K b v : ℝ) * (acD K σ * ((dK K : ℝ))⁻¹)) := by ring
    rw [hfac, hfac2]
    have hmono : (0:ℝ) ≤ (acH K b v : ℝ) * (acD K σ * ((dK K : ℝ))⁻¹) :=
      mul_nonneg hh19 (mul_nonneg hDD0 hdinv0)
    have hc : (0.007:ℝ) ≤ 0.001185 * (16 * (r:ℝ) * (dK K : ℝ)) := by nlinarith [hr2, hd1]
    nlinarith [hmono, hc]
  have hQ : (‖z‖ / 2 ^ J) * (acD K σ / (dK K : ℝ)) ≤ (‖z‖ / 2 ^ J) * acD K σ := by
    have hZ0 : (0:ℝ) ≤ ‖z‖ / 2 ^ J := div_nonneg (norm_nonneg z) (by positivity)
    rw [← mul_div_assoc]
    exact div_le_self (mul_nonneg hZ0 hDDpos.le) (by exact_mod_cast one_le_dK)
  have hZ0 : (0:ℝ) ≤ (‖z‖ / 2 ^ J) * acD K σ :=
    mul_nonneg (div_nonneg (norm_nonneg z) (by positivity)) hDDpos.le
  have hTsum : ((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ) ≤ Tst := by
    have h2 : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst := ht
    have h3 : ((t0 + ∑ m, t m : ℕ) : ℝ) = ((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ) := by push_cast; ring
    rwa [h3] at h2
  have hmain := est14_arith (SD := acS K r b v * acD K σ / (dK K : ℝ))
    (v := acD K σ / (dK K : ℝ))
    (Q := (‖z‖ / 2 ^ J) * (acD K σ / (dK K : ℝ)))
    (u := (‖z‖ / 2 ^ J) * acD K σ)
    (T' := ((∑ m, t m : ℕ) : ℝ)) (t0 := (t0 : ℝ)) (Tst := Tst)
    (P := (pT r (dK K) σ : ℝ)) (L := Real.log 1.7) (h := (acH K b v : ℝ))
    hh19 hZ0 hQ hTsum hp17 h01 h001 h007h
  have hexpand : (0.205 * (1 / (dK K : ℝ)) + 1.01 * (‖z‖ / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
        acS K r b v * acD K σ
      = 0.205 * (acS K r b v * acD K σ / (dK K : ℝ)) + 1.01 * ((‖z‖ / 2 ^ J) * acD K σ)
        - 9 * 2 ^ r * acS K r b v * acD K σ := by
    have hSne : acS K r b v ≠ 0 := ne_of_gt hSpos
    have hdne : (dK K : ℝ) ≠ 0 := ne_of_gt hd
    field_simp
  have hexpA : (0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) * acD K σ / (dK K : ℝ)
      = 0.108 * (acS K r b v * acD K σ / (dK K : ℝ))
        + 0.007 * (‖z‖ / 2 ^ J) * (acD K σ / (dK K : ℝ))
        + 0.007 * (acH K b v : ℝ) * (acD K σ / (dK K : ℝ)) := by ring
  have hZ2 : ‖z‖ * acD K σ / 2 ^ J = (‖z‖ / 2 ^ J) * acD K σ := by ring
  rw [hexpand, hexpA, hZ2]
  linarith [hmain]

end Bounds

end Work.BW

end
