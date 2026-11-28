/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic007
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.derVec_mem_span_iota -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `derVec_mem_span_iota`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- BW §10/§16: every `∂*_j` is a ℚ-combination of the `r−1` chosen `∂*_{ι m}`: all rows `derVec b k L j` are orthogonal to the rational `B` with `b = Σ B_i L_i` (`BH`), so they span at most `r−1` dimensions, and `IotaOK` gives `r−1` independent ones. -/
theorem derVec_mem_span_iota {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    (hBH : BH φ α b v c r L α' σ) (hι : IotaOK b k L ι) (hr : 2 ≤ r) (j : Fin n) :
    (fun i => (derVec b k L j i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun m i => (derVec b k L (ι m) i : ℚ)) := by
  classical
  -- `BH` gives `b` in the ℚ-span of the rows of `L`; write `b = ∑ i B i • L i`.
  obtain ⟨-, hbmem, -⟩ := hBH
  obtain ⟨-, hιindep⟩ := hι
  obtain ⟨B, hcol⟩ : ∃ B : Fin r → ℚ, ∀ j : Fin n, ∑ i, B i * (L i j : ℚ) = (b j : ℚ) := by
    obtain ⟨B, hB⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hbmem
    refine ⟨B, fun j => ?_⟩
    have h := congrFun hB j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  -- Every `derVec b k L j` is orthogonal to `B`.
  have horth : ∀ j : Fin n, ∑ i, B i * (derVec b k L j i : ℚ) = 0 := by
    intro j
    have hj := hcol j
    have hk := hcol k
    have h1 : ∑ i, B i * (derVec b k L j i : ℚ)
        = (b k : ℚ) * (∑ i, B i * (L i j : ℚ)) - (b j : ℚ) * (∑ i, B i * (L i k : ℚ)) := by
      rw [show (∑ i, B i * (derVec b k L j i : ℚ))
          = ∑ i, ((b k : ℚ) * (B i * (L i j : ℚ)) - (b j : ℚ) * (B i * (L i k : ℚ))) from by
        apply Finset.sum_congr rfl; intro i _
        simp only [derVec]; push_cast; ring]
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [h1, hj, hk]; ring
  by_cases hB0 : B = 0
  · -- degenerate case: `b = 0`, so every `derVec` vanishes
    have hb0 : ∀ j : Fin n, b j = 0 := by
      intro j
      have h := hcol j
      rw [hB0] at h
      simp at h
      exact_mod_cast h.symm
    have hdv : (fun i => (derVec b k L j i : ℚ)) = 0 := by
      funext i
      simp [derVec, hb0 k, hb0 j]
    rw [hdv]
    exact Submodule.zero_mem _
  · -- otherwise the functional `x ↦ ∑ i B i * x i` is nonzero, so its kernel has dimension `r-1`
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hB0
    let f : (Fin r → ℚ) →ₗ[ℚ] ℚ := ∑ i, B i • (LinearMap.proj i : (Fin r → ℚ) →ₗ[ℚ] ℚ)
    have hf_apply : ∀ x : Fin r → ℚ, f x = ∑ i, B i * x i := by
      intro x
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    have hf_ne : f ≠ 0 := by
      intro hf
      have h1 : f (Pi.single i₀ 1) = 0 := by rw [hf]; rfl
      rw [hf_apply] at h1
      rw [Finset.sum_eq_single i₀] at h1
      · refine hi₀ ?_
        simpa using h1
      · intro i _ hi; rw [Pi.single_eq_of_ne hi]; ring
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hker_dim : Module.finrank ℚ (LinearMap.ker f) = r - 1 := by
      have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f) hf_ne
      rw [Module.finrank_fin_fun] at h2
      omega
    set W : Submodule ℚ (Fin r → ℚ) :=
      Submodule.span ℚ (Set.range fun m : Fin (r - 1) => fun i => (derVec b k L (ι m) i : ℚ)) with hW
    have hW_dim : Module.finrank ℚ W = r - 1 := by
      have h3 : Module.finrank ℚ W = Fintype.card (Fin (r - 1)) := finrank_span_eq_card hιindep
      rw [h3, Fintype.card_fin]
    have hle : W ≤ LinearMap.ker f := by
      rw [hW, Submodule.span_le]
      rintro x ⟨m, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      rw [hf_apply]
      exact horth (ι m)
    have hWeq : W = LinearMap.ker f :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hker_dim, hW_dim])
    have hjmem : (fun i => (derVec b k L j i : ℚ)) ∈ W := by
      rw [hWeq, LinearMap.mem_ker, hf_apply]
      exact horth j
    exact hjmem

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_fin_box_eq_sum_piFinset -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Sums over the box `{t' : Fin q → Fin (N+1) // ∀ m, t' m ≤ t m}` of `Fin (N+1)`-valued
functions can be computed as sums over the corresponding box `Fintype.piFinset (fun m => range (t m + 1))`
of `ℕ`-valued functions, when every `t m ≤ N`.  (The map `t' ↦ (fun m => (t' m : ℕ))` is a bijection
between the two boxes.) -/
theorem sum_fin_box_eq_sum_piFinset {q : ℕ} {M : Type*} [AddCommMonoid M]
    (t : Fin q → ℕ) (N : ℕ) (hN : ∀ m, t m ≤ N) (g : (Fin q → ℕ) → M) :
    (∑ t' ∈ (Finset.univ : Finset (Fin q → Fin (N + 1))).filter
        (fun t' => ∀ m, (t' m : ℕ) ≤ t m), g (fun m => (t' m : ℕ)))
      = ∑ n ∈ Fintype.piFinset (fun m : Fin q => Finset.range (t m + 1)), g n := by
  classical
  refine Finset.sum_bij (fun t' _ => fun m => (t' m : ℕ)) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : ∀ m, (a m : ℕ) ≤ t m := (Finset.mem_filter.mp ha).2
    rw [Fintype.mem_piFinset]
    intro m
    simp only [Finset.mem_range]
    have := ha' m
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    funext m
    apply Fin.ext
    have := congrFun h m
    simpa using this
  · intro b hb
    have hb' : ∀ m, b m ∈ Finset.range (t m + 1) := Fintype.mem_piFinset.mp hb
    refine ⟨fun m => ⟨b m, ?_⟩, ?_, ?_⟩
    · have := hb' m
      simp only [Finset.mem_range] at this
      have := hN m
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro m
      have := hb' m
      simp only [Finset.mem_range] at this
      omega
    · funext m
      simp
  · intro a ha
    rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.X_succ_mul_pderiv_prod_X_succ_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Logarithmic derivative identity for the torus monomial `∏_j Y_j^{μ_j}`, where `Y_j = X_{j+1}`:
differentiating in `Y_i` and multiplying back by `Y_i` multiplies the monomial by `μ_i`. -/
theorem X_succ_mul_pderiv_prod_X_succ_pow {r : ℕ} (i : Fin r) (μ : Fin r → ℕ) :
    MvPolynomial.X i.succ * (MvPolynomial.pderiv i.succ)
        (∏ j : Fin r, MvPolynomial.X j.succ ^ (μ j))
      = MvPolynomial.C ((μ i : ℕ) : ℂ) * ∏ j : Fin r, MvPolynomial.X j.succ ^ (μ j) := by
  classical
  -- Write the monomial `∏_j X_{j+1}^{μ_j}` as a single monomial, with exponent vector
  -- `F = ∑_j μ_j · e_{j+1}`.
  set F : Fin (r + 1) →₀ ℕ := ∑ j : Fin r, Finsupp.single j.succ (μ j) with hF
  have hP : (∏ j : Fin r, (MvPolynomial.X j.succ : MvPolynomial (Fin (r + 1)) ℂ) ^ (μ j))
      = MvPolynomial.monomial F (1 : ℂ) := by
    simp_rw [MvPolynomial.X_pow_eq_monomial]
    rw [← MvPolynomial.monomial_sum_one Finset.univ
      (fun j : Fin r => Finsupp.single j.succ (μ j))]
  -- The exponent of `X_{i+1}` in `F` is exactly `μ i`.
  have hFi : F i.succ = μ i := by
    rw [hF, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Fin.succ_inj, hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hP, MvPolynomial.X_mul_pderiv_monomial, hFi]
  rw [MvPolynomial.C_mul', Nat.cast_smul_eq_nsmul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.pderiv_succ_aeval_Y0 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A polynomial in `Y₀` alone (here `q(Y₀ + c)` with `q ∈ ℚ[X]`) is killed by `∂/∂Y_i` for
`i ≠ 0`, i.e. by `pderiv i.succ` for `i : Fin r`. -/
theorem pderiv_succ_aeval_Y0 {r : ℕ} (i : Fin r) (c : ℂ) (q : Polynomial ℚ) :
    (MvPolynomial.pderiv i.succ)
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) q) = 0 := by
  -- `∂/∂Y_i` kills `Y₀ + c`, since `i.succ ≠ 0`.
  have hX : MvPolynomial.pderiv i.succ (MvPolynomial.X 0 + MvPolynomial.C c) = 0 := by
    rw [map_add, MvPolynomial.pderiv_C, add_zero]
    exact MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i).symm
  -- `q(Y₀ + c)` is a sum of terms `C a * (Y₀ + c)^n`; differentiate termwise.
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.aeval_add, map_add, hp, hq, add_zero]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_apply, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_pow, hX]
      simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.pderiv0_pow_aeval_Y0 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Over `ℂ`: iterating `∂/∂Y₀` on the value of a polynomial in `Y₀ + c` gives the value of the
`k`-th iterated (ordinary) derivative, and `derivative^[k] = k! • hasseDeriv k`. -/
theorem pderiv0_iterate_aeval_Y0_aux {r : ℕ} (c : ℂ) (p : Polynomial ℂ) (k : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) p)
      = (k.factorial : ℂ) •
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) (Polynomial.hasseDeriv k p) := by
  -- Chain rule: `∂/∂Y₀` on `p(Y₀ + c)` is `p'(Y₀ + c)`, since `∂/∂Y₀ (Y₀ + c) = 1`.
  have key : ∀ f : Polynomial ℂ,
      MvPolynomial.pderiv (0 : Fin (r + 1))
          (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) f)
        = Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) (Polynomial.derivative f) := by
    intro f
    rw [Derivation.comp_aeval_eq]
    simp
  -- Iterating the chain rule.
  have hiter : ∀ k : ℕ,
      (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
          (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) p)
        = Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) ((Polynomial.derivative)^[k] p) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, key, Function.iterate_succ_apply']
  rw [hiter k]
  -- `derivative^[k] = k! • hasseDeriv k`.
  rw [show (Polynomial.derivative)^[k] p = (k.factorial : ℂ) • Polynomial.hasseDeriv k p from by
    rw [← congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) k) p]
    simp only [LinearMap.smul_apply]
    simp [Algebra.smul_def]]
  simp

/-- Iterated `∂/∂Y₀` on a polynomial in `Y₀` alone equals `k!` times the `k`-th Hasse derivative,
evaluated at `Y₀ + c`. -/
theorem pderiv0_pow_aeval_Y0 {r : ℕ} (c : ℂ) (q : Polynomial ℚ) (k : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) q)
      = (k.factorial : ℂ) •
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c) (Polynomial.hasseDeriv k q) := by
  have hφ : (algebraMap ℂ (MvPolynomial (Fin (r + 1)) ℂ)).comp (algebraMap ℚ ℂ)
      = algebraMap ℚ (MvPolynomial (Fin (r + 1)) ℂ) := by
    ext x; simp
  -- Reinterpret the `ℚ`-coefficient data as `ℂ`-coefficient data.
  have hq := Polynomial.aeval_eq_aeval_map (R := ℚ) (S := MvPolynomial (Fin (r + 1)) ℂ)
      (T := ℂ) hφ q (MvPolynomial.X (0 : Fin (r + 1)) + MvPolynomial.C c)
  have hh := Polynomial.aeval_eq_aeval_map (R := ℚ) (S := MvPolynomial (Fin (r + 1)) ℂ)
      (T := ℂ) hφ (Polynomial.hasseDeriv k q)
      (MvPolynomial.X (0 : Fin (r + 1)) + MvPolynomial.C c)
  rw [hq, hh, ← Polynomial.hasseDeriv_map (algebraMap ℚ ℂ) k q]
  exact pderiv0_iterate_aeval_Y0_aux c (q.map (algebraMap ℚ ℂ)) k

end Work.BW

end

/- SOURCE: Submission.Work.BW.Delta_sum_shift -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Abel summation (summation by parts) in the form used for the Baker–Wüstholz
Delta-function computation: with `a j = (j+1) * b j` and `b (k+1) = 0`, the
weighted telescoping sum equals the "shifted" sum. -/
theorem Delta_sum_shift {R : Type*} [CommRing R] (b : ℕ → R) (k : ℕ) (hb : b (k+1) = 0)
    (P : ℕ → R) :
    ∑ j ∈ Finset.range (k+1), b j * ((((j+1 : ℕ)) : R) * (P (j+1) - P j))
      = ∑ m ∈ Finset.range (k+2), (((m : R)) * b (m-1) - ((((m+1 : ℕ)) : R)) * b m) * P m := by
  have hL : ∑ j ∈ Finset.range (k+1), b j * ((((j+1 : ℕ)) : R) * (P (j+1) - P j))
      = (∑ j ∈ Finset.range (k+1), ((((j+1 : ℕ)) : R)) * b j * P (j+1))
        - (∑ j ∈ Finset.range (k+1), ((((j+1 : ℕ)) : R)) * b j * P j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hA : (∑ j ∈ Finset.range (k+1), ((((j+1 : ℕ)) : R)) * b j * P (j+1))
      = (∑ m ∈ Finset.range (k+2), ((m : R)) * b (m-1) * P m) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
  have hB : (∑ j ∈ Finset.range (k+1), ((((j+1 : ℕ)) : R)) * b j * P j)
      = (∑ m ∈ Finset.range (k+2), ((((m+1 : ℕ)) : R)) * b m * P m) := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [hb, mul_zero, zero_mul, add_zero]
  rw [hL, hA, hB, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.Delta_pow_expansion -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-! ### The binomial/`Delta` basis of the polynomials of degree `≤ k`

Recall `deltaPoly j = (j!)⁻¹ • ∏_{i<j} (X + (i+1))`, so that evaluating at `z` gives
`Delta z j = Δ(z;j) = binom(z+j, j)`.  The `Delta (·;j)` for `j = 0, …, k` form a
triangular (hence spanning) basis of the polynomials of degree `≤ k`.

The key structural identity is
  `(X + (j+1)) • deltaPoly j = (j+1) • deltaPoly (j+1)`,
equivalently `z · Delta z j = (j+1) · (Delta z (j+1) - Delta z j)`,
which is exactly the recurrence that lets one reduce `z^{k+1}` to `z^k · z`. -/

/-- `(X + (j+1)) * deltaPoly j = (j+1) • deltaPoly (j+1)`; the product form of the recurrence
`(z+j+1)·Δ(z;j) = (j+1)·Δ(z;j+1)`. -/
lemma deltaPoly_succ_mul (j : ℕ) :
    (Polynomial.X + Polynomial.C ((j+1 : ℕ) : ℚ)) * deltaPoly j
      = ((j+1 : ℕ) : ℚ) • deltaPoly (j+1) := by
  rw [deltaPoly, deltaPoly, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  rw [mul_smul_comm, smul_smul]
  rw [show (((j+1:ℕ):ℚ) * ((((j+1:ℕ):ℚ) * (j.factorial:ℚ)))⁻¹) = ((j.factorial:ℚ))⁻¹ from by
        field_simp]
  rw [mul_comm (X + C (((j+1:ℕ):ℚ))) (∏ x ∈ Finset.range j, (X + C (((x:ℕ):ℚ) + 1)))]
  simp

/-- Evaluated form of `deltaPoly_succ_mul`: `(z + (j+1))·Δ(z;j) = (j+1)·Δ(z;j+1)`. -/
lemma Delta_rel (z : ℂ) (j : ℕ) :
    (z + ((j+1:ℕ):ℂ)) * Delta z j = ((j+1:ℕ):ℂ) * Delta z (j+1) := by
  have h : (Polynomial.X + Polynomial.C ((j+1:ℕ):ℚ)) * deltaPoly j
      = Polynomial.C ((j+1:ℕ):ℚ) * deltaPoly (j+1) := by
    rw [← Polynomial.smul_eq_C_mul]; exact deltaPoly_succ_mul j
  have h2 := congrArg (Polynomial.aeval z) h
  simp only [Polynomial.aeval_mul, Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C] at h2
  simpa [Delta] using h2

/-- The recurrence driving the expansion: `z · Δ(z;j) = (j+1)·(Δ(z;j+1) - Δ(z;j))`. -/
lemma Delta_mul_self (z : ℂ) (j : ℕ) :
    z * Delta z j = ((j+1:ℕ):ℂ) * (Delta z (j+1) - Delta z j) := by
  have h := Delta_rel z j
  linear_combination h

/-- For every `k`, `z^k` is a finite ℂ-linear combination of the polynomials `Δ(z;j) = deltaPoly j`
evaluated at `z`, for `j ≤ k`.  (The `Delta z j` form the "binomial basis" `binom(z+j,j)` of the
polynomials of degree `≤ k`.) -/
theorem Delta_pow_expansion (k : ℕ) :
    ∃ b : ℕ → ℂ, (∀ j, k < j → b j = 0) ∧
      ∀ z : ℂ, z ^ k = ∑ j ∈ Finset.range (k + 1), b j * Delta z j := by
  induction k with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_⟩
    · intro j hj; simp only []; exact if_neg (Nat.ne_of_gt hj)
    · intro z; simp [Delta, deltaPoly]
  | succ k ih =>
    obtain ⟨b, hbsupp, hbval⟩ := ih
    refine ⟨fun m => (m : ℂ) * b (m - 1) - (((m+1 : ℕ)) : ℂ) * b m, ?_, ?_⟩
    · intro m hm
      have hm1 : k < m := by omega
      have hm2 : k < m - 1 := by omega
      simp only []
      rw [hbsupp m hm1, hbsupp (m-1) hm2]
      ring
    · intro z
      rw [pow_succ', hbval z, Finset.mul_sum]
      rw [show (∑ j ∈ Finset.range (k+1), z * (b j * Delta z j))
            = ∑ j ∈ Finset.range (k+1),
                b j * ((((j+1 : ℕ)) : ℂ) * (Delta z (j+1) - Delta z j)) from ?_]
      · exact Delta_sum_shift b k (hbsupp (k+1) (by omega)) (fun m => Delta z m)
      · apply Finset.sum_congr rfl
        intro j hj
        calc z * (b j * Delta z j) = b j * (z * Delta z j) := by ring
          _ = b j * ((((j+1:ℕ)) : ℂ) * (Delta z (j+1) - Delta z j)) := by rw [Delta_mul_self]

end Work.BW

end

/- SOURCE: Submission.Work.BW.applyDer_Qpoly_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# BW §16 differential Lemma 6, span form

We show that `∂₀^{t₀} ∏_m ∂*_m^{t_m}` applied to the auxiliary polynomial `Q(·;0)` is a finite
ℂ-linear combination of the twists `Q(· ; t₀, t')` with `∑_m t'_m ≤ ∑_m t_m`.

The proof is a direct computation with the explicit shape of `Qpoly`:

* `Qpoly p 0 0 = ∑_λ φ(p_λ) • B_λ` where `B_λ = A_λ^{(0)}·∏_j Y_j^{λ_j}` and `A_λ^{(t₀)}` is the
  scalar `Y₀`-polynomial `(Θ(·; h, λ₀+1, t₀))`;
* each `eulerDer (c_m)` acts on `B_λ` by multiplication with `γ_m(λ) = ∑_i c_m i λ_i`, since the
  `eulerDer` are Euler derivations in the torus variables `Y_1,…,Y_r` and are blind to `Y₀`;
* `(pderiv 0)^{t₀}` acts on the `Y₀`-part by `t₀!·hasseDeriv t₀`, and kills the monomial part;
* the resulting coefficients `∏_m γ_m(λ)^{t_m}·t₀!` are rewritten as a ℂ-linear combination of
  products `∏_m Δ(γ_m(λ); t'_m)` (binomial-basis expansion of `z^k`, `Δ(z;j) = binom(z+j,j)`),
  which is exactly the coefficient of `Qpoly p t₀ t'`.
-/

namespace Work.BW

/-! ## The monomial and `Y₀`-parts of `Qpoly` -/

/-- The torus monomial `∏_{j} Y_j^{μ_j}`, with `Y_j = X (j+1)`. -/
noncomputable def ymon {r : ℕ} (μ : Fin r → ℕ) : MvPolynomial (Fin (r + 1)) ℂ :=
  ∏ j : Fin r, MvPolynomial.X j.succ ^ (μ j)

/-- The `Y₀`-part of a summand of `Qpoly`: the value at `Y₀ + c₀` of the ``d``-th power of
`deltaPoly h`, differentiated `t₀` times in the Hasse sense. -/
noncomputable def y0part {r : ℕ} (h : ℕ) (c₀ : ℂ) (d : ℕ) (t0 : ℕ) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.C c₀)
    (Polynomial.hasseDeriv t0 (deltaPoly h ^ d))

/-- `γ(μ) = ∑_i c_i μ_i`, the factor by which the Euler derivation `eulerDer c` scales the torus
monomial `∏_j Y_j^{μ_j}`. -/
noncomputable def gammaOf {r : ℕ} (c : Fin r → ℚ) (μ : Fin r → ℕ) : ℂ :=
  ∑ i, (c i : ℂ) * (μ i : ℂ)

/-- The `λ`-summand of `Qpoly`: the `Y₀`-part times the torus monomial, as a bare polynomial. -/
noncomputable def Qbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ)
    (lm : AuxIdx r h D0 Dj) (t0 : ℕ) : MvPolynomial (Fin (r + 1)) ℂ :=
  y0part h ((lm.1 : ℕ) : ℂ) ((lm.2.1 : ℕ) + 1) t0 * ymon (fun j => (lm.2.2 j : ℕ))

/-- `Qpoly` is a ℂ-linear combination of the `Qbase h D0 Dj lm t0`. -/
lemma Qpoly_eq_sum_Qbase {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    Qpoly φ b k L ι α' h D0 Dj p t0 t
      = ∑ lm : AuxIdx r h D0 Dj,
          (φ (p lm) *
              (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
              (ulcm h : ℂ) ^ t0) • Qbase h D0 Dj lm t0 := by
  simp only [Qpoly, Qbase, ymon, y0part, MvPolynomial.C_mul']
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [smul_mul_assoc]

/-! ## Small facts about `Delta`, `ulcm` and `gam` -/

lemma bwDuplicate399_Delta_zero (z : ℂ) : Delta z 0 = 1 := by
  simp [Delta, deltaPoly]

lemma bwDuplicate399_ulcm_ne_zero (k : ℕ) : ulcm k ≠ 0 := by
  simp [ulcm, Finset.lcm_eq_zero_iff]

lemma gam_eq_gammaOf {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (lm : AuxIdx r h D0 Dj)
    (m : Fin (r - 1)) :
    gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))
      = gammaOf (fun i => (derVec b k L (ι m) i : ℚ)) (fun j => (lm.2.2 j : ℕ)) := by
  simp only [gam, gammaOf]
  push_cast
  rfl

lemma finRange_map_prod {q : ℕ} (g : Fin q → ℂ) :
    ((List.finRange q).map g).prod = ∏ m, g m := by
  rw [← List.prod_toFinset g (List.nodup_finRange q), List.toFinset_finRange]

/-! ## Basic calculus of `eulerDer` -/

lemma eulerDer_add {r : ℕ} (c : Fin r → ℚ) (P Q : MvPolynomial (Fin (r + 1)) ℂ) :
    eulerDer c (P + Q) = eulerDer c P + eulerDer c Q := by
  simp only [eulerDer, map_add, mul_add, Finset.sum_add_distrib]

lemma eulerDer_smul {r : ℕ} (c : Fin r → ℚ) (a : ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    eulerDer c (a • P) = a • eulerDer c P := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  simp only [eulerDer, MvPolynomial.pderiv_C_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma eulerDer_mul {r : ℕ} (c : Fin r → ℚ) (P Q : MvPolynomial (Fin (r + 1)) ℂ) :
    eulerDer c (P * Q) = eulerDer c P * Q + P * eulerDer c Q := by
  have h1 : ∀ i : Fin r,
      MvPolynomial.C ((c i : ℚ) : ℂ) * MvPolynomial.X i.succ *
          (MvPolynomial.pderiv i.succ) (P * Q)
        = (MvPolynomial.C ((c i : ℚ) : ℂ) * MvPolynomial.X i.succ *
              (MvPolynomial.pderiv i.succ) P * Q)
          + (MvPolynomial.C ((c i : ℚ) : ℂ) * MvPolynomial.X i.succ * P *
              (MvPolynomial.pderiv i.succ) Q) := by
    intro i; rw [MvPolynomial.pderiv_mul]; ring
  simp only [eulerDer, h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

lemma eulerDer_sum {r : ℕ} (c : Fin r → ℚ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin (r + 1)) ℂ) :
    eulerDer c (∑ i ∈ s, f i) = ∑ i ∈ s, eulerDer c (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eulerDer]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eulerDer_add, ih]

lemma eulerDer_ymon {r : ℕ} (c : Fin r → ℚ) (μ : Fin r → ℕ) :
    eulerDer c (ymon μ) = MvPolynomial.C (gammaOf c μ) * ymon μ := by
  have h : ∀ i : Fin r,
      MvPolynomial.C ((c i : ℚ) : ℂ) * MvPolynomial.X i.succ *
          (MvPolynomial.pderiv i.succ) (ymon μ)
        = MvPolynomial.C (((c i : ℚ) : ℂ) * ((μ i : ℕ) : ℂ)) * ymon μ := by
    intro i
    rw [ymon, mul_assoc, X_succ_mul_pderiv_prod_X_succ_pow, ← mul_assoc, ← MvPolynomial.C_mul]
  simp only [eulerDer, ymon] at h ⊢
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_mul, ← map_sum]
  rfl

lemma eulerDer_y0part {r : ℕ} (h d t0 : ℕ) (c₀ : ℂ) (c : Fin r → ℚ) :
    eulerDer c (y0part h c₀ d t0) = 0 := by
  simp only [eulerDer, y0part, pderiv_succ_aeval_Y0, mul_zero, Finset.sum_const_zero]

lemma eulerDer_Qbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (lm : AuxIdx r h D0 Dj)
    (t0 : ℕ) (c : Fin r → ℚ) :
    eulerDer c (Qbase h D0 Dj lm t0)
      = MvPolynomial.C (gammaOf c (fun j => (lm.2.2 j : ℕ))) * Qbase h D0 Dj lm t0 := by
  rw [Qbase, eulerDer_mul, eulerDer_y0part, zero_mul, zero_add, eulerDer_ymon]
  ring

lemma eulerDer_sum_smul_Qbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (t0 : ℕ)
    (c : Fin r → ℚ) (a : AuxIdx r h D0 Dj → ℂ) :
    eulerDer c (∑ lm : AuxIdx r h D0 Dj, a lm • Qbase h D0 Dj lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * gammaOf c (fun j => (lm.2.2 j : ℕ))) • Qbase h D0 Dj lm t0 := by
  rw [eulerDer_sum]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [eulerDer_smul, eulerDer_Qbase, ← smul_mul_assoc, MvPolynomial.smul_eq_C_mul,
    ← MvPolynomial.C_mul, MvPolynomial.C_mul']

lemma iterate_eulerDer_sum_smul_Qbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (t0 : ℕ)
    (c : Fin r → ℚ) (k : ℕ) (a : AuxIdx r h D0 Dj → ℂ) :
    (eulerDer c)^[k] (∑ lm : AuxIdx r h D0 Dj, a lm • Qbase h D0 Dj lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * (gammaOf c (fun j => (lm.2.2 j : ℕ)))^k) • Qbase h D0 Dj lm t0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, eulerDer_sum_smul_Qbase]
    refine Finset.sum_congr rfl fun lm _ => ?_
    rw [pow_succ, mul_assoc]

/-- Iterating the Euler derivations along a list of indices multiplies the `λ`-coefficient by the
product of the corresponding `γ`'s. -/
lemma foldr_eulerDer_sum_smul_Qbase {r q : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (t0 : ℕ)
    (c : Fin q → Fin r → ℚ) (t : Fin q → ℕ) (l : List (Fin q))
    (a : AuxIdx r h D0 Dj → ℂ) :
    l.foldr (fun m Q => (eulerDer (c m))^[t m] Q)
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qbase h D0 Dj lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * (l.map (fun m => (gammaOf (c m) (fun j => (lm.2.2 j : ℕ)))^(t m))).prod)
            • Qbase h D0 Dj lm t0 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih,
      iterate_eulerDer_sum_smul_Qbase]
    refine Finset.sum_congr rfl fun lm _ => ?_
    congr 1
    ring

/-! ## Basic calculus of `pderiv 0` (the `Y₀`-variable) -/

lemma pderiv_zero_X_pow {r : ℕ} (j : Fin r) (e : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)) :
        MvPolynomial (Fin (r + 1)) ℂ → MvPolynomial (Fin (r + 1)) ℂ)
      (MvPolynomial.X j.succ ^ e) = 0 := by
  rw [MvPolynomial.pderiv_pow]
  simp [MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j)]

lemma pderiv_zero_ymon {r : ℕ} (μ : Fin r → ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1))) (ymon μ) = 0 := by
  rw [ymon]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, pderiv_zero_X_pow, ih]
    ring

lemma pderiv0_pow_mul_of_eq_zero {r : ℕ} (k : ℕ) {M : MvPolynomial (Fin (r + 1)) ℂ}
    (hM : (MvPolynomial.pderiv (0 : Fin (r + 1))) M = 0) (Y : MvPolynomial (Fin (r + 1)) ℂ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k] (Y * M)
      = (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k] Y * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', MvPolynomial.pderiv_mul,
      hM, mul_zero, add_zero]

lemma pderiv0_pow_Qbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (lm : AuxIdx r h D0 Dj) (k : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k] (Qbase h D0 Dj lm 0)
      = (k.factorial : ℂ) • Qbase h D0 Dj lm k := by
  rw [Qbase, pderiv0_pow_mul_of_eq_zero k (pderiv_zero_ymon _)]
  rw [y0part, pderiv0_pow_aeval_Y0, Polynomial.hasseDeriv_zero']
  rw [Qbase, y0part, ← smul_mul_assoc]

lemma pderiv0_pow_sum_smul_Qbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (k : ℕ)
    (a : AuxIdx r h D0 Dj → ℂ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qbase h D0 Dj lm 0)
      = ∑ lm : AuxIdx r h D0 Dj, (a lm * (k.factorial : ℂ)) • Qbase h D0 Dj lm k := by
  have h1 : ∀ Y : AuxIdx r h D0 Dj → MvPolynomial (Fin (r + 1)) ℂ,
      (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k] (∑ lm, a lm • Y lm)
        = ∑ lm, a lm • (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k] (Y lm) := by
    intro Y
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_sum]
      exact Finset.sum_congr rfl (fun lm _ => by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul])
  rw [h1 (fun lm => Qbase h D0 Dj lm 0)]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [pderiv0_pow_Qbase, smul_smul]

/-! ## The coefficient computation -/

/-- The coefficient of the `λ`-summand of the span combination, evaluated at the chosen
coefficients `bb` of the binomial-basis expansion, equals `φ(p_λ)·t₀!·∏_m γ_m(λ)^{t_m}`. -/
lemma coeff_identity {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (bb : ℕ → ℕ → ℂ)
    (hbb : ∀ kk z, z ^ kk = ∑ j ∈ Finset.range (kk + 1), bb kk j * Delta z j)
    (lm : AuxIdx r h D0 Dj) :
    (∑ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m),
      (((ulcm h : ℂ) ^ t0)⁻¹ * (t0.factorial : ℂ) *
          (if ∀ m, (t' m : ℕ) ≤ t m then ∏ m, bb (t m) ((t' m : ℕ)) else 0)) *
        (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ))) *
          (ulcm h : ℂ) ^ t0))
      = φ (p lm) *
          (∏ m, (gammaOf (fun i => (derVec b k L (ι m) i : ℚ)) (fun j => (lm.2.2 j : ℕ))) ^ (t m)) *
        (t0.factorial : ℂ) := by
  classical
  have hule : ((ulcm h : ℂ) ^ t0) ≠ 0 := pow_ne_zero _ (by exact_mod_cast bwDuplicate399_ulcm_ne_zero h)
  have hterm : ∀ t' : Fin (r - 1) → Fin ((∑ m, t m) + 1),
      (((ulcm h : ℂ) ^ t0)⁻¹ * (t0.factorial : ℂ) *
          (if ∀ m, (t' m : ℕ) ≤ t m then ∏ m, bb (t m) ((t' m : ℕ)) else 0)) *
        (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ))) *
          (ulcm h : ℂ) ^ t0)
      = φ (p lm) * (t0.factorial : ℂ) *
          (if ∀ m, (t' m : ℕ) ≤ t m then
            (∏ m, bb (t m) ((t' m : ℕ))) *
              (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ)))
          else 0) := by
    intro t'
    by_cases hb : ∀ m, (t' m : ℕ) ≤ t m
    · rw [if_pos hb, if_pos hb]
      field_simp
    · rw [if_neg hb, if_neg hb]
      ring
  rw [Finset.sum_congr rfl (fun t' _ => hterm t'), ← Finset.mul_sum, ← Finset.sum_filter]
  have hboxsub : ∀ t' : Fin (r - 1) → Fin ((∑ m, t m) + 1), (∀ m, (t' m : ℕ) ≤ t m) →
      ∑ m, (t' m : ℕ) ≤ ∑ m, t m := fun t' h' => Finset.sum_le_sum (fun m _ => h' m)
  have hSboxeq :
      ((Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + 1))).filter
          (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m)).filter
          (fun t' => ∀ m, (t' m : ℕ) ≤ t m)
        = (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + 1))).filter
          (fun t' => ∀ m, (t' m : ℕ) ≤ t m) := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hboxsub t' h, h⟩⟩
  rw [hSboxeq]
  rw [sum_fin_box_eq_sum_piFinset t (∑ m, t m)
      (fun m => Finset.single_le_sum (fun i _ => Nat.zero_le (t i)) (Finset.mem_univ m))
      (fun n => (∏ m, bb (t m) (n m)) *
        ∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (n m))]
  simp only [← Finset.prod_mul_distrib]
  rw [(Finset.prod_univ_sum (fun m : Fin (r - 1) => Finset.range (t m + 1))
      (fun m j => bb (t m) j * Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) j)).symm]
  have hprod : (∏ m : Fin (r - 1),
        ∑ j ∈ Finset.range (t m + 1),
          bb (t m) j * Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) j)
      = ∏ m : Fin (r - 1),
          (gammaOf (fun i => (derVec b k L (ι m) i : ℚ)) (fun j => (lm.2.2 j : ℕ))) ^ (t m) := by
    refine Finset.prod_congr rfl (fun m _ => ?_)
    rw [← gam_eq_gammaOf b k L ι h D0 Dj lm m,
      ← hbb (t m) (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ)))]
  rw [hprod]
  ring

/-! ## BW §16 differential Lemma 6 -/

/-- BW §16 (differential Lemma 6): the derivative `∂₀^{t₀}∏_m ∂*_m^{t_m}` of the auxiliary
polynomial `Q(·;0)` (i.e. `Qpoly … p 0 0`) is a finite ℂ-linear combination of the twists
`Qpoly … p t₀ t'` with `∑ m, t' m ≤ ∑ m, t m`. -/
theorem applyDer_Qpoly_span {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    ∃ c : (Fin (r - 1) → Fin ((∑ m, t m) + 1)) → ℂ,
      applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) t0 t
          (Qpoly φ b k L ι α' h D0 Dj p 0 0)
        = ∑ t' ∈ (Finset.univ.filter
              (fun t' : Fin (r - 1) → Fin ((∑ m, t m) + 1) => ∑ m, (t' m : ℕ) ≤ ∑ m, t m)),
            c t' • Qpoly φ b k L ι α' h D0 Dj p t0 (fun m => (t' m : ℕ)) := by
  classical
  -- the expansion coefficients of `z^k` in the binomial basis
  have hexp : ∀ kk : ℕ, ∃ b : ℕ → ℂ, (∀ j, kk < j → b j = 0) ∧
      ∀ z : ℂ, z ^ kk = ∑ j ∈ Finset.range (kk + 1), b j * Delta z j :=
    fun kk => Delta_pow_expansion kk
  choose bb _ hbb using hexp
  -- the candidate coefficients
  let cc : (Fin (r - 1) → Fin ((∑ m, t m) + 1)) → ℂ := fun t' =>
    ((ulcm h : ℂ) ^ t0)⁻¹ * (t0.factorial : ℂ) *
      (if ∀ m, (t' m : ℕ) ≤ t m then ∏ m, bb (t m) ((t' m : ℕ)) else 0)
  refine ⟨cc, ?_⟩
  -- ### the left-hand side
  have hQ0 : Qpoly φ b k L ι α' h D0 Dj p 0 0
      = ∑ lm : AuxIdx r h D0 Dj, (φ (p lm)) • Qbase h D0 Dj lm 0 := by
    rw [Qpoly_eq_sum_Qbase]
    refine Finset.sum_congr rfl fun lm _ => ?_
    simp only [bwDuplicate399_Delta_zero, Finset.prod_const_one, mul_one, pow_zero, Pi.zero_apply]
  have hfold : (List.finRange (r - 1)).foldr
        (fun m Q => (eulerDer (fun i => (derVec b k L (ι m) i : ℚ)))^[t m] Q)
        (∑ lm : AuxIdx r h D0 Dj, (φ (p lm)) • Qbase h D0 Dj lm 0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (φ (p lm) * (∏ m,
              (gammaOf (fun i => (derVec b k L (ι m) i : ℚ))
                (fun j => (lm.2.2 j : ℕ)))^(t m))) • Qbase h D0 Dj lm 0 := by
    rw [foldr_eulerDer_sum_smul_Qbase]
    refine Finset.sum_congr rfl fun lm _ => ?_
    rw [finRange_map_prod]
  have hpd : (MvPolynomial.pderiv (0 : Fin (r + 1)))^[t0]
        (∑ lm : AuxIdx r h D0 Dj,
          (φ (p lm) * (∏ m,
              (gammaOf (fun i => (derVec b k L (ι m) i : ℚ))
                (fun j => (lm.2.2 j : ℕ)))^(t m))) • Qbase h D0 Dj lm 0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (φ (p lm) * (∏ m,
              (gammaOf (fun i => (derVec b k L (ι m) i : ℚ))
                (fun j => (lm.2.2 j : ℕ)))^(t m)) * (t0.factorial : ℂ)) •
            Qbase h D0 Dj lm t0 := by
    rw [pderiv0_pow_sum_smul_Qbase]
  have hLHS : applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) t0 t
        (Qpoly φ b k L ι α' h D0 Dj p 0 0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (φ (p lm) * (∏ m,
              (gammaOf (fun i => (derVec b k L (ι m) i : ℚ))
                (fun j => (lm.2.2 j : ℕ)))^(t m)) * (t0.factorial : ℂ)) •
            Qbase h D0 Dj lm t0 := by
    rw [applyDer, hQ0, hfold, hpd]
  rw [hLHS]
  -- ### the right-hand side
  have hQ : ∀ t' : Fin (r - 1) → Fin ((∑ m, t m) + 1),
      cc t' • Qpoly φ b k L ι α' h D0 Dj p t0 (fun m => (t' m : ℕ))
        = ∑ lm : AuxIdx r h D0 Dj,
            (cc t' * (φ (p lm) *
                (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ))) *
                (ulcm h : ℂ) ^ t0)) • Qbase h D0 Dj lm t0 := by
    intro t'
    rw [Qpoly_eq_sum_Qbase, Finset.smul_sum]
    refine Finset.sum_congr rfl fun lm _ => ?_
    rw [smul_smul]
  have hRHS : (∑ t' ∈ (Finset.univ.filter
          (fun t' : Fin (r - 1) → Fin ((∑ m, t m) + 1) => ∑ m, (t' m : ℕ) ≤ ∑ m, t m)),
        cc t' • Qpoly φ b k L ι α' h D0 Dj p t0 (fun m => (t' m : ℕ)))
      = ∑ lm : AuxIdx r h D0 Dj,
          (φ (p lm) * (∏ m,
              (gammaOf (fun i => (derVec b k L (ι m) i : ℚ))
                (fun j => (lm.2.2 j : ℕ)))^(t m)) * (t0.factorial : ℂ)) •
            Qbase h D0 Dj lm t0 := by
    rw [Finset.sum_congr rfl (fun t' _ => hQ t'), Finset.sum_comm]
    refine Finset.sum_congr rfl fun lm _ => ?_
    rw [(Finset.sum_smul (s := (Finset.univ.filter
          (fun t' : Fin (r - 1) → Fin ((∑ m, t m) + 1) => ∑ m, (t' m : ℕ) ≤ ∑ m, t m)))
        (f := fun t' => cc t' * (φ (p lm) *
          (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ))) *
          (ulcm h : ℂ) ^ t0))
        (x := Qbase h D0 Dj lm t0)).symm]
    congr 1
    dsimp only [cc]
    exact coeff_identity φ b k L ι h D0 Dj p t0 t bb hbb lm
  exact hRHS.symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.QdescBase -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Summands of the descended auxiliary polynomial `Q^{(J)}` (BW §20)

`Qdesc` (in `DefsAC`) is a sum over `lm : AuxIdx` of the terms of `Q` with
`λ_j ≡ μ_j (mod 2^J)`, in which `Y_j^{λ_j}` is replaced by `Y_j^{⌊λ_j/2^J⌋}` and `Y₀` by
`2^{-J}Y₀ + λ₋₁`.  We name the two factors of such a summand separately: the `Y₀`-part
`dy0part` and the torus monomial `dymon`; their product is `Qdescbase`. -/

namespace Work.BW

/-- The `Y₀`-part of a summand of `Qdesc` at level `J`: the value at `2^{-J}Y₀ + c₀` of the
`t₀`-th Hasse derivative of `(Δ(·;h))^d`. -/
noncomputable def dy0part {r : ℕ} (J h : ℕ) (c₀ : ℂ) (d t0 : ℕ) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  Polynomial.aeval
    (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X 0 + MvPolynomial.C c₀)
    (Polynomial.hasseDeriv t0 (deltaPoly h ^ d))

/-- The torus monomial `∏_j Y_j^{⌊μ_j/2^J⌋}` (`Y_j = X (j+1)`), the descended form of
`Y^μ`. -/
noncomputable def dymon {r : ℕ} (J : ℕ) (μ : Fin r → ℕ) : MvPolynomial (Fin (r + 1)) ℂ :=
  ymon (fun j => μ j / 2 ^ J)

/-- A summand of `Qdesc` at level `J` with residue `λ`: `Y₀`-part times torus monomial. -/
noncomputable def Qdescbase {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (J : ℕ)
    (lm : AuxIdx r h D0 Dj) (t0 : ℕ) : MvPolynomial (Fin (r + 1)) ℂ :=
  dy0part J h ((lm.1 : ℕ) : ℂ) ((lm.2.1 : ℕ) + 1) t0 * dymon J (fun j => (lm.2.2 j : ℕ))

end Work.BW

end

/- SOURCE: Submission.Work.BW.pderiv0_pow_aeval_scaled -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Chain rule for `∂/∂Y₀` along the substitution `Y₀ ↦ a Y₀ + c`:
`∂/∂Y₀ (f(a Y₀ + c)) = a · f'(a Y₀ + c)`. -/
private lemma bwLocal401_pderiv0_aeval_scaled_derivative {r : ℕ} (a c : ℂ) (f : Polynomial ℂ) :
    MvPolynomial.pderiv (0 : Fin (r + 1))
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) f)
      = MvPolynomial.C a *
        Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c)
          (Polynomial.derivative f) := by
  rw [Derivation.comp_aeval_eq]
  have hP : MvPolynomial.pderiv (0 : Fin (r + 1))
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin (r + 1)) + MvPolynomial.C c)
      = MvPolynomial.C a := by
    rw [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X_self, mul_one]
  rw [hP, smul_eq_mul, mul_comm]

/-- Iterated chain rule: `(∂/∂Y₀)^[k] (f(a Y₀ + c)) = a^k · f^{(k)}(a Y₀ + c)`. -/
private lemma bwLocal401_pderiv0_iterate_aeval_scaled_derivative {r : ℕ} (a c : ℂ) (p : Polynomial ℂ)
    (k : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) p)
      = (MvPolynomial.C a)^k *
        Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c)
          ((Polynomial.derivative)^[k] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul,
      bwLocal401_pderiv0_aeval_scaled_derivative]
    rw [show (MvPolynomial.pderiv (0 : Fin (r + 1))) ((MvPolynomial.C a)^k) = 0 from by
          rw [← map_pow]; exact MvPolynomial.pderiv_C]
    rw [zero_mul, zero_add, ← mul_assoc, ← pow_succ, Function.iterate_succ_apply']

/-- Over `ℂ`: iterating `∂/∂Y₀` on the value of a polynomial at `a Y₀ + c` gives
`k! a^k` times the value of the `k`-th Hasse derivative. -/
private lemma bwLocal401_pderiv0_iterate_aeval_scaled_aux {r : ℕ} (a c : ℂ) (p : Polynomial ℂ) (k : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) p)
      = ((k.factorial : ℂ) * a ^ k) •
        Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c)
          (Polynomial.hasseDeriv k p) := by
  rw [bwLocal401_pderiv0_iterate_aeval_scaled_derivative]
  -- `derivative^[k] = k! • hasseDeriv k`.
  rw [show (Polynomial.derivative)^[k] p = (k.factorial : ℂ) • Polynomial.hasseDeriv k p from by
        rw [← congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) k) p]
        simp only [LinearMap.smul_apply]
        simp [Algebra.smul_def]]
  rw [map_smul]
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [← mul_assoc, ← map_pow, ← map_mul, mul_comm (a ^ k) (k.factorial : ℂ)]

theorem pderiv0_pow_aeval_scaled {r : ℕ} (a c : ℂ) (q : Polynomial ℚ) (k : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[k]
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) q)
      = ((k.factorial : ℂ) * a ^ k) •
        Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c)
          (Polynomial.hasseDeriv k q) := by
  have hφ : (algebraMap ℂ (MvPolynomial (Fin (r + 1)) ℂ)).comp (algebraMap ℚ ℂ)
      = algebraMap ℚ (MvPolynomial (Fin (r + 1)) ℂ) := by
    ext x; simp
  -- Reinterpret the `ℚ`-coefficient data as `ℂ`-coefficient data.
  have hq := Polynomial.aeval_eq_aeval_map (R := ℚ) (S := MvPolynomial (Fin (r + 1)) ℂ)
      (T := ℂ) hφ q (MvPolynomial.C a * MvPolynomial.X (0 : Fin (r + 1)) + MvPolynomial.C c)
  have hh := Polynomial.aeval_eq_aeval_map (R := ℚ) (S := MvPolynomial (Fin (r + 1)) ℂ)
      (T := ℂ) hφ (Polynomial.hasseDeriv k q)
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin (r + 1)) + MvPolynomial.C c)
  rw [hq, hh, ← Polynomial.hasseDeriv_map (algebraMap ℚ ℂ) k q]
  exact bwLocal401_pderiv0_iterate_aeval_scaled_aux a c (q.map (algebraMap ℚ ℂ)) k

end Work.BW

end

/- SOURCE: Submission.Work.BW.pderiv_succ_aeval_scaled -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem pderiv_succ_aeval_scaled {r : ℕ} (i : Fin r) (a c : ℂ) (q : Polynomial ℚ) :
    (MvPolynomial.pderiv i.succ)
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) q) = 0 := by
  -- `∂/∂Y_i` kills the affine linear form `a·Y₀ + c`, since `i.succ ≠ 0`.
  have hX : MvPolynomial.pderiv i.succ
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) = 0 := by
    rw [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i).symm, mul_zero]
  -- `q(a·Y₀ + c)` is a sum of terms `C b * (a·Y₀ + c)^n`; differentiate termwise.
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.aeval_add, map_add, hp, hq, add_zero]
  | monomial n b =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_apply, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_pow, hX]
      simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.Delta_mul_affine_pow_expansion -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial Finset

/-! ### Expanding `Δ(z;j) · z^i` and `Δ(z;j) · (a z + c)^k` in the `Δ(z;e)`

The functions `Delta · e` for `e = 0, …, N` span the polynomials of degree `≤ N`
(`Delta_pow_expansion` treats the pure powers `z^k`).  Here we first show that the products
`Δ(z;j) · z^i` also lie in this span, with `e` ranging up to `i + j`, by the recurrence
`z · Δ(z;e) = (e+1)(Δ(z;e+1) - Δ(z;e))` (`Delta_mul_self`) together with Abel summation
(`Delta_sum_shift`).  Then `(a z + c)^k` is expanded by the binomial theorem. -/

/-- For all `i`, `j`, the product `Δ(z;j) · z^i` is a finite ℂ-linear combination of the
`Δ(z;e)` with `e ≤ i + j`. -/
lemma Delta_mul_pow_expansion (i j : ℕ) :
    ∃ β : ℕ → ℂ, (∀ e, i + j < e → β e = 0) ∧
      ∀ z : ℂ, Delta z j * z ^ i = ∑ e ∈ Finset.range (i + j + 1), β e * Delta z e := by
  revert j
  induction i with
  | zero =>
    intro j
    refine ⟨fun e => if e = j then 1 else 0, ?_, ?_⟩
    · intro e he
      have hne : e ≠ j := by omega
      simp [hne]
    · intro z
      rw [pow_zero, mul_one]
      symm
      rw [Finset.sum_eq_single j (fun b _ hbj => by simp [hbj])
            (fun hj => absurd (by simp : j ∈ Finset.range (0 + j + 1)) hj)]
      simp
  | succ i ih =>
    intro j
    obtain ⟨β, hβsupp, hβval⟩ := ih j
    refine ⟨fun m => (m : ℂ) * β (m - 1) - ((m + 1 : ℕ) : ℂ) * β m, ?_, ?_⟩
    · intro m hm
      have hm1 : i + j < m := by omega
      have hm2 : i + j < m - 1 := by omega
      change (m : ℂ) * β (m - 1) - ((m + 1 : ℕ) : ℂ) * β m = 0
      rw [hβsupp m hm1, hβsupp (m - 1) hm2]
      ring
    · intro z
      have hstep : Delta z j * z ^ (i + 1) = z * (Delta z j * z ^ i) := by ring
      rw [hstep, hβval z, Finset.mul_sum]
      rw [show (∑ e ∈ Finset.range (i + j + 1), z * (β e * Delta z e))
            = ∑ e ∈ Finset.range (i + j + 1),
                β e * (((e + 1 : ℕ) : ℂ) * (Delta z (e + 1) - Delta z e)) from by
            apply Finset.sum_congr rfl
            intro e _
            rw [show z * (β e * Delta z e) = β e * (z * Delta z e) from by ring, Delta_mul_self]]
      rw [show i + 1 + j + 1 = (i + j) + 2 from by omega]
      exact Delta_sum_shift β (i + j) (hβsupp (i + j + 1) (by omega)) (fun m => Delta z m)

/-- The main expansion: `Δ(z;j) · (a z + c)^k` is a finite ℂ-linear combination of the
`Δ(z;e)` with `e ≤ k + j`. -/
theorem Delta_mul_affine_pow_expansion (k j : ℕ) (a c : ℂ) :
    ∃ β : ℕ → ℂ, (∀ e, k + j < e → β e = 0) ∧
      ∀ z : ℂ, Work.BW.Delta z j * (a * z + c) ^ k
        = ∑ e ∈ Finset.range (k + j + 1), β e * Work.BW.Delta z e := by
  choose β hβsupp hβval using fun i => Delta_mul_pow_expansion i j
  refine ⟨fun e => ∑ i ∈ Finset.range (k + 1),
      (((k.choose i : ℂ)) * a ^ i * c ^ (k - i)) * β i e, ?_, ?_⟩
  · intro e he
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hβsupp i e (by omega), mul_zero]
  · intro z
    have hpow : (a * z + c) ^ k
        = ∑ i ∈ Finset.range (k + 1), (a * z) ^ i * c ^ (k - i) * (k.choose i : ℂ) :=
      add_pow (a * z) c k
    rw [hpow, Finset.mul_sum]
    rw [show (∑ i ∈ Finset.range (k + 1),
              Delta z j * ((a * z) ^ i * c ^ (k - i) * (k.choose i : ℂ)))
          = ∑ i ∈ Finset.range (k + 1),
              ((k.choose i : ℂ) * a ^ i * c ^ (k - i)) * (Delta z j * z ^ i) from by
            apply Finset.sum_congr rfl
            intro i _
            rw [mul_pow]
            ring]
    rw [show (∑ i ∈ Finset.range (k + 1),
              ((k.choose i : ℂ) * a ^ i * c ^ (k - i)) * (Delta z j * z ^ i))
          = ∑ i ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.range (i + j + 1),
                ((k.choose i : ℂ) * a ^ i * c ^ (k - i)) * (β i e * Delta z e) from by
            apply Finset.sum_congr rfl
            intro i _
            rw [hβval i z, Finset.mul_sum]]
    rw [show (∑ e ∈ Finset.range (k + j + 1),
              (∑ i ∈ Finset.range (k + 1),
                ((k.choose i : ℂ) * a ^ i * c ^ (k - i)) * β i e) * Delta z e)
          = ∑ e ∈ Finset.range (k + j + 1),
              ∑ i ∈ Finset.range (k + 1),
                (((k.choose i : ℂ) * a ^ i * c ^ (k - i)) * β i e) * Delta z e from by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    trans ∑ e ∈ Finset.range (i + j + 1),
            (((k.choose i : ℂ) * a ^ i * c ^ (k - i)) * β i e) * Delta z e
    · apply Finset.sum_congr rfl
      intro e _
      ring
    · apply Finset.sum_subset
      · intro e he
        rw [Finset.mem_range] at he ⊢
        omega
      · intro e he hne
        rw [Finset.mem_range] at he hne
        rw [hβsupp i e (by omega)]
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_box_prod_beta_Delta -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- Sums over the box `{t' : Fin q → Fin N // ∀ m, t' m ≤ u m}` equal sums over the product box,
as long as `u m ≤ N` for all `m` and the summand only depends on `t'` through its values. -/
theorem sum_box_prod_beta_Delta {q : ℕ} (t t'' : Fin q → ℕ) (β : Fin q → ℕ → ℂ)
    (hβ : ∀ m e, t m + t'' m < e → β m e = 0) (Z : Fin q → ℂ) :
    (∑ t' ∈ (Finset.univ : Finset (Fin q → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
        ∏ m, β m (t' m) * Work.BW.Delta (Z m) (t' m))
      = ∏ m, ∑ e ∈ Finset.range (t m + t'' m + 1), β m e * Work.BW.Delta (Z m) e := by
  classical
  -- (1) Discard the box points at which some coordinate exceeds `t m + t'' m`: there `β` vanishes.
  have hstep : (∑ t' ∈ (Finset.univ : Finset (Fin q → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
        ∏ m, β m (t' m) * Delta (Z m) (t' m))
      = ∑ t' ∈ (Finset.univ : Finset (Fin q → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∀ m, (t' m : ℕ) ≤ t m + t'' m),
        ∏ m, β m (t' m) * Delta (Z m) (t' m) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · -- the smaller box is contained in the simplex
      intro t' ht'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
      calc ∑ m, (t' m : ℕ) ≤ ∑ m, (t m + t'' m) := Finset.sum_le_sum fun m _ => ht' m
        _ = ∑ m, t m + ∑ m, t'' m := Finset.sum_add_distrib
    · -- off the smaller box, some coordinate exceeds the threshold, so `β` kills the term
      intro t' ht' hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
      have hnot' : ¬ (∀ m, (t' m : ℕ) ≤ t m + t'' m) := by
        intro hc
        exact hnot (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc)
      obtain ⟨m, hm⟩ := not_forall.mp hnot'
      have hβm : β m (t' m) = 0 := hβ m (t' m) (by omega)
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hβm])
  -- (2) Compute the sum over the smaller box as a sum over the product box.
  have hle : ∀ m, t m + t'' m ≤ (∑ m, t m) + (∑ m, t'' m) := by
    intro m
    have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun m => t m + t'' m)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ m)
    rwa [Finset.sum_add_distrib] at h1
  have hbox := sum_fin_box_eq_sum_piFinset (q := q) (t := fun m => t m + t'' m)
    (N := (∑ m, t m) + (∑ m, t'' m)) (g := fun n => ∏ m, β m (n m) * Delta (Z m) (n m)) hle
  -- (3) Assemble.
  rw [hstep, hbox]
  exact (Finset.prod_univ_sum (fun m : Fin q => Finset.range (t m + t'' m + 1))
    (fun m e => β m e * Delta (Z m) e)).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.QdescLemmas -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Calculus of the summands of the descended polynomial `Q^{(J)}` (BW §16, §20)

The descended auxiliary polynomial
`Qdesc φ b k L ι h D0 Dj p J μ t0 t = ∑_{lm} c_{lm} • (dy0part lm t0 * dymon lm)` is a sum
of `lm : AuxIdx` with `λ(lm)_j ≡ μ_j (mod 2^J)`.  Here we collect the two structural facts
that make `∂₀^{t₀}∏_m∂*_m^{t_m}` act on it:

* `eulerDer` is blind to the `Y₀`-part `dy0part` and scales the descended torus monomial
  `dymon` by `γ(⌊λ/2^J⌋)` (`eulerDer_dy0part`, `eulerDer_Qdescbase`, and the iterated
  `foldr` form);
* `∂/∂Y₀` on the descended `Y₀`-part is `k! (2^{-J})^k` times the Hasse derivative, by the
  scaled chain rule `pderiv0_pow_aeval_scaled` (`pderiv0_pow_Qdescbase_gen`).

Together with `Qdesc_eq_sum_Qdescbase` these reduce the span statement to the scalar identity
of `applyDer_Qdesc_span`. -/

namespace Work.BW

/-! ## `gam` is `gammaOf` of the `derVec` row -/

/-- `gam` depends only on the `derVec` row: it is `gammaOf` of that row (general exponents). -/
lemma gam_eq_gammaOf_apply {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (j : Fin n) (μ : Fin r → ℕ) :
    gam b k L j μ = gammaOf (fun i => (derVec b k L j i : ℚ)) μ := by
  simp only [gam, gammaOf]
  push_cast
  rfl

/-! ## The `ℚ`- and `ℂ`-actions agree -/

/-- `ℚ`-scalars and their images in `ℂ` act in the same way on `ℂ[Y₀,…,Y_r]`. -/
lemma rat_smul_eq_complex_smul {r : ℕ} (q : ℚ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    q • P = (q : ℂ) • P := by
  rw [show (q : ℂ) • P = (q • (1 : ℂ)) • P from by rw [Rat.smul_one_eq_cast],
    IsScalarTower.smul_assoc, one_smul]

/-! ## `eulerDer` on the descended summands -/

/-- `eulerDer` kills the descended `Y₀`-part `dy0part J h c₀ d t0`. -/
lemma eulerDer_dy0part {r : ℕ} (J h d t0 : ℕ) (c₀ : ℂ) (c : Fin r → ℚ) :
    eulerDer c (dy0part J h c₀ d t0) = 0 := by
  simp only [eulerDer, dy0part, pderiv_succ_aeval_scaled, mul_zero, Finset.sum_const_zero]

/-- The Euler derivation scales the descended torus monomial by `γ(⌊λ/2^J⌋)`, i.e. acts on
`Qdescbase` by the scalar `gammaOf c (fun j => λ_j / 2^J)`. -/
lemma eulerDer_Qdescbase_raw {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (J : ℕ)
    (lm : AuxIdx r h D0 Dj) (t0 : ℕ) (c : Fin r → ℚ) :
    eulerDer c (Qdescbase h D0 Dj J lm t0)
      = MvPolynomial.C (gammaOf c (fun j => (lm.2.2 j : ℕ) / 2 ^ J))
          * Qdescbase h D0 Dj J lm t0 := by
  rw [Qdescbase, eulerDer_mul, eulerDer_dy0part, zero_mul, zero_add, dymon, eulerDer_ymon]
  ring

/-- The same with the eigenvalue written as `gam b k L j (⌊λ/2^J⌋)`. -/
lemma eulerDer_Qdescbase {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (j : Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (J : ℕ) (lm : AuxIdx r h D0 Dj) (t0 : ℕ) :
    eulerDer (fun i => (derVec b k L j i : ℚ)) (Qdescbase h D0 Dj J lm t0)
      = MvPolynomial.C (gam b k L j (fun i => (lm.2.2 i : ℕ) / 2 ^ J))
          * Qdescbase h D0 Dj J lm t0 := by
  rw [eulerDer_Qdescbase_raw, gam_eq_gammaOf_apply]

/-- `eulerDer` on a `ℂ`-linear combination of descended summands. -/
lemma eulerDer_sum_smul_Qdescbase {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J : ℕ) (t0 : ℕ) (hm : Fin (r - 1)) (a : AuxIdx r h D0 Dj → ℂ) :
    eulerDer (fun i => (derVec b k L (ι hm) i : ℚ))
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * gam b k L (ι hm) (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) •
            Qdescbase h D0 Dj J lm t0 := by
  rw [eulerDer_sum]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [eulerDer_smul, eulerDer_Qdescbase, ← smul_mul_assoc, MvPolynomial.smul_eq_C_mul,
    ← MvPolynomial.C_mul, MvPolynomial.C_mul']

/-- Iterating the previous lemma. -/
lemma iterate_eulerDer_sum_smul_Qdescbase {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J : ℕ) (t0 : ℕ) (hm : Fin (r - 1)) (kk : ℕ) (a : AuxIdx r h D0 Dj → ℂ) :
    ((eulerDer (fun i => (derVec b k L (ι hm) i : ℚ)))^[kk])
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * (gam b k L (ι hm) (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ kk) •
            Qdescbase h D0 Dj J lm t0 := by
  induction kk with
  | zero => simp
  | succ kk ih =>
    rw [Function.iterate_succ_apply', ih, eulerDer_sum_smul_Qdescbase]
    refine Finset.sum_congr rfl fun lm _ => ?_
    rw [pow_succ, mul_assoc]

/-- Iterating along a list of indices: the `l`-fold Euler differentiation multiplies the
coefficient of `Qdescbase lm` by the product of the eigenvalues. -/
lemma foldr_eulerDer_sum_smul_Qdescbase {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (l : List (Fin (r - 1)))
    (a : AuxIdx r h D0 Dj → ℂ) :
    l.foldr (fun m Q => (eulerDer (fun i => (derVec b k L (ι m) i : ℚ)))^[t m] Q)
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * (l.map (fun m =>
              (gam b k L (ι m) (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t m))).prod) •
            Qdescbase h D0 Dj J lm t0 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih,
      iterate_eulerDer_sum_smul_Qdescbase]
    refine Finset.sum_congr rfl fun lm _ => ?_
    congr 1
    ring

/-! ## `∂/∂Y₀` on the descended summands -/

/-- `∂/∂Y₀` is `ℂ`-linear on finite sums of scalar multiples. -/
lemma pderiv0_sum_smul {r : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (P : ι → MvPolynomial (Fin (r + 1)) ℂ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1))) (∑ i ∈ s, a i • P i)
      = ∑ i ∈ s, a i • (MvPolynomial.pderiv (0 : Fin (r + 1))) (P i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul])

/-- Iterated `∂/∂Y₀` on a finite sum of scalar multiples. -/
lemma pderiv0_pow_sum_smul {r : ℕ} (kk : ℕ) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (P : ι → MvPolynomial (Fin (r + 1)) ℂ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[kk] (∑ i ∈ s, a i • P i)
      = ∑ i ∈ s, a i • (MvPolynomial.pderiv (0 : Fin (r + 1)))^[kk] (P i) := by
  induction kk with
  | zero => simp
  | succ kk ih =>
    rw [Function.iterate_succ_apply', ih, pderiv0_sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply']

/-- The Hasse-derivative composition identity, evaluated at `Z` (the scalar is a natural
number cast to `ℂ`, so that it can be combined with the other complex coefficients). -/
lemma aeval_hasseDeriv_comp {r : ℕ} (Z : MvPolynomial (Fin (r + 1)) ℂ) (q : Polynomial ℚ)
    (kk l : ℕ) :
    Polynomial.aeval Z (Polynomial.hasseDeriv kk (Polynomial.hasseDeriv l q))
      = ((Nat.choose (kk + l) kk : ℕ) : ℂ) •
          Polynomial.aeval Z (Polynomial.hasseDeriv (kk + l) q) := by
  have hcomp : Polynomial.hasseDeriv kk (Polynomial.hasseDeriv l q)
      = ((Nat.choose (kk + l) kk : ℕ) : ℚ) • Polynomial.hasseDeriv (kk + l) q := by
    have h := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R := ℚ) kk l) q
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [h]
    exact (Nat.cast_smul_eq_nsmul ℚ ((kk + l).choose kk)
      (Polynomial.hasseDeriv (kk + l) q)).symm
  rw [hcomp, map_smul (Polynomial.aeval Z), rat_smul_eq_complex_smul]
  congr 1

/-- `∂/∂Y₀` iterated on a single descended summand: the two Hasse derivatives combine, and the
descended `Y₀`-variable contributes the factor `(2^{-J})^k`. -/
lemma pderiv0_pow_Qdescbase_gen {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (J : ℕ)
    (lm : AuxIdx r h D0 Dj) (t0'' kk : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[kk] (Qdescbase h D0 Dj J lm t0'')
      = ((kk.factorial : ℂ) * (((2 : ℂ) ^ J)⁻¹) ^ kk
            * ((Nat.choose (kk + t0'') kk : ℕ) : ℂ)) •
          Qdescbase h D0 Dj J lm (kk + t0'') := by
  have hM : (MvPolynomial.pderiv (0 : Fin (r + 1)))
      (dymon J (fun j => (lm.2.2 j : ℕ))) = 0 :=
    pderiv_zero_ymon _
  rw [Qdescbase, pderiv0_pow_mul_of_eq_zero kk hM, dy0part, pderiv0_pow_aeval_scaled,
    aeval_hasseDeriv_comp, smul_smul, smul_mul_assoc]
  simp only [Qdescbase, dy0part, dymon]

/-- Iterated `∂/∂Y₀` on a `ℂ`-linear combination of descended summands. -/
lemma pderiv0_pow_sum_smul_Qdescbase_gen {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (J : ℕ)
    (t0'' kk : ℕ) (a : AuxIdx r h D0 Dj → ℂ) :
    (MvPolynomial.pderiv (0 : Fin (r + 1)))^[kk]
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0'')
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * ((kk.factorial : ℂ) * (((2 : ℂ) ^ J)⁻¹) ^ kk
            * ((Nat.choose (kk + t0'') kk : ℕ) : ℂ))) •
          Qdescbase h D0 Dj J lm (kk + t0'') := by
  rw [pderiv0_pow_sum_smul]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [pderiv0_pow_Qdescbase_gen, smul_smul]

/-! ## The eigenvalue as an affine function of `γ(λ)` -/

/-- If `λᵢ ≡ μᵢ (mod 2^J)` for every `i`, then `γ(⌊λ/2^J⌋) = (γ(λ) − γ(μ))/2^J`:  the eigenvalue
of the Euler operator on the descended monomial is an affine function of `γ(λ)` with
`λ`-independent coefficients. -/
lemma gam_div_pow_eq {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (j : Fin n) (μ lam : Fin r → ℕ) (J : ℕ) (hlam : ∀ i, lam i % 2 ^ J = μ i) :
    gam b k L j (fun i => lam i / 2 ^ J)
      = (gam b k L j lam - gam b k L j μ) * (((2 : ℂ) ^ J)⁻¹) := by
  have hterm : ∀ i : Fin r, (((lam i / 2 ^ J : ℕ)) : ℂ)
      = (((lam i : ℕ) : ℂ) - ((μ i : ℕ) : ℂ)) * (((2 : ℂ) ^ J)⁻¹) := by
    intro i
    have hd := Nat.div_add_mod (lam i) (2 ^ J)
    rw [hlam i] at hd
    have hcast : ((2 : ℂ) ^ J) * (((lam i / 2 ^ J : ℕ)) : ℂ) + ((μ i : ℕ) : ℂ)
        = ((lam i : ℕ) : ℂ) := by
      have h := congrArg (fun t : ℕ => (t : ℂ)) hd
      push_cast at h
      simpa using h
    have h2 : ((2 : ℂ) ^ J) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub : ((lam i : ℕ) : ℂ) - ((μ i : ℕ) : ℂ)
        = ((2 : ℂ) ^ J) * (((lam i / 2 ^ J : ℕ)) : ℂ) := by
      rw [← hcast]; ring
    rw [hsub, mul_comm (((2 : ℂ) ^ J)), mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have hcoe : ∀ i : Fin r, (((derVec b k L j i : ℚ) : ℂ) * (((lam i / 2 ^ J : ℕ)) : ℂ))
      = ((((derVec b k L j i : ℚ) : ℂ) * ((lam i : ℕ) : ℂ)
          - ((derVec b k L j i : ℚ) : ℂ) * ((μ i : ℕ) : ℂ)) * (((2 : ℂ) ^ J)⁻¹)) := by
    intro i
    rw [hterm i]
    ring
  rw [gam_eq_gammaOf_apply, gam_eq_gammaOf_apply, gam_eq_gammaOf_apply]
  simp only [gammaOf]
  rw [Finset.sum_congr rfl (fun i _ => hcoe i)]
  rw [show (∑ i : Fin r, ((((derVec b k L j i : ℚ) : ℂ) * ((lam i : ℕ) : ℂ)
        - ((derVec b k L j i : ℚ) : ℂ) * ((μ i : ℕ) : ℂ)) * (((2 : ℂ) ^ J)⁻¹)))
      = ∑ i : Fin r, ((((derVec b k L j i : ℚ) : ℂ) * ((lam i : ℕ) : ℂ)) * (((2 : ℂ) ^ J)⁻¹)
        - (((derVec b k L j i : ℚ) : ℂ) * ((μ i : ℕ) : ℂ)) * (((2 : ℂ) ^ J)⁻¹))
    from Finset.sum_congr rfl (fun i _ => by ring)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sub_mul]

/-! ## `Qdesc` as a combination of the `Qdescbase` -/

/-- `Qdesc` is the `ℂ`-linear combination of the `Qdescbase h D0 Dj J lm t0` over the `lm` whose
residue is `μ`, with coefficient `φ(p_lm)∏_m Δ(γ_m(λ);t_m)·u(h)^{t₀}`. -/
lemma Qdesc_eq_sum_Qdescbase {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) :
    Qdesc φ b k L ι h D0 Dj p J μ t0 t
      = ∑ lm : AuxIdx r h D0 Dj,
          (if ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j then
            φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm h : ℂ) ^ t0
           else 0) • Qdescbase h D0 Dj J lm t0 := by
  simp only [Qdesc, Qdescbase, dy0part, dymon, ymon, MvPolynomial.C_mul']
  refine Finset.sum_congr rfl fun lm _ => ?_
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc, if_pos hc, smul_mul_assoc]
  · rw [if_neg hc, if_neg hc, zero_smul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.applyDer_Qdesc_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `applyDer_Qdesc_span`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

set_option maxHeartbeats 1000000

/-- BW L6 and L7 at level `J` (§16, p. 46–47, 56–57): `∂₀^{t₀}∏∂*^{t_m}` applied to `Q^{(J)}(·; t₀'', t'')` is a combination of the `Q^{(J)}(·; t₀+t₀'', t')` with `Σt' ≤ Σt + Σt''`. On `Y^{⌊λ/2^J⌋}` the Euler operator has eigenvalue `(γ(λ) − γ(μ))/2^J`, degree 1 in `γ(λ)`, and `γ^a Π(t'')` lies in the span of the `Π(t')`, `|t'| ≤ |a| + |t''|` (§12 basis property); `∂₀` acts on the `Θ` factor by a λ-independent scalar. Generalises H3's `applyDer_Qpoly_span` (reuse `Delta_pow_expansion`, `eulerDer_*`). -/
theorem applyDer_Qdesc_span {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (t0'' : ℕ) (t'' : Fin (r - 1) → ℕ) :
    ∃ cc : (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1)) → ℂ,
      applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) t0 t
          (Qdesc φ b k L ι h D0 Dj p J μ t0'' t'')
        = ∑ t' ∈ (Finset.univ.filter
              (fun t' : Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1) =>
                ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m)),
            cc t' • Qdesc φ b k L ι h D0 Dj p J μ (t0 + t0'') (fun m => (t' m : ℕ)) := by
  classical
  -- the per-coordinate expansion of `Δ(z;t'')·(2^{-J}(z-γ(μ)))^{t}`
  have hexp : ∀ m : Fin (r - 1), ∃ bm : ℕ → ℂ,
      (∀ e, t m + t'' m < e → bm e = 0) ∧
      (∀ z : ℂ, Delta z (t'' m)
          * ((((2 : ℂ) ^ J)⁻¹) * z
              + (-(gam b k L (ι m) (fun i => μ i)) * (((2 : ℂ) ^ J)⁻¹))) ^ (t m)
          = ∑ e ∈ Finset.range (t m + t'' m + 1), bm e * Delta z e) :=
    fun m => Delta_mul_affine_pow_expansion (t m) (t'' m) (((2 : ℂ) ^ J)⁻¹)
      (-(gam b k L (ι m) (fun i => μ i)) * (((2 : ℂ) ^ J)⁻¹))
  choose β hβ using hexp
  -- the scalar multiplying the descended summands in the answer
  set K : ℂ := (ulcm h : ℂ) ^ t0'' * (((ulcm h : ℂ) ^ (t0 + t0''))⁻¹)
      * ((t0.factorial : ℂ) * (((2 : ℂ) ^ J)⁻¹) ^ t0
          * ((Nat.choose (t0 + t0'') t0 : ℕ) : ℂ)) with hK
  refine ⟨fun t' => K * ∏ m, β m (t' m), ?_⟩
  show applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) t0 t
        (Qdesc φ b k L ι h D0 Dj p J μ t0'' t'')
      = ∑ t' ∈ (Finset.univ.filter
            (fun t' : Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1) =>
              ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m)),
          (K * ∏ m, β m (t' m)) •
            Qdesc φ b k L ι h D0 Dj p J μ (t0 + t0'') (fun m => (t' m : ℕ))
  -- ### expand the right-hand side into a sum over `lm`
  have hQ' : ∀ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
      (K * ∏ m, β m (t' m)) •
          Qdesc φ b k L ι h D0 Dj p J μ (t0 + t0'') (fun m => (t' m : ℕ))
        = ∑ lm : AuxIdx r h D0 Dj,
            ((K * ∏ m, β m (t' m))
              * (if ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j then
                  φ (p lm)
                    * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ)))
                    * (ulcm h : ℂ) ^ (t0 + t0'') else 0)) •
              Qdescbase h D0 Dj J lm (t0 + t0'') := by
    intro t' _
    rw [Qdesc_eq_sum_Qdescbase, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun lm _ => by rw [smul_smul])
  rw [Finset.sum_congr rfl hQ', Finset.sum_comm]
  -- ### expand the left-hand side into a sum over `lm`
  rw [applyDer, Qdesc_eq_sum_Qdescbase, foldr_eulerDer_sum_smul_Qdescbase]
  simp only [finRange_map_prod]
  rw [pderiv0_pow_sum_smul_Qdescbase_gen]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  rw [← Finset.sum_smul]
  congr 1
  -- ### the scalar identity, for each `lm`
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · simp only [if_pos hc]
    -- `γ(⌊λ/2^J⌋)` is an affine function of `γ(λ)`
    have hrel : ∀ m : Fin (r - 1), gam b k L (ι m) (fun i => (lm.2.2 i : ℕ) / 2 ^ J)
        = (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ)) - gam b k L (ι m) (fun i => μ i)) * (((2 : ℂ) ^ J)⁻¹) :=
      fun m => gam_div_pow_eq b k L (ι m) μ (fun i => (lm.2.2 i : ℕ)) J hc
    -- the box identity of the sibling lemma
    have hbox := sum_box_prod_beta_Delta t t'' β (fun m => (hβ m).1)
      (fun m => gam b k L (ι m) (fun i => (lm.2.2 i : ℕ)))
    -- the per-coordinate expansion
    have hper : ∀ m : Fin (r - 1),
        (∑ e ∈ Finset.range (t m + t'' m + 1), β m e * Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) e)
          = Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t'' m) * (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ) / 2 ^ J)) ^ (t m) := by
      intro m
      rw [← (hβ m).2 (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ)))]
      have hbase : (((2 : ℂ) ^ J)⁻¹) * (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ)))
            + (-(gam b k L (ι m) (fun i => μ i)) * (((2 : ℂ) ^ J)⁻¹))
          = gam b k L (ι m) (fun i => (lm.2.2 i : ℕ) / 2 ^ J) := by
        rw [hrel m]; ring
      rw [hbase]
    have hbox' : (∑ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
          (∏ m, β m (t' m)) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ))))
        = ∏ m, (Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t'' m) * (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ) / 2 ^ J)) ^ (t m)) := by
      have h1 : (∑ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
            (∏ m, β m (t' m)) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ))))
          = ∑ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m), ∏ m, β m (t' m) * Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ)) :=
        Finset.sum_congr rfl (fun t' _ => (Finset.prod_mul_distrib).symm)
      rw [h1, hbox]
      exact Finset.prod_congr rfl (fun m _ => hper m)
    have hS : (∑ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
          (K * ∏ m, β m (t' m))
            * (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ)))
                * (ulcm h : ℂ) ^ (t0 + t0'')))
        = ∑ t' ∈ (Finset.univ : Finset (Fin (r - 1) → Fin ((∑ m, t m) + (∑ m, t'' m) + 1))).filter
        (fun t' => ∑ m, (t' m : ℕ) ≤ ∑ m, t m + ∑ m, t'' m),
          (K * (φ (p lm) * (ulcm h : ℂ) ^ (t0 + t0'')))
            * ((∏ m, β m (t' m)) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) ((t' m : ℕ)))) := by
      refine Finset.sum_congr rfl (fun t' _ => ?_)
      ring
    rw [hS]
    rw [← Finset.mul_sum]
    rw [hbox']
    rw [Finset.prod_mul_distrib]
    have hU : (ulcm h : ℂ) ≠ 0 := by
      have := ulcm_ne_zero h
      exact_mod_cast this
    have hUp : ((ulcm h : ℂ) ^ (t0 + t0'')) ≠ 0 := pow_ne_zero _ hU
    rw [hK]
    field_simp [hUp]
  · simp only [if_neg hc]
    rw [Finset.sum_congr rfl (fun t' _ => mul_zero (K * ∏ m, β m (t' m)))]
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_l_vanish_n_red -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # `est21_l_vanish_n`: the `n`-operator family of the BW §16–17 chain rule

BW's chain rule `f^{(t')}(z;t'') = ∂₀^{t'_0}(b_n∂_1)^{t'_1}⋯(b_n∂_{n−1})^{t'_{n−1}} f` uses the
*`n`-operator* family `∂*_i = eulerDer (derVec b k L i)`, `i : Fin n`, whereas the descended
auxiliary polynomial `Q^{(J)}` is built from the `ι`-family `∂*_{ι m}`, `m : Fin (r-1)`
(`est21_l_vanish`).

Here we prove that the `lamP`-values of the `n`-family derivatives `∂₀^{a}∏_i(∂*_i)^{t'_i}Q^{(J)}`
vanish as soon as all twists of `Q^{(J)}` of order `≤ Tp + Tpp` do.

The mechanism: every `derVec b k L i` is a `ℚ`-combination of the `derVec b k L (ι m)`
(`derVec_mem_span_iota`). On a descended summand `Qdescbase J lm` the Euler operator `∂*_i` acts by
the scalar eigenvalue `γ_i(λ/2^J)`, and this eigenvalue is the corresponding `ℚ`-combination of the
`γ_{ι m}(λ/2^J)`. Expanding the resulting product of powers of linear forms in the monomial basis
(`linForm_pow_expand`) writes `∏_i (∂*_i)^{t'_i}` as a finite `ℂ`-combination of the `ι`-monomials
`∏_m (∂*_{ι m})^{d_m}` with `∑_m d_m ≤ ∑_i t'_i`; each of these is handled by
`est21_l_vanish_iota`, whose order hypothesis is implied by `hord`. -/

namespace Work.BW

open MvPolynomial

/-! ## The `n`-family of Euler derivations on the descended summands -/

/-- `eulerDer` on a `ℂ`-linear combination of descended summands, for an arbitrary row `i : Fin n`. -/
lemma eulerDer_sum_smul_Qdescbase_n {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J : ℕ) (t0 : ℕ) (hm : Fin n) (a : AuxIdx r h D0 Dj → ℂ) :
    eulerDer (fun i => (derVec b k L hm i : ℚ))
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * gam b k L hm (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) •
            Qdescbase h D0 Dj J lm t0 := by
  rw [eulerDer_sum]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [eulerDer_smul, eulerDer_Qdescbase, ← smul_mul_assoc, MvPolynomial.smul_eq_C_mul,
    ← MvPolynomial.C_mul, MvPolynomial.C_mul']

/-- Iterating the previous lemma. -/
lemma iterate_eulerDer_sum_smul_Qdescbase_n {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J : ℕ) (t0 : ℕ) (hm : Fin n) (kk : ℕ) (a : AuxIdx r h D0 Dj → ℂ) :
    ((eulerDer (fun i => (derVec b k L hm i : ℚ)))^[kk])
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * (gam b k L hm (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ kk) •
            Qdescbase h D0 Dj J lm t0 := by
  induction kk with
  | zero => simp
  | succ kk ih =>
    rw [Function.iterate_succ_apply', ih, eulerDer_sum_smul_Qdescbase_n]
    refine Finset.sum_congr rfl fun lm _ => ?_
    rw [pow_succ, mul_assoc]

/-- Iterating along a list of `n`-indices: the `l`-fold Euler differentiation multiplies the
coefficient of `Qdescbase lm` by the product of the eigenvalues. -/
lemma foldr_eulerDer_sum_smul_Qdescbase_n {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J : ℕ) (t0 : ℕ) (t : Fin n → ℕ) (l : List (Fin n)) (a : AuxIdx r h D0 Dj → ℂ) :
    l.foldr (fun i Q => (eulerDer (fun j => (derVec b k L i j : ℚ)))^[t i] Q)
        (∑ lm : AuxIdx r h D0 Dj, a lm • Qdescbase h D0 Dj J lm t0)
      = ∑ lm : AuxIdx r h D0 Dj,
          (a lm * (l.map (fun i =>
              (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t i))).prod) •
            Qdescbase h D0 Dj J lm t0 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih,
      iterate_eulerDer_sum_smul_Qdescbase_n]
    refine Finset.sum_congr rfl fun lm _ => ?_
    congr 1
    ring

/-! ## `gammaOf` is linear in the coefficient vector -/

/-- `gammaOf` is linear in the coefficient vector. -/
lemma gammaOf_sum_mul {r p : ℕ} (q : Fin p → ℚ) (E : Fin p → Fin r → ℚ) (e : Fin r → ℕ) :
    gammaOf (fun l => ∑ m, q m * E m l) e = ∑ m, (q m : ℂ) * gammaOf (E m) e := by
  simp only [gammaOf]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The eigenvalue `γ_i(λ)` of `∂*_i` is the corresponding `ℚ`-combination of the eigenvalues
`γ_{ι m}(λ)` of the `ι`-family. -/
lemma gam_eq_sum_gam_of {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) (c : Fin n → Fin (r - 1) → ℚ) (i : Fin n) (e : Fin r → ℕ)
    (hc : ∀ l, (derVec b k L i l : ℚ) = ∑ m, c i m * (derVec b k L (ι m) l : ℚ)) :
    gam b k L i e = ∑ m, (c i m : ℂ) * gam b k L (ι m) e := by
  rw [gam_eq_gammaOf_apply]
  rw [show (fun l => (derVec b k L i l : ℚ))
        = fun l => ∑ m, c i m * (derVec b k L (ι m) l : ℚ) from funext hc]
  rw [gammaOf_sum_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [gam_eq_gammaOf_apply]

/-! ## Multinomial expansion of a product of powers of linear forms -/

/-- Multinomial expansion of a product of powers of linear forms in the monomial basis of
`ℂ[x_0,…,x_{p-1}]`: there is a coefficient family `cc` on exponent vectors, supported in total
degree `≤ ∑ i, t i`, such that for every point `x : Fin p → ℂ` the product
`∏ i, (∑ m, q i m * x m)^{t i}` equals the finite monomial sum `∑ d, cc d * ∏ m, x m ^ (d m)`. -/
theorem linForm_pow_expand (p n : ℕ) (q : Fin n → Fin p → ℂ) (t : Fin n → ℕ) :
    ∃ cc : (Fin p → ℕ) → ℂ,
      (∀ d, ∑ i, t i < ∑ m, d m → cc d = 0) ∧
      ∀ x : Fin p → ℂ,
        ∏ i, (∑ m, q i m * x m) ^ (t i)
          = ∑ d ∈ Fintype.piFinset (fun _ : Fin p => Finset.range (∑ i, t i + 1)),
              cc d * ∏ m, (x m) ^ (d m) := by
  classical
  set Ψ : MvPolynomial (Fin p) ℂ :=
    ∏ i, (∑ m, MvPolynomial.C (q i m) * MvPolynomial.X m) ^ (t i) with hΨ
  -- `Ψ` is homogeneous of degree `∑ i, t i`
  have hhom : Ψ.IsHomogeneous (∑ i, t i) := by
    rw [hΨ, show (∑ i, t i) = ∑ i ∈ (Finset.univ : Finset (Fin n)), 1 * t i by simp]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => ?_)
    exact (MvPolynomial.IsHomogeneous.sum _ _ 1
      (fun m _ => MvPolynomial.isHomogeneous_C_mul_X (q i m) m)).pow (t i)
  -- evaluating `Ψ` at `x` gives the left-hand side
  have hLHS : ∀ x : Fin p → ℂ,
      MvPolynomial.eval x Ψ = ∏ i, (∑ m, q i m * x m) ^ (t i) := by
    intro x
    rw [hΨ]
    simp only [map_prod, map_pow, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine ⟨fun d => Ψ.coeff (Finsupp.equivFunOnFinite.symm d), ?_, ?_⟩
  · -- the support condition is the total-degree bound
    intro d hd
    refine MvPolynomial.IsHomogeneous.coeff_eq_zero hhom ?_
    rw [Finsupp.degree_eq_sum]
    intro hc
    have h2 : (∑ m, (Finsupp.equivFunOnFinite.symm d) m) = ∑ m, d m :=
      Finset.sum_congr rfl fun m _ => by rw [Finsupp.coe_equivFunOnFinite_symm]
    omega
  · intro x
    rw [← hLHS x, MvPolynomial.eval_eq' x Ψ]
    set box : Finset (Fin p → ℕ) :=
      Fintype.piFinset (fun _ : Fin p => Finset.range (∑ i, t i + 1)) with hbox
    have himg : Ψ.support.image (⇑Finsupp.equivFunOnFinite) ⊆ box := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rw [hbox, Fintype.mem_piFinset]
      intro m
      have h4 : e m ≤ ∑ i, t i := by
        have h2 : e.degree ≤ Ψ.totalDegree := by
          have hsum : e.sum (fun _ e => e) = ∑ i, e i :=
            Finsupp.sum_fintype e (fun _ e => e) (fun i => rfl)
          rw [Finsupp.degree_eq_sum, ← hsum]
          exact MvPolynomial.le_totalDegree he
        calc e m ≤ e.degree := Finsupp.le_degree m e
          _ ≤ Ψ.totalDegree := h2
          _ ≤ ∑ i, t i := hhom.totalDegree_le
      have h5 : (Finsupp.equivFunOnFinite e) m = e m := Finsupp.equivFunOnFinite_apply e m
      exact Finset.mem_range.mpr (by omega)
    have hzero : ∀ d ∈ box, d ∉ Ψ.support.image (⇑Finsupp.equivFunOnFinite) →
        Ψ.coeff (Finsupp.equivFunOnFinite.symm d) * ∏ m, (x m) ^ (d m) = 0 := by
      intro d _ hd
      have hnot : Finsupp.equivFunOnFinite.symm d ∉ Ψ.support := by
        intro hmem
        exact hd (Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm d, hmem,
          Finsupp.equivFunOnFinite.apply_symm_apply d⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have hkey : (∑ e ∈ Ψ.support, Ψ.coeff e * ∏ m, (x m) ^ (e m))
        = ∑ e ∈ Ψ.support,
            Ψ.coeff (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite e))
              * ∏ m, (x m) ^ ((Finsupp.equivFunOnFinite e) m) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finsupp.equivFunOnFinite.symm_apply_apply]
      refine congrArg (fun t : ℂ => Ψ.coeff e * t) ?_
      refine Finset.prod_congr rfl fun m _ => ?_
      exact congrArg (fun c : ℕ => (x m) ^ c) (Finsupp.equivFunOnFinite_apply e m).symm
    rw [hkey, ← Finset.sum_image (s := Ψ.support) (g := (⇑Finsupp.equivFunOnFinite))
      (f := fun d => Ψ.coeff (Finsupp.equivFunOnFinite.symm d) * ∏ m, (x m) ^ (d m))
      Finsupp.equivFunOnFinite.injective.injOn]
    exact Finset.sum_subset himg hzero

/-! ## `∂₀^{a}∏(∂*)^{t}` on the descended polynomial -/

/-- `∂₀^{a}∏_{i:Fin n}(∂*_i)^{t'_i} Q^{(J)}(·;t₀,t)` as an explicit `ℂ`-linear combination of the
descended summands `Qdescbase J lm (a+t₀)`: the eigenvalue of `∂*_i` on the `lm`-summand is
`γ_i(⌊λ/2^J⌋)`, and `∂₀^{a}` contributes `a!(2^{-J})^a·binom(a+t₀,a)` and raises `t₀` to `t₀+a`. -/
lemma applyDer_n_Qdesc_eq_sum {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (a : ℕ) (t' : Fin n → ℕ) :
    applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (Qdesc φ b k L ι h D0 Dj p J μ t0 t)
      = ∑ lm : AuxIdx r h D0 Dj,
          ((if ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j then
              φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
                * (ulcm h : ℂ) ^ t0 else 0)
            * (∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))
            * ((a.factorial : ℂ) * (((2 : ℂ) ^ J)⁻¹) ^ a * ((Nat.choose (a + t0) a : ℕ) : ℂ)))
          • Qdescbase h D0 Dj J lm (a + t0) := by
  rw [applyDer, Qdesc_eq_sum_Qdescbase, foldr_eulerDer_sum_smul_Qdescbase_n,
    pderiv0_pow_sum_smul_Qdescbase_gen]
  simp only [finRange_map_prod]

/-- The same for the `ι`-family. -/
lemma applyDer_iota_Qdesc_eq_sum {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (a : ℕ) (d : Fin (r - 1) → ℕ) :
    applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) a d (Qdesc φ b k L ι h D0 Dj p J μ t0 t)
      = ∑ lm : AuxIdx r h D0 Dj,
          ((if ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j then
              φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
                * (ulcm h : ℂ) ^ t0 else 0)
            * (∏ m, (gam b k L (ι m) (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (d m))
            * ((a.factorial : ℂ) * (((2 : ℂ) ^ J)⁻¹) ^ a * ((Nat.choose (a + t0) a : ℕ) : ℂ)))
          • Qdescbase h D0 Dj J lm (a + t0) := by
  rw [applyDer, Qdesc_eq_sum_Qdescbase, foldr_eulerDer_sum_smul_Qdescbase,
    pderiv0_pow_sum_smul_Qdescbase_gen]
  simp only [finRange_map_prod]

/-! ## The `n`-family as a combination of `ι`-monomials -/

/-- **The reduction of the `n`-family to the `ι`-family.**  With `c` the coefficients of the
`derVec b k L i` in the basis of the `derVec b k L (ι m)`, the `n`-derivative
`∂₀^{a}∏_i(∂*_i)^{t'_i}Q^{(J)}(·;t₀,t)` is a finite `ℂ`-combination of the `ι`-derivatives
`∂₀^{a}∏_m(∂*_{ι m})^{d_m}Q^{(J)}(·;t₀,t)` with `∑_m d_m ≤ ∑_i t'_i`. -/
lemma applyDer_n_Qdesc_eq_sum_iota {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (a : ℕ) (t' : Fin n → ℕ) (c : Fin n → Fin (r - 1) → ℚ)
    (hc : ∀ i l, (derVec b k L i l : ℚ) = ∑ m, c i m * (derVec b k L (ι m) l : ℚ)) :
    ∃ cc : (Fin (r - 1) → ℕ) → ℂ,
      (∀ d, ∑ i, t' i < ∑ m, d m → cc d = 0) ∧
      applyDer (fun i j => (derVec b k L i j : ℚ)) a t'
          (Qdesc φ b k L ι h D0 Dj p J μ t0 t)
        = ∑ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) => Finset.range (∑ i, t' i + 1)),
            cc d • applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) a d
              (Qdesc φ b k L ι h D0 Dj p J μ t0 t) := by
  classical
  obtain ⟨cc, hcc0, hcc⟩ := linForm_pow_expand (r - 1) n (fun i m => (c i m : ℂ)) t'
  refine ⟨cc, hcc0, ?_⟩
  rw [applyDer_n_Qdesc_eq_sum φ b k L ι h D0 Dj p J μ t0 t a t']
  have hstep : ∀ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) => Finset.range (∑ i, t' i + 1)),
      cc d • applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) a d
          (Qdesc φ b k L ι h D0 Dj p J μ t0 t)
        = ∑ lm : AuxIdx r h D0 Dj,
            (cc d * ((if ∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j then
                φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
                  * (ulcm h : ℂ) ^ t0 else 0)
              * (∏ m, (gam b k L (ι m) (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (d m))
              * ((a.factorial : ℂ) * (((2 : ℂ) ^ J)⁻¹) ^ a
                  * ((Nat.choose (a + t0) a : ℕ) : ℂ)))) •
              Qdescbase h D0 Dj J lm (a + t0) := by
    intro d _
    rw [applyDer_iota_Qdesc_eq_sum φ b k L ι h D0 Dj p J μ t0 t a d, Finset.smul_sum]
    exact Finset.sum_congr rfl fun lm _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (fun t : ℂ => t • Qdescbase h D0 Dj J lm (a + t0)) ?_
  -- the scalar identity, summand by summand
  have hgam : ∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i)
      = ∑ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) => Finset.range (∑ i, t' i + 1)),
          cc d * ∏ m, (gam b k L (ι m) (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (d m) := by
    rw [← hcc (fun m => gam b k L (ι m) (fun j => (lm.2.2 j : ℕ) / 2 ^ J))]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (fun z : ℂ => z ^ (t' i)) (gam_eq_sum_gam_of b k L ι c i _ (hc i))
  rw [hgam, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ## `fAt` is linear in the polynomial -/

lemma fAt_sum_red {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) {ι' : Type*} (s : Finset ι')
    (f : ι' → MvPolynomial (Fin (r + 1)) ℂ) :
    fAt ℓ (∑ i ∈ s, f i) z = ∑ i ∈ s, fAt ℓ (f i) z := by
  simp only [fAt, MvPolynomial.eval_sum]

lemma fAt_smul_red {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (w : ℂ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) :
    fAt ℓ (w • P) z = w * fAt ℓ P z := by
  simp only [fAt, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-! ## Vanishing for the `ι`-family -/

/-- BW §16/§17 (p. 47–49), `g^{(t')}(l;t'') = 0` for the `ι`-operator family: if all twists of
`Q^{(J)}` of order `≤ Tp + Tpp` vanish at the `lamP`-point `l`, then so does
`∂₀^{a}∏_{m}(∂*_{ι m})^{t'_m} Q^{(J)}(·;t₀,t)` whenever `t₀ + a + Σt' + Σt ≤ Tp + Tpp`.
`applyDer_Qdesc_span` writes the derivative as a `ℂ`-combination of the twists
`Q^{(J)}(·;t₀+a,t''')` with `Σt''' ≤ Σt + Σt'`; each of those is killed by `hvan`. -/
theorem est21_l_vanish_iota {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (Tp Tpp : ℝ) (l : ℂ)
    (hvan : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ), ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ Tp + Tpp →
      acg φ α b k L ι v σ p J μ t0' t' l = 0)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (a : ℕ) (t' : Fin (r - 1) → ℕ)
    (hord : ((t0 + a + ∑ m, t' m + ∑ m, t m : ℕ) : ℝ) ≤ Tp + Tpp) :
    fAt (fun j => lamP φ α v L j)
      (applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) l = 0 := by
  classical
  obtain ⟨cc, hcc⟩ := applyDer_Qdesc_span φ b k L ι (acH K b v) (pD0 r (dK K) σ)
    (pDj r (dK K) σ) p J μ a t' t0 t
  rw [hcc, fAt_sum_red]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [fAt_smul_red]
  have hle : (∑ m, (u m : ℕ)) ≤ ∑ m, t' m + ∑ m, t m := (Finset.mem_filter.mp hu).2
  have hbound : (((a + t0) + ∑ m, (u m : ℕ) : ℕ) : ℝ) ≤ Tp + Tpp := by
    have h2 : a + t0 + ∑ m, (u m : ℕ) ≤ t0 + a + ∑ m, t' m + ∑ m, t m := by omega
    exact le_trans (by exact_mod_cast h2) hord
  have hv : fAt (fun j => lamP φ α v L j)
      (QJ φ b k L ι v σ p J μ (a + t0) (fun m => (u m : ℕ))) l = 0 :=
    hvan (a + t0) (fun m => (u m : ℕ)) hbound
  rw [hv, mul_zero]

/-- BW (1993) §17, p. 49, the `n`-operator family: the `lamP`-value at `l` of
`∂₀^a ∏ᵢ (∂*_i)^{t'_i} Q^{(J)}(·;t0,t)` (`∂*_i = eulerDer (derVec b k L i ·)`, all `n` coordinate
operators, as produced by BW's chain rule) vanishes whenever the total order
`t0 + a + Σt' + Σt ≤ T' + T''`.  Reduction to the proved `est21_l_vanish` (the `ι`-family):
`derVec_mem_span_iota` writes each coefficient vector `derVec b k L i (·)` as a ℚ-combination of the
`r−1` vectors `derVec b k L (ι m) (·)`, so each `eulerDer (derVec b k L i ·)` is a ℂ-combination of
the `eulerDer (derVec b k L (ι m) ·)`; expanding the operator monomial gives a ℂ-linear combination
of `ι`-monomials of the same total order `Σt'`, each of which has `lamP`-value `0` by
`est21_l_vanish`.  (The sibling node `BW/est21_l_vanish_n` states the same thing and is proved, but
its module clashes with `Submission.Work.BW.taylorC_aux` on the declaration name `Work.BW.fAt_sum`,
so the live `est21_l` assembly uses this copy instead.) -/
theorem est21_l_vanish_n_red {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (Tp Tpp : ℝ) (l : ℂ)
    (hvan : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ), ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ Tp + Tpp →
      acg φ α b k L ι v σ p J μ t0' t' l = 0)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (a : ℕ) (t' : Fin n → ℕ)
    (hord : ((t0 + a + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) ≤ Tp + Tpp) :
    fAt (fun j => lamP φ α v L j)
      (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) l = 0 := by
  classical
  -- the coefficient vector of `derVec b k L i` in the span of the `derVec b k L (ι m)`
  have hspan : ∀ i : Fin n, ∃ c : Fin (r - 1) → ℚ,
      ∑ m, c m • (fun l => (derVec b k L (ι m) l : ℚ)) = (fun l => (derVec b k L i l : ℚ)) :=
    fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (derVec_mem_span_iota H.hBH H.hι H.hr i)
  choose c hc using hspan
  have hc' : ∀ i l, (derVec b k L i l : ℚ) = ∑ m, c i m * (derVec b k L (ι m) l : ℚ) := by
    intro i l
    have h := congrFun (hc i) l
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  obtain ⟨cc, hcc0, hmain⟩ := applyDer_n_Qdesc_eq_sum_iota φ b k L ι (acH K b v)
    (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t a t' c hc'
  have hgoal : fAt (fun j => lamP φ α v L j)
        (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) l
      = ∑ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) => Finset.range (∑ i, t' i + 1)),
          cc d * fAt (fun j => lamP φ α v L j)
            (applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) a d
              (QJ φ b k L ι v σ p J μ t0 t)) l := by
    rw [hmain, fAt_sum_red]
    exact Finset.sum_congr rfl fun d _ => fAt_smul_red _ _ _ _
  rw [hgoal]
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases hcd : cc d = 0
  · rw [hcd, zero_mul]
  · have hdle : (∑ m, d m) ≤ ∑ i, t' i := by
      by_contra hcon
      exact hcd (hcc0 d (not_le.mp hcon))
    have hord' : ((t0 + a + ∑ m, d m + ∑ m, t m : ℕ) : ℝ) ≤ Tp + Tpp := by
      have h2 : t0 + a + ∑ m, d m + ∑ m, t m ≤ t0 + a + ∑ i, t' i + ∑ m, t m := by omega
      exact le_trans (by exact_mod_cast h2) hord
    rw [est21_l_vanish_iota H J μ Tp Tpp l hvan t0 t a d hord', mul_zero]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est13_clean -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# BW (13) at descent level `J`

BW, Crelle 442 (1993), p. 43, equation (13); the level-`J` form is used on pp. 57–58.

`log|f^{(J)}(z)| ≤ ln(p) + hT* + 0·204(1/d)SD + 1·008·2^{-J}|z|D` for `t₀+⋯ ≤ T* ≤ T`.

We unfold `acf` into its sum over `AuxIdx` and bound each summand by

`‖φ (p λ)‖ · ‖∏_m Δ(γ_{ι m}(λ); t_m)‖ · u(h)^{t₀} · ‖Θ(2^{-J}z + λ_{-1}; h, λ₀+1, t₀)‖ · ‖∏_j e^{z M_j λ_j/2^J}‖`

via `est_Pi` (the `Δ`-product), `est_Theta_yu` (the `Θ`), `ulcm_le_three_pow` (the `u(h)^{t₀}`), the
§14 estimate `|∑ λ_j M_j| ≤ 1·001 D/2^J` (proved here from `BH` and (10)), and `num_13` for the
numerical bookkeeping (in particular the maximisation with `μ = 57rd`).
-/

namespace Work.BW

open MvPolynomial

/-! ### Evaluation of the descended summand -/

/-- Evaluating `aeval (C a * X₀ + C b) q` at the point `ptC ℓ z` gives `aeval (a*z+b) q`. -/
lemma bwDuplicate408_eval_aeval_scaled {r : ℕ} (ℓ : Fin r → ℂ) (z a b : ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ z)
        (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) q)
      = Polynomial.aeval (a * z + b) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_add,
      MvPolynomial.algebraMap_apply, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ptC, Fin.cons_zero]

/-- Evaluating `∏_j X_{j+1}^{λ_j}` at the point `ptC ℓ z` gives `∏_j (e^{zℓ_j})^{λ_j}`. -/
lemma bwDuplicate408_eval_prod_X_succ_ptC {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (lam : Fin r → ℕ) :
    MvPolynomial.eval (ptC ℓ z) (∏ j : Fin r, MvPolynomial.X j.succ ^ lam j)
      = ∏ j, (Complex.exp (z * ℓ j)) ^ lam j := by
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]; rfl)

/-- The value of the `Qdesc` summand at `ptC ℓ z`. -/
lemma bwDuplicate408_eval_Qdesc_summand {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ℓ : Fin r → ℂ) (z : ℂ) (lm : AuxIdx r h D0 Dj) :
    MvPolynomial.eval (ptC ℓ z)
        (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
      MvPolynomial.C (φ (p lm) *
          (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
        * Polynomial.aeval
            (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X 0 + MvPolynomial.C ((lm.1 : ℕ) : ℂ))
            (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1)))
        * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((lm.2.2 j : ℕ) / 2 ^ J) else 0) =
      (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
      φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0
        * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) h ((lm.2.1 : ℕ) + 1) t0
        * ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J) else 0) := by
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc, if_pos hc]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, bwDuplicate408_eval_aeval_scaled, bwDuplicate408_eval_prod_X_succ_ptC,
      Theta]
  · rw [if_neg hc, if_neg hc, map_zero]


/-! ### The Cauchy bound for `Θ`

BW's (13) needs `‖Θ(2^{-J}z + λ_{-1}; h, λ₀+1, t₀)‖ ≤ (e(2 + |z|/(2^J h)))^{h(λ₀+1)}` (p. 43:
`|Θ(z;t)| ≤ …(e(2+|z|/h))^{h(D₀+1)}`).  We obtain the base `2 + |z|/k` from Cauchy's estimate at
radius `1` (whence `|w| ≤ |z| + 1` on the circle) and `norm_Delta_le`. -/

/-- The `m`-th analytic derivative of the polynomial function of `P` is the formal `m`-th
derivative of `P`, evaluated at the point. -/
private lemma bwLocal408_iteratedDeriv_poly_eval (P : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => P.eval w) = fun w => (Polynomial.derivative^[m] P).eval w := by
  induction m with
  | zero => ext w; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext w
    simp

/-- **Cauchy's estimate at radius `1`.** Every Taylor coefficient of `P` at `z` is bounded by `C`,
provided `‖P‖ ≤ C` on the circle `‖w - z‖ = 1`. In particular the bound is uniform in `m`. -/
private lemma bwLocal408_norm_taylor_coeff_le (P : Polynomial ℂ) (m : ℕ) (z : ℂ) (C : ℝ)
    (hC : ∀ w ∈ Metric.sphere z 1, ‖P.eval w‖ ≤ C) :
    ‖(Polynomial.taylor z P).coeff m‖ ≤ C := by
  have hf : DiffContOnCl ℂ (fun w => P.eval w) (Metric.ball z 1) := P.differentiable.diffContOnCl
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (F := ℂ) m
    (by norm_num : (0:ℝ) < 1) hf hC
  have h3 : (Polynomial.derivative^[m] P).eval z
      = ((m.factorial : ℂ)) * (Polynomial.taylor z P).coeff m := by
    have h : (m.factorial • Polynomial.hasseDeriv m) P = Polynomial.derivative^[m] P :=
      congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) m) P
    rw [← h, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul, ← Polynomial.taylor_coeff]
  have hkey : (m.factorial : ℝ) * ‖(Polynomial.taylor z P).coeff m‖ ≤ (m.factorial : ℝ) * C := by
    have h := hcau
    rw [show iteratedDeriv m (fun w => P.eval w) z = (Polynomial.derivative^[m] P).eval z from
      congr_fun (bwLocal408_iteratedDeriv_poly_eval P m) z, h3, norm_mul, Complex.norm_natCast, one_pow,
      div_one] at h
    have hm1 : (1:ℝ) ≤ (m.factorial : ℝ) := by
      have := Nat.factorial_pos m
      exact_mod_cast this
    nlinarith [h, hm1]
  exact le_of_mul_le_mul_left hkey (by positivity : (0:ℝ) < (m.factorial : ℝ))

/-- `‖Θ(z;k,l,m)‖ ≤ (e(2 + |z|/k))^{kl}` for `k ≥ 1` (BW §12, p. 43). -/
theorem bwDuplicate408_Theta_bound (z : ℂ) (k l m : ℕ) (hk : 1 ≤ k) :
    ‖Theta z k l m‖ ≤ (Real.exp 1 * (2 + ‖z‖ / (k : ℝ))) ^ (k * l) := by
  rw [Theta_eq_taylor_coeff z k l m]
  refine bwLocal408_norm_taylor_coeff_le ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)) m z _ ?_
  intro w hw
  have hw' : ‖w - z‖ = 1 := by
    have h := Metric.mem_sphere.mp hw
    rwa [dist_eq_norm] at h
  have h1 : ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)).eval w = Delta w k ^ l := by
    rw [Polynomial.map_pow, Polynomial.eval_pow, Delta, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
  rw [h1]
  have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hkpos : (0:ℝ) < (k:ℝ) := lt_of_lt_of_le (by norm_num) hkR
  have hwz : ‖w‖ ≤ ‖z‖ + 1 := by
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ = ‖z‖ + 1 := by rw [hw']; ring
  have hbase : Real.exp 1 * (1 + ‖w‖ / (k:ℝ)) ≤ Real.exp 1 * (2 + ‖z‖ / (k:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
    have h3 : ‖w‖ / (k:ℝ) ≤ (‖z‖ + 1) / (k:ℝ) := div_le_div_of_nonneg_right hwz hkpos.le
    have h4 : (‖z‖ + 1) / (k:ℝ) ≤ 1 + ‖z‖ / (k:ℝ) := by
      rw [add_div]
      have h5 : (1:ℝ) / (k:ℝ) ≤ 1 := by
        rw [div_le_one hkpos]; exact hkR
      linarith
    linarith
  calc ‖Delta w k ^ l‖ = ‖Delta w k‖ ^ l := norm_pow _ _
    _ ≤ ((Real.exp 1 * (1 + ‖w‖ / (k:ℝ))) ^ k) ^ l :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_Delta_le w k) l
    _ = (Real.exp 1 * (1 + ‖w‖ / (k:ℝ))) ^ (k * l) := by rw [pow_mul]
    _ ≤ (Real.exp 1 * (2 + ‖z‖ / (k:ℝ))) ^ (k * l) :=
        pow_le_pow_left₀ (by positivity) hbase (k * l)

/-- The correction between the `3/M` form of the `Θ`-term and the `2/M` form of `num_13`:
`h(D₀+1)/(57rd) ≤ 0·0005·SD/d`. -/
lemma bwDuplicate408_est13_corr {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (h : ℝ) * ((pD0 r d σ : ℝ) + 1) / (57 * (r : ℝ) * (d : ℝ))
      ≤ 0.0005 * (1 / (d : ℝ)) * (pS r d h : ℝ) * pD r d σ := by
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD1 : (1:ℝ) ≤ pD r d σ := pD_ge_one hr hd σ hσ
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog : (1:ℝ) ≤ Real.log (2 * r * d) := by linarith [log_2rd_ge hr hd]
  have hD0 : (pD0 r d σ : ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)) := pD0_le hr hd σ hσ
  have hdec : (pD0 r d σ : ℝ) + 1 ≤ (r:ℝ) * pD r d σ / 2 + 1 := by
    have h : (r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)) ≤ (r:ℝ) * pD r d σ / 2 := by
      apply div_le_div_of_nonneg_left (by positivity)
      · norm_num
      · nlinarith
    linarith
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h : (2:ℝ)^2 ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
    calc (4:ℝ) = (2:ℝ)^2 := by norm_num
      _ ≤ (2:ℝ)^r := h
      _ ≤ (r:ℝ)^r := pow_le_pow_left₀ (by norm_num) hr2 r
  have hDbig : (3:ℝ) ≤ pD r d σ := by
    have hDlow : 2 * (r:ℝ)^r * 32 ^ (r+1) * d * Real.log (2*r*d) ≤ pD r d σ :=
      pD_low hr hd σ hσ
    have hlog : (4:ℝ)/3 ≤ Real.log (2*r*d) := log_2rd_ge hr hd
    have h32 : (32768:ℝ) ≤ 32 ^ (r+1) := by
      have h3 : 3 ≤ r + 1 := by omega
      have hh : (32:ℝ)^3 ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) h3
      norm_num at hh ⊢
      exact hh
    have hrr0 : (0:ℝ) ≤ (r:ℝ)^r := by positivity
    have h320 : (0:ℝ) ≤ 32^(r+1) := by positivity
    have hd0 : (0:ℝ) ≤ (d:ℝ) := by positivity
    have hl0 : (0:ℝ) ≤ Real.log (2*r*d) := le_of_lt (log_2rd_pos hr hd)
    have hA : (4:ℝ) * 32768 ≤ (r:ℝ)^r * 32^(r+1) := mul_le_mul hrr h32 (by norm_num) hrr0
    have hB : ((4:ℝ)*32768) * 1 ≤ ((r:ℝ)^r * 32^(r+1)) * d :=
      mul_le_mul hA hd1 (by norm_num) (by positivity)
    have hC : (((4:ℝ)*32768)*1) * (4/3) ≤ ((r:ℝ)^r * 32^(r+1) * d) * Real.log (2*r*d) :=
      mul_le_mul hB hlog (by norm_num) (by positivity)
    have hstep : (2:ℝ) * 4 * 32768 * 1 * (4/3) ≤ 2 * (r:ℝ)^r * 32 ^ (r+1) * d * Real.log (2*r*d) := by
      have h2 : (0:ℝ) ≤ (2:ℝ) := by norm_num
      calc (2:ℝ) * 4 * 32768 * 1 * (4/3) = 2 * (((4:ℝ)*32768)*1*(4/3)) := by ring
        _ ≤ 2 * ((r:ℝ)^r * 32^(r+1) * d * Real.log (2*r*d)) := by
            exact mul_le_mul_of_nonneg_left hC h2
        _ = 2 * (r:ℝ)^r * 32 ^ (r+1) * d * Real.log (2*r*d) := by ring
    linarith [hDlow, hstep]
  have hkey : (r:ℝ) * pD r d σ / 2 + 1 ≤ 0.456 * (r:ℝ)^2 * d * pD r d σ := by
    have h1 : (r:ℝ) * pD r d σ / 2 + 1 ≤ 0.912 * ((r:ℝ) * pD r d σ) := by
      nlinarith [hr2, hDbig, hDpos.le]
    have h2 : (0.912:ℝ) * ((r:ℝ) * pD r d σ) ≤ 0.456 * (r:ℝ)^2 * d * pD r d σ := by
      have hmul : (2:ℝ) ≤ (r:ℝ) * d := by nlinarith [hr2, hd1]
      nlinarith [hmul, hDpos.le, hr2]
    linarith [h1, h2]
  have hmain : (h : ℝ) * ((pD0 r d σ : ℝ) + 1) ≤ (h:ℝ) * (0.456 * (r:ℝ)^2 * d * pD r d σ) :=
    mul_le_mul_of_nonneg_left (le_trans hdec hkey) (by positivity)
  calc (h : ℝ) * ((pD0 r d σ : ℝ) + 1) / (57 * (r : ℝ) * (d : ℝ))
      ≤ (h:ℝ) * (0.456 * (r:ℝ)^2 * d * pD r d σ) / (57 * (r:ℝ) * (d:ℝ)) := by
        apply div_le_div_of_nonneg_right hmain (by positivity)
    _ = 0.0005 * (1 / (d:ℝ)) * (pS r d h : ℝ) * pD r d σ := by
        rw [pS]
        push_cast
        field_simp
        ring

/-! ### The §14 estimate `|∑ λ_j M_j| ≤ 1·001·2^{-J} D` -/

set_option maxHeartbeats 1000000 in
/-- **BW §14, p. 42** (uses (10)). For `λ_j·2^J ≤ D_j` the level-`J` exponent `∑_j λ_j M_j`
satisfies `|∑_j λ_j M_j| ≤ 1·001·D/2^J`. The `1` comes from
`|∑_j λ_j log α'_j| ≤ ∑_j λ_j d σ_j ≤ D/2^J` (via `hmod ≤ σ_j` and `λ_j ≤ ⌊D/(rdσ_j)⌋/2^J`), the
`0·001` from `‖Λ‖ ≤ e^{−9·2^r S D}` (hypothesis (10)) multiplied by `∑_j λ_j|L_{jk}|/|b_k| ≤ 2^vD/2^J`. -/
theorem bwDuplicate408_ellM_sum_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (mu : Fin r → ℕ)
    (hmu : ∀ j, mu j * 2 ^ J ≤ pDj r (dK K) σ j) :
    ‖∑ j, (mu j : ℂ) * ellM φ α b k v L j‖ ≤ 1.001 * acD K σ / 2 ^ J := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := by
    have hpos : 0 < dK K := by
      haveI : Nontrivial K := inferInstance
      exact Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hdR : (0:ℝ) < (dK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hr0 : (0:ℝ) < (r:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hDpos : 0 < acD K σ := pD_pos hr hd σ hσ
  have h2Jpos : (0:ℝ) < (2:ℝ) ^ J := by positivity
  obtain ⟨-, -, -, -, -, hmodle, hrow, -⟩ := H.hBH
  obtain ⟨-, -, -, -, hbk, -, -, -, -⟩ := H.hst
  -- `‖log α'_j‖ ≤ d σ_j`
  have hlamP (j : Fin r) : ‖lamP φ α v L j‖ ≤ (dK K : ℝ) * σ j := by
    have h1 : ‖lamP φ α v L j‖ / (dK K : ℝ) ≤ σ j :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hmodle j))
    rw [div_le_iff₀ hdR] at h1
    linarith
  -- `|L_{jk}| ≤ 2^v σ_j d`
  have hmodnn (i : Fin n) : 0 ≤ BakerWustholz.modifiedHeight φ (α i) :=
    le_trans (le_of_lt (by positivity : (0:ℝ) < 1 / (dK K : ℝ)))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hσpos : ∀ j : Fin r, (0:ℝ) < σ j := fun j => lt_of_lt_of_le (by positivity) (hσ j)
  have hLk (j : Fin r) : |((L j k : ℤ) : ℝ)| ≤ (2:ℝ) ^ v * σ j * (dK K : ℝ) := by
    have h1 : |((L j k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k) ≤ (2:ℝ) ^ v * σ j := by
      have h2 := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun i : Fin n => |((L j i : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i))
        (fun i _ => mul_nonneg (abs_nonneg _) (hmodnn i)) (Finset.mem_univ k)
      have h3 := hrow j
      push_cast at h3
      linarith
    have h4 : (1:ℝ) / (dK K : ℝ) ≤ BakerWustholz.modifiedHeight φ (α k) := by
      rw [BakerWustholz.modifiedHeight]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h5 : |((L j k : ℤ) : ℝ)| * (1 / (dK K : ℝ)) ≤ (2:ℝ) ^ v * σ j :=
      le_trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) h1
    have h6 : |((L j k : ℤ) : ℝ)| * (1 / (dK K : ℝ)) * (dK K : ℝ)
        ≤ (2:ℝ) ^ v * σ j * (dK K : ℝ) :=
      mul_le_mul_of_nonneg_right h5 (le_of_lt hdR)
    rw [mul_assoc, one_div, inv_mul_cancel₀ (ne_of_gt hdR), mul_one] at h6
    linarith [h6]
  -- `λ_j d σ_j ≤ D/(r 2^J)`
  have hstep (j : Fin r) : (mu j : ℝ) * ((dK K : ℝ) * σ j) ≤ acD K σ / (2 ^ J * (r : ℝ)) := by
    have hσj : 0 < σ j := lt_of_lt_of_le (by positivity) (hσ j)
    have hden : (0:ℝ) < (r:ℝ) * (dK K : ℝ) * σ j := by positivity
    have h1 : (mu j : ℝ) * 2 ^ J ≤ (pDj r (dK K) σ j : ℝ) := by exact_mod_cast hmu j
    have h2 : (mu j : ℝ) ≤ (pDj r (dK K) σ j : ℝ) / 2 ^ J := by
      rw [le_div_iff₀ h2Jpos]; linarith
    have h3 : (pDj r (dK K) σ j : ℝ) ≤ acD K σ / ((r:ℝ) * (dK K : ℝ) * σ j) :=
      pDj_le hr hd σ hσ j
    have h4 : (mu j : ℝ) ≤ acD K σ / ((r:ℝ) * (dK K : ℝ) * σ j) / 2 ^ J :=
      le_trans h2 (div_le_div_of_nonneg_right h3 h2Jpos.le)
    calc (mu j : ℝ) * ((dK K : ℝ) * σ j)
        ≤ (acD K σ / ((r:ℝ) * (dK K : ℝ) * σ j) / 2 ^ J) * ((dK K : ℝ) * σ j) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = acD K σ / (2 ^ J * (r : ℝ)) := by
          rw [div_div]
          field_simp
  -- Part 1: the `log α'` contribution
  have hpart1 : ‖∑ j, (mu j : ℂ) * lamP φ α v L j‖ ≤ acD K σ / 2 ^ J := by
    have hsum : ∑ j, (mu j : ℝ) * ((dK K : ℝ) * σ j) ≤ acD K σ / 2 ^ J := by
      calc ∑ j, (mu j : ℝ) * ((dK K : ℝ) * σ j)
          ≤ ∑ _j : Fin r, acD K σ / (2 ^ J * (r:ℝ)) := Finset.sum_le_sum (fun j _ => hstep j)
        _ = acD K σ / 2 ^ J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    calc ‖∑ j, (mu j : ℂ) * lamP φ α v L j‖
        ≤ ∑ j, ‖(mu j : ℂ) * lamP φ α v L j‖ := norm_sum_le Finset.univ _
      _ = ∑ j, (mu j : ℝ) * ‖lamP φ α v L j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ j, (mu j : ℝ) * ((dK K : ℝ) * σ j) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hlamP j) (by positivity))
      _ ≤ acD K σ / 2 ^ J := hsum
  -- Part 2: the `Λ` contribution
  have hb1 : (1:ℝ) ≤ ‖(b k : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_one, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hbk
  have hP2 : ‖∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))‖ ≤ (2:ℝ) ^ v * acD K σ / 2 ^ J := by
    have h2v : (0:ℝ) < (2:ℝ) ^ v := by positivity
    have hsum : ∑ j, (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ))
        ≤ (2:ℝ) ^ v * acD K σ / 2 ^ J := by
      have hstep2 : ∀ j : Fin r, (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ))
          ≤ (2:ℝ) ^ v * (acD K σ / (2 ^ J * (r:ℝ))) := by
        intro j
        calc (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ))
            = (2:ℝ) ^ v * ((mu j : ℝ) * ((dK K : ℝ) * σ j)) := by ring
          _ ≤ (2:ℝ) ^ v * (acD K σ / (2 ^ J * (r:ℝ))) :=
              mul_le_mul_of_nonneg_left (hstep j) h2v.le
      calc ∑ j, (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ))
          ≤ ∑ _j : Fin r, (2:ℝ) ^ v * (acD K σ / (2 ^ J * (r:ℝ))) :=
            Finset.sum_le_sum (fun j _ => hstep2 j)
        _ = (2:ℝ) ^ v * acD K σ / 2 ^ J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    calc ‖∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))‖
        = ‖(∑ j, (mu j : ℂ) * (L j k : ℂ)) * ((b k : ℂ))⁻¹‖ := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv]; ring
      _ = ‖∑ j, (mu j : ℂ) * (L j k : ℂ)‖ / ‖(b k : ℂ)‖ := by
            rw [norm_mul, norm_inv, div_eq_mul_inv]
      _ ≤ (∑ j, (mu j : ℝ) * |((L j k : ℤ) : ℝ)|) / ‖(b k : ℂ)‖ := by
            apply div_le_div_of_nonneg_right _ (norm_nonneg _)
            calc ‖∑ j, (mu j : ℂ) * (L j k : ℂ)‖
                ≤ ∑ j, ‖(mu j : ℂ) * (L j k : ℂ)‖ := norm_sum_le Finset.univ _
              _ = ∑ j, (mu j : ℝ) * |((L j k : ℤ) : ℝ)| := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
      _ ≤ ∑ j, (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ)) := by
            have hbpos : 0 < ‖(b k : ℂ)‖ := lt_of_lt_of_le (by norm_num) hb1
            rw [div_le_iff₀ hbpos]
            have h1 : (∑ j, (mu j : ℝ) * |((L j k : ℤ) : ℝ)|)
                ≤ ∑ j, (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ)) :=
              Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLk j) (by positivity))
            have h3 : (0:ℝ) ≤ ∑ j, (mu j : ℝ) * ((2:ℝ) ^ v * σ j * (dK K : ℝ)) :=
              Finset.sum_nonneg (fun j _ => by
                have := hσpos j
                positivity)
            nlinarith [h1, hb1, h3]
      _ ≤ (2:ℝ) ^ v * acD K σ / 2 ^ J := hsum
  -- `‖Λ‖ ≤ 0·001`
  have hSpos : 0 < acS K r b v := by
    have h1 : 0 < pS r (dK K) (acH K b v) := by
      rw [pS]
      have hh : 0 < acH K b v := by have := (acH_lower H).1; omega
      positivity
    exact_mod_cast h1
  have hbig : Real.log 1000 ≤ 9 * 2 ^ r * acS K r b v * acD K σ := by
    have h1 : Real.log 1000 ≤ 999 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)
      linarith
    have hS1 : (32:ℝ) ≤ acS K r b v := by
      have h2 : (32:ℕ) ≤ pS r (dK K) (acH K b v) := by
        rw [pS]
        have h3 : 1 ≤ acH K b v := by have := (acH_lower H).1; omega
        calc (32:ℕ) = (16 * 2 * 1) * 1 := by norm_num
          _ ≤ ((16 * r) * (dK K)) * (acH K b v) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hr) hd) h3
      exact_mod_cast h2
    have hD1 : (1:ℝ) ≤ acD K σ := pD_ge_one hr hd σ hσ
    have h2r : (4:ℝ) ≤ 2 ^ r := by
      have h : (2:ℝ)^2 ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
      norm_num at h
      exact h
    have h4 : (4:ℝ) * 32 * 1 ≤ 2 ^ r * acS K r b v * acD K σ :=
      mul_le_mul (mul_le_mul h2r hS1 (by norm_num) (by positivity)) hD1 (by norm_num)
        (by positivity)
    have h5 : (999:ℝ) ≤ 9 * 4 * 32 * 1 := by norm_num
    have h6 : 9 * 4 * 32 * 1 ≤ 9 * (2 ^ r * acS K r b v * acD K σ) := by
      have := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 9)
      linarith [this]
    linarith [h1, h5, h6]
  have hLam : ‖lam φ α b‖ ≤ 0.001 := by
    have hne : lam φ α b ≠ 0 := by
      intro h0
      have h10 := H.h10
      rw [h0, norm_zero, Real.log_zero] at h10
      have hpos' : 0 < 9 * 2 ^ r * acS K r b v * acD K σ := by positivity
      linarith
    have hpos : 0 < ‖lam φ α b‖ := norm_pos_iff.mpr hne
    have h1 : ‖lam φ α b‖ ≤ Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ)) := by
      rw [← Real.log_le_iff_le_exp hpos]; exact H.h10
    have h2 : Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ)) ≤ 0.001 := by
      rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 0.001)]
      rw [show (0.001:ℝ) = (1000:ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith [hbig]
    linarith [h1, h2]
  have hpart2 : ‖(∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))) * (((2:ℂ) ^ v)⁻¹ * lam φ α b)‖
      ≤ 0.001 * acD K σ / 2 ^ J := by
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_natCast 2
    have h2v : (0:ℝ) < (2:ℝ) ^ v := by positivity
    have hfac : ‖(((2:ℂ) ^ v)⁻¹ * lam φ α b)‖ ≤ ((2:ℝ)^v)⁻¹ * 0.001 := by
      rw [norm_mul, norm_inv, norm_pow, hnorm2]
      exact mul_le_mul_of_nonneg_left hLam (by positivity)
    calc ‖(∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))) * (((2:ℂ) ^ v)⁻¹ * lam φ α b)‖
        = ‖∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))‖ * ‖(((2:ℂ) ^ v)⁻¹ * lam φ α b)‖ :=
          norm_mul _ _
      _ ≤ ((2:ℝ) ^ v * acD K σ / 2 ^ J) * (((2:ℝ) ^ v)⁻¹ * 0.001) :=
          mul_le_mul hP2 hfac (norm_nonneg _) (by positivity)
      _ = 0.001 * acD K σ / 2 ^ J := by field_simp
  -- assemble
  have hsplit : ∑ j, (mu j : ℂ) * ellM φ α b k v L j
      = (∑ j, (mu j : ℂ) * lamP φ α v L j)
        - (∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))) * (((2:ℂ) ^ v)⁻¹ * lam φ α b) := by
    have h1 : ∀ j : Fin r, (mu j : ℂ) * ellM φ α b k v L j
        = (mu j : ℂ) * lamP φ α v L j
          - ((mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))) * (((2:ℂ) ^ v)⁻¹ * lam φ α b) := by
      intro j; rw [ellM]; ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsplit]
  calc ‖(∑ j, (mu j : ℂ) * lamP φ α v L j)
          - (∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))) * (((2:ℂ) ^ v)⁻¹ * lam φ α b)‖
      ≤ ‖∑ j, (mu j : ℂ) * lamP φ α v L j‖
        + ‖(∑ j, (mu j : ℂ) * ((L j k : ℂ) / (b k : ℂ))) * (((2:ℂ) ^ v)⁻¹ * lam φ α b)‖ :=
          norm_sub_le _ _
    _ ≤ acD K σ / 2 ^ J + 0.001 * acD K σ / 2 ^ J := add_le_add hpart1 hpart2
    _ = 1.001 * acD K σ / 2 ^ J := by ring

set_option maxHeartbeats 2000000

/-! ### Hanson's bound `log (ulcm k) ≤ 1.1 k`

The numerical input BW (13) needs for the `u(h)^{t₀}` factor of `Qdesc`.  It is proved here from
the sibling `syl_divisibility` (`ulcm k · ∏_{i≤k} ⌊k/sᵢ⌋! ∣ k!`) and the multinomial estimate
below, so that this file does not depend on the still incomplete `ulcm_le_three_pow`. -/

private lemma bwLocal408_syl_pos' (i : ℕ) : 0 < syl i := by
  have := syl_two_le i; omega

/-- `2 * syl j ≤ syl (j+1)` for `j ≥ 1`, hence `2 ^ i ≤ syl i`. -/
private lemma bwLocal408_two_mul_syl_le (j : ℕ) (hj : 1 ≤ j) : 2 * syl j ≤ syl (j + 1) := by
  have h3 : 3 ≤ syl j := by
    have h := syl_mono hj
    have h1 : syl 1 = 3 := by decide
    omega
  obtain ⟨m, hm⟩ : ∃ m, syl j = m + 3 := ⟨syl j - 3, by omega⟩
  rw [syl_succ, hm]
  have h1 : m + 3 - 1 = m + 2 := by omega
  rw [h1]
  nlinarith [Nat.zero_le m]

private lemma bwLocal408_two_pow_le_syl_c (i : ℕ) : 2 ^ i ≤ syl i := by
  rcases i with _ | k
  · simp [syl_zero]
  · have h : ∀ k, 3 * 2 ^ k ≤ syl (k + 1) := by
      intro k
      induction k with
      | zero => simpa using (by decide : (3:ℕ) ≤ syl 1)
      | succ k ih =>
        have h1 : 2 * syl (k + 1) ≤ syl ((k + 1) + 1) := bwLocal408_two_mul_syl_le (k + 1) (by omega)
        calc 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ]; ring
          _ ≤ 2 * syl (k + 1) := by linarith [ih]
          _ ≤ syl ((k + 1) + 1) := h1
    have hk := h k
    have h2 : 2 ^ (k + 1) ≤ 3 * 2 ^ k := by
      calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        _ ≤ 3 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 3)
    exact le_trans h2 hk

/-- The Egyptian-fraction identity for `syl`, over `ℝ`. -/
private lemma bwLocal408_syl_sum_inv_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℝ) / (syl i : ℝ)) = 1 - 1 / ((syl n : ℝ) - 1) := by
  induction n with
  | zero => norm_num [syl_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 ≤ syl n := syl_two_le n
    have hcast : ((syl (n + 1) : ℕ) : ℝ) - 1 = (syl n : ℝ) * ((syl n : ℝ) - 1) := by
      rw [syl_succ]
      push_cast [Nat.cast_sub (show 1 ≤ syl n by omega)]
      ring
    have hne : (syl n : ℝ) - 1 ≠ 0 := by
      have h3 : (2 : ℝ) ≤ (syl n : ℝ) := by exact_mod_cast h2
      intro h; linarith
    have hpos : (0 : ℝ) < (syl n : ℝ) := by
      have h3 : (2 : ℝ) ≤ (syl n : ℝ) := by exact_mod_cast h2
      linarith
    rw [hcast]
    field_simp
    ring

/-- `log 4096 ≤ 8.32`. -/
private lemma bwLocal408_log4096_le' : Real.log (4096 : ℝ) ≤ 8.32 := by
  have h : (4096 : ℝ) = 2 ^ 12 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  nlinarith [Real.log_two_lt_d9]

/-- Arithmetic for the range `4096 ≤ k < syl 5`: `6 log k + log (k+1) - 5 ≤ 0.0174 k`. -/
private lemma bwLocal408_hanson_mid_arith (k : ℕ) (hk : 4096 ≤ k) :
    6 * Real.log (k : ℝ) + Real.log ((k : ℝ) + 1) - 5 ≤ 0.0174 * (k : ℝ) := by
  refine Nat.le_induction ?base ?step k hk
  case base =>
    have h1 : Real.log ((4096 : ℕ) : ℝ) ≤ 8.32 := bwLocal408_log4096_le'
    have h2 : Real.log ((4096 : ℝ) + 1) ≤ 8.3203 := by
      have h3 : (4096 : ℝ) + 1 ≤ (4096 : ℝ) * (1 + 1 / 4096) := by norm_num
      have h4 : Real.log ((4096 : ℝ) + 1) ≤ Real.log ((4096 : ℝ) * (1 + 1 / 4096)) :=
        Real.log_le_log (by norm_num) h3
      rw [Real.log_mul (by norm_num) (by norm_num)] at h4
      have h5 : Real.log (4096 : ℝ) ≤ 8.32 := bwLocal408_log4096_le'
      have h6 : Real.log (1 + 1 / 4096 : ℝ) ≤ 1 / 4096 := log_one_add_le _ (by norm_num)
      linarith
    norm_num
    linarith
  case step =>
    intro m hm ih
    push_cast at ih ⊢
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hb1 : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) + 1) = Real.log (m : ℝ) + Real.log (1 + 1 / (m : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt hm0) (by positivity)]
        congr 1
        field_simp
      have h2 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := log_one_add_le _ (by positivity)
      linarith
    have hb2 : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      have h1 : Real.log ((m : ℝ) + 1 + 1)
          = Real.log ((m : ℝ) + 1) + Real.log (1 + 1 / ((m : ℝ) + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have h2 : Real.log (1 + 1 / ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) :=
        log_one_add_le _ (by positivity)
      linarith
    have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / 4096 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
    have hle2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / 4096 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      exact_mod_cast (by omega : 4096 ≤ m + 1)
    linarith [ih, hb1, hb2, hle, hle2]

/-- The active Sylvester indices `{i ≤ k : syl i ≤ k}` form an initial segment. -/
private lemma bwLocal408_sylActRange (k : ℕ) :
    (Finset.range (k + 1)).filter (fun i => syl i ≤ k)
      = Finset.range (((Finset.range (k + 1)).filter (fun i => syl i ≤ k)).card) := by
  set I := (Finset.range (k + 1)).filter (fun i => syl i ≤ k) with hI
  have hmem : ∀ i, i ∈ I ↔ i ≤ k ∧ syl i ≤ k := by
    intro i
    rw [hI]
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hsub : I ⊆ Finset.range I.card := by
    intro i hi
    have hi' : i ≤ k ∧ syl i ≤ k := (hmem i).mp hi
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

/-- **Hanson's multinomial estimate.**  For `k ≥ 4096`,
`log (k! / ∏_{i≤k} ⌊k/sᵢ⌋!) ≤ 1.1 k`. -/
private theorem bwLocal408_log_multinomial_bound (k : ℕ) (hk : 4096 ≤ k) :
    Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) ≤ 1.1 * (k : ℝ) := by
  classical
  set I : Finset ℕ := (Finset.range (k + 1)).filter (fun i => syl i ≤ k) with hIdef
  set n : ℕ := I.card with hndef
  have hIrange : I = Finset.range n := by
    have h : I = Finset.range I.card := by rw [hIdef]; exact bwLocal408_sylActRange k
    rw [hndef]
    exact h
  have hIle : ∀ i ∈ I, syl i ≤ k := by
    intro i hi
    rw [hIdef] at hi
    exact (Finset.mem_filter.mp hi).2
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : 3 ≤ k := by omega
  have hm1 : ∀ i ∈ I, 1 ≤ k / syl i := by
    intro i hi
    rw [Nat.le_div_iff_mul_le (bwLocal408_syl_pos' i)]
    simpa using hIle i hi
  have hBne : (sylBlocks k : ℝ) ≠ 0 := by
    rw [sylBlocks, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  have hlogB : Real.log (sylBlocks k : ℝ)
      = ∑ i ∈ I, Real.log (((k / syl i).factorial : ℕ) : ℝ) := by
    rw [sylBlocks, Nat.cast_prod, Real.log_prod]
    · refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro x hx hxI
      have hxk : k < syl x := by
        by_contra hcon
        push_neg at hcon
        exact hxI (Finset.mem_filter.mpr ⟨hx, hcon⟩)
      rw [Nat.div_eq_of_lt hxk]
      simp
    · intro i hi
      exact_mod_cast Nat.factorial_ne_zero _
  have hterm : ∀ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log ((k : ℝ) / (syl i : ℝ))
      - ((k / syl i : ℕ) : ℝ) ≤ Real.log (((k / syl i).factorial : ℕ) : ℝ) := by
    intro i hi
    set m : ℕ := k / syl i with hmdef
    have hs : 0 < syl i := bwLocal408_syl_pos' i
    have hsi : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast hs
    have hm1' : 1 ≤ m := by rw [hmdef]; exact hm1 i hi
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hxpos : (0 : ℝ) < (k : ℝ) / (syl i : ℝ) := div_pos hk0 hsi
    have hxlt : (k : ℝ) / (syl i : ℝ) < (m : ℝ) + 1 := by
      rw [div_lt_iff₀ hsi]
      have h2 : k < (m + 1) * syl i := by
        rw [hmdef]
        exact (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
      exact_mod_cast h2
    have hlogm : Real.log ((k : ℝ) / (syl i : ℝ)) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      have h1 : Real.log ((k : ℝ) / (syl i : ℝ)) - Real.log (m : ℝ)
          = Real.log (((k : ℝ) / (syl i : ℝ)) / (m : ℝ)) :=
        (Real.log_div (ne_of_gt hxpos) (ne_of_gt hmpos)).symm
      rw [h1]
      have h2 : ((k : ℝ) / (syl i : ℝ)) / (m : ℝ) ≤ 1 + 1 / (m : ℝ) := by
        rw [div_le_iff₀ hmpos]
        have h3 : (1 + 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) + 1 := by field_simp
        rw [h3]
        linarith [hxlt]
      have h4 : Real.log (((k : ℝ) / (syl i : ℝ)) / (m : ℝ)) ≤ Real.log (1 + 1 / (m : ℝ)) :=
        Real.log_le_log (by positivity) h2
      have h5 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := log_one_add_le _ (by positivity)
      linarith [h4, h5]
    have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left hlogm (le_of_lt hmpos)
    have h7 := log_factorial_ge m hm1'
    rw [hmul] at h6
    linarith [h6, h7]
  set A : ℝ := ∑ i ∈ I, ((k / syl i : ℕ) : ℝ) with hAdef
  set T : ℝ := ∑ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ) with hTdef
  have hsumAT : ∑ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log ((k : ℝ) / (syl i : ℝ))
      = A * Real.log (k : ℝ) - T := by
    have hstep : ∀ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log ((k : ℝ) / (syl i : ℝ))
        = ((k / syl i : ℕ) : ℝ) * Real.log (k : ℝ)
          - ((k / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ) := by
      intro i hi
      have hsi : (0 : ℝ) < (syl i : ℝ) := by have h := bwLocal408_syl_pos' i; exact_mod_cast h
      rw [Real.log_div (ne_of_gt hk0) (ne_of_gt hsi), mul_sub]
    calc ∑ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log ((k : ℝ) / (syl i : ℝ))
        = ∑ i ∈ I, (((k / syl i : ℕ) : ℝ) * Real.log (k : ℝ)
            - ((k / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ)) := Finset.sum_congr rfl hstep
      _ = (∑ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log (k : ℝ))
            - ∑ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ I, ((k / syl i : ℕ) : ℝ)) * Real.log (k : ℝ)
            - ∑ i ∈ I, ((k / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ) := by rw [Finset.sum_mul]
      _ = A * Real.log (k : ℝ) - T := by rw [← hAdef, ← hTdef]
  have hsum_term : A * Real.log (k : ℝ) - T - A
      ≤ ∑ i ∈ I, Real.log (((k / syl i).factorial : ℕ) : ℝ) := by
    have h1 : ∑ i ∈ I, (((k / syl i : ℕ) : ℝ) * Real.log ((k : ℝ) / (syl i : ℝ))
        - ((k / syl i : ℕ) : ℝ)) = A * Real.log (k : ℝ) - T - A := by
      rw [Finset.sum_sub_distrib, hsumAT, ← hAdef]
    rw [← h1]
    exact Finset.sum_le_sum hterm
  have hlogk' : Real.log (k.factorial : ℝ)
      ≤ (k : ℝ) * Real.log (k : ℝ) - k + Real.log ((k : ℝ) + 1) + 1 :=
    log_factorial_le' k (by omega : 1 ≤ k)
  have hlogdiv : Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ))
      = Real.log (k.factorial : ℝ) - Real.log (sylBlocks k : ℝ) :=
    Real.log_div (by positivity) hBne
  have hentropy : Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ))
      ≤ ((k : ℝ) - A) * (Real.log (k : ℝ) - 1) + Real.log ((k : ℝ) + 1) + 1 + T := by
    have hraw : Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ))
        ≤ (k : ℝ) * Real.log (k : ℝ) - k + Real.log ((k : ℝ) + 1) + 1
          - A * Real.log (k : ℝ) + A + T := by
      linarith [hlogdiv, hlogB, hlogk', hsum_term]
    refine le_trans hraw (le_of_eq ?_)
    ring
  have hT_le : T ≤ (k : ℝ) * Lw k := by
    have hLw : Lw k = ∑ i ∈ I, Real.log (syl i : ℝ) / (syl i : ℝ) := by
      rw [Lw, hIdef]
    rw [hTdef, hLw, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hsi : (0 : ℝ) < (syl i : ℝ) := by have h := bwLocal408_syl_pos' i; exact_mod_cast h
    have h1 : ((k / syl i : ℕ) : ℝ) ≤ (k : ℝ) / (syl i : ℝ) := Nat.cast_div_le
    have h2 : 0 ≤ Real.log (syl i : ℝ) := Real.log_nonneg (by
      have h := syl_two_le i
      exact_mod_cast (by omega : 1 ≤ syl i))
    calc ((k / syl i : ℕ) : ℝ) * Real.log (syl i : ℝ)
        ≤ ((k : ℝ) / (syl i : ℝ)) * Real.log (syl i : ℝ) := mul_le_mul_of_nonneg_right h1 h2
      _ = (k : ℝ) * (Real.log (syl i : ℝ) / (syl i : ℝ)) := by ring
  have hLw : Lw k ≤ 1.0826 := syl_log_facts.2.2.2 k
  have hT' : T ≤ 1.0826 * (k : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left hLw (le_of_lt hk0)
    linarith [hT_le, h3]
  have hn_lt : k < syl n := by
    have hnI : n ∉ I := by rw [hIrange]; simp
    by_cases hnk : n ≤ k
    · by_contra hcon
      push_neg at hcon
      exact hnI (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcon⟩)
    · push_neg at hnk
      have h := syl_ge n
      omega
  have hA_le : (k : ℝ) - A ≤ 1 + (n : ℝ) := by
    have hsum_inv : ∑ i ∈ I, (1 : ℝ) / (syl i : ℝ) = 1 - 1 / ((syl n : ℝ) - 1) := by
      rw [hIrange]
      exact bwLocal408_syl_sum_inv_real n
    have hX : ∑ i ∈ I, ((k : ℝ) / (syl i : ℝ)) = (k : ℝ) - (k : ℝ) / ((syl n : ℝ) - 1) := by
      have hA1 : ∑ i ∈ I, ((k : ℝ) / (syl i : ℝ))
          = (k : ℝ) * ∑ i ∈ I, (1 : ℝ) / (syl i : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [div_eq_mul_one_div]
      rw [hA1, hsum_inv]
      ring
    have hdiv1 : ∀ i ∈ I, ((k : ℝ) / (syl i : ℝ)) - 1 ≤ ((k / syl i : ℕ) : ℝ) := by
      intro i hi
      have hs : 0 < syl i := bwLocal408_syl_pos' i
      have hsi : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast hs
      have hmod : k % syl i < syl i := Nat.mod_lt k hs
      have hdecomp : (k : ℝ) = (syl i : ℝ) * ((k / syl i : ℕ) : ℝ) + ((k % syl i : ℕ) : ℝ) := by
        have h : syl i * (k / syl i) + k % syl i = k := Nat.div_add_mod k (syl i)
        have h' : (k : ℝ) = ((syl i * (k / syl i) + k % syl i : ℕ) : ℝ) := by rw [h]
        push_cast at h'
        exact h'
      have hlt : ((k % syl i : ℕ) : ℝ) < (syl i : ℝ) := by exact_mod_cast hmod
      have hmain : (k : ℝ) / (syl i : ℝ) ≤ ((k / syl i : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hsi]
        nlinarith [hdecomp, hlt]
      linarith [hmain]
    have hA_lower : (k : ℝ) - (k : ℝ) / ((syl n : ℝ) - 1) - (n : ℝ) ≤ A := by
      have h1 : (∑ i ∈ I, ((k : ℝ) / (syl i : ℝ) - 1)) ≤ A := by
        rw [hAdef]
        exact Finset.sum_le_sum hdiv1
      have h2 : (∑ i ∈ I, ((k : ℝ) / (syl i : ℝ) - 1))
          = (∑ i ∈ I, ((k : ℝ) / (syl i : ℝ))) - (n : ℝ) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_const, hndef]
        simp
      rw [h2, hX] at h1
      linarith [h1]
    have hden : (k : ℝ) ≤ (syl n : ℝ) - 1 := by
      have h5 : (k : ℝ) + 1 ≤ (syl n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ syl n)
      linarith
    have hdenpos : (0 : ℝ) < (syl n : ℝ) - 1 := by linarith
    have hkdiv : (k : ℝ) / ((syl n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hdenpos]
      exact hden
    linarith [hA_lower, hkdiv]
  have hlogk_ge : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : Real.log 3 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk3)
    have h2 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    linarith
  have hprod : ((k : ℝ) - A) * (Real.log (k : ℝ) - 1) ≤ (1 + (n : ℝ)) * (Real.log (k : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hA_le (by linarith)
  -- explicit bounds on `log k`
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL4 : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := (k : ℝ)) (ε := (1 / 4 : ℝ)) (le_of_lt hk0) (by norm_num)
    have h2 : (k : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * (k : ℝ) ^ (1 / 4 : ℝ) := by ring
    linarith [h, h2.le, h2.ge]
  have hfin : ((k : ℝ) - A) * (Real.log (k : ℝ) - 1) + Real.log ((k : ℝ) + 1) + 1 + T
      ≤ 1.1 * (k : ℝ) := by
    rcases lt_or_ge k 3263443 with hks | hks
    · -- `4096 ≤ k < syl 5`
      have hn5 : (n : ℝ) ≤ 5 := by
        have hI5 : I ⊆ Finset.range 5 := by
          intro i hi
          rw [Finset.mem_range]
          by_contra hcon
          push_neg at hcon
          have h1 : syl 5 ≤ syl i := syl_mono hcon
          have h2 : syl 5 = 3263443 := by norm_num [syl]
          have h3 := hIle i hi
          omega
        have h2 := Finset.card_le_card hI5
        rw [Finset.card_range] at h2
        have : n ≤ 5 := by simpa [hndef] using h2
        exact_mod_cast this
      have harith := bwLocal408_hanson_mid_arith k hk
      have h4 : (1 + (n : ℝ)) * (Real.log (k : ℝ) - 1) ≤ 6 * Real.log (k : ℝ) - 6 := by
        have h5 : 1 + (n : ℝ) ≤ 6 := by linarith
        have h6 : 0 ≤ Real.log (k : ℝ) - 1 := by linarith
        have h7 := mul_le_mul_of_nonneg_right h5 h6
        linarith [h7]
      linarith [hprod, hT', h4, harith]
    · have hksR : (3263443 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hks
      have hn_bound : (n : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 + 1 := by
        have hn1 : 1 ≤ n := by
          have h0 : 0 ∈ I := by
            rw [hIdef]
            exact Finset.mem_filter.mpr ⟨by simp, by simpa [syl_zero] using (by omega : 2 ≤ k)⟩
          exact Finset.card_pos.mpr ⟨0, h0⟩
        have hmem : n - 1 ∈ I := by
          rw [hIrange]
          exact Finset.mem_range.mpr (by omega)
        have hsyl : syl (n - 1) ≤ k := hIle _ hmem
        have hpow : 2 ^ (n - 1) ≤ syl (n - 1) := bwLocal408_two_pow_le_syl_c _
        have hk2 : (2 : ℝ) ^ (n - 1) ≤ (k : ℝ) := by
          have h4 : (2 : ℕ) ^ (n - 1) ≤ k := le_trans hpow hsyl
          exact_mod_cast h4
        have h4 : Real.log ((2 : ℝ) ^ (n - 1)) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by positivity) hk2
        rw [Real.log_pow] at h4
        have h5 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          push_cast [Nat.cast_sub hn1]
          ring
        rw [h5] at h4
        have h6 : (n : ℝ) - 1 ≤ Real.log (k : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hlog2pos]
          linarith [h4]
        linarith [h6]
      rcases lt_or_ge k 5700000 with hkm | hkm
      · -- crude branch `3263443 ≤ k < 5700000`
        have hLm : Real.log (k : ℝ) ≤ 15.943 := by
          have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ 23) := by
            apply Real.log_le_log hk0
            have h2 : ((5700000 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
            exact le_trans (by exact_mod_cast hkm.le) h2
          rw [Real.log_pow] at h1
          push_cast at h1
          nlinarith [Real.log_two_lt_d9]
        have hL1m : Real.log ((k : ℝ) + 1) ≤ 15.943 := by
          have h1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ 23) := by
            apply Real.log_le_log (by positivity)
            have h2 : ((5700000 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ 23 := by norm_num
            have h3 : ((k : ℝ) + 1) ≤ ((5700000 : ℕ) : ℝ) + 1 := by
              have h4 : (k : ℝ) ≤ ((5700000 : ℕ) : ℝ) := by exact_mod_cast hkm.le
              linarith
            linarith
          rw [Real.log_pow] at h1
          push_cast at h1
          nlinarith [Real.log_two_lt_d9]
        have hlm : Real.log (k : ℝ) / Real.log 2 ≤ 23.01 := by
          rw [div_le_iff₀ hlog2pos]
          nlinarith [hLm, Real.log_two_gt_d9]
        have hn26 : (1 + (n : ℝ)) ≤ 26 := by linarith [hn_bound, hlm]
        have h4 : (1 + (n : ℝ)) * (Real.log (k : ℝ) - 1) ≤ 26 * (15.943 - 1) := by
          have h5 : Real.log (k : ℝ) - 1 ≤ 15.943 - 1 := by linarith [hLm]
          have h6 : 0 ≤ Real.log (k : ℝ) - 1 := by linarith [hlogk_ge]
          have h7 := mul_le_mul hn26 h5 h6 (by norm_num)
          linarith [h7]
        linarith [hprod, hT', h4, hL1m, hksR]
      · -- `k ≥ 5700000`
        have hkR : (5700000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm
        have hsqrt : (2387 : ℝ) ≤ Real.sqrt (k : ℝ) := by
          rw [Real.le_sqrt (show (0:ℝ) ≤ 2387 by norm_num) (show (0:ℝ) ≤ (k:ℝ) by positivity)]
          exact_mod_cast (le_trans (by norm_num : (2387:ℕ) ^ 2 ≤ 5700000) hkm)
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hk0)
        have hsqrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 2387 := by
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2387)]
          nlinarith [hsqrt, hsq]
        have hq_le : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) / 2387 := by
          have h1 : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
          rw [← Real.sqrt_eq_rpow] at h1
          linarith [h1, hsqrt_le]
        have hqpos : (0 : ℝ) < (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk0 _
        have hL1 : Real.log ((k : ℝ) + 1) ≤ 5 * (k : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : Real.log ((k : ℝ) + 1)
              = Real.log (k : ℝ) + Real.log (1 + 1 / (k : ℝ)) := by
            rw [← Real.log_mul (ne_of_gt hk0) (by positivity)]
            congr 1
            field_simp
          have h2 : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := log_one_add_le _ (by positivity)
          have h3 : 1 / (k : ℝ) ≤ 1 := by
            rw [div_le_one hk0]
            exact_mod_cast (by omega : 1 ≤ k)
          have h4 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
          linarith [h1.le, h1.ge, h2, h3, h4, hL4]
        have hmain : (1 + (n : ℝ)) * (Real.log (k : ℝ) - 1) + Real.log ((k : ℝ) + 1) + 1
            ≤ 0.0174 * (k : ℝ) := by
          have hinvlog2 : 1 / Real.log 2 ≤ 1.4427 := by
            rw [div_le_iff₀ hlog2pos]
            nlinarith [Real.log_two_gt_d9]
          have h1 : Real.log (k : ℝ) / Real.log 2 ≤ 1.4427 * Real.log (k : ℝ) := by
            have h2 : Real.log (k : ℝ) / Real.log 2 = Real.log (k : ℝ) * (1 / Real.log 2) :=
              div_eq_mul_one_div _ _
            rw [h2]
            have h8 : 0 ≤ Real.log (k : ℝ) := by linarith [hlogk_ge]
            nlinarith [hinvlog2, h8]
          have hn_le : (1 + (n : ℝ)) ≤ 5.771 * (k : ℝ) ^ (1 / 4 : ℝ) + 2 := by
            linarith [hn_bound, h1, hL4]
          have h7 : (1 + (n : ℝ)) * (Real.log (k : ℝ) - 1)
              ≤ 23.084 * Real.sqrt (k : ℝ) + 8 * (k : ℝ) ^ (1 / 4 : ℝ) := by
            have h2 : 0 ≤ Real.log (k : ℝ) - 1 := by linarith [hlogk_ge]
            have h3 : Real.log (k : ℝ) - 1 ≤ 4 * (k : ℝ) ^ (1 / 4 : ℝ) := by linarith [hL4]
            have h4 : 0 ≤ 5.771 * (k : ℝ) ^ (1 / 4 : ℝ) + 2 := by positivity
            have h5 := mul_le_mul hn_le h3 h2 h4
            have h6 : (5.771 * (k : ℝ) ^ (1 / 4 : ℝ) + 2) * (4 * (k : ℝ) ^ (1 / 4 : ℝ))
                = 23.084 * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ))
                  + 8 * (k : ℝ) ^ (1 / 4 : ℝ) := by ring
            have h8 : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (k : ℝ) := by
              rw [← Real.rpow_add hk0, show (1:ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
                ← Real.sqrt_eq_rpow]
            linarith [h5, h6.le, h6.ge, h8.le, h8.ge]
          have htot : 23.084 * Real.sqrt (k : ℝ) + 13 * (k : ℝ) ^ (1 / 4 : ℝ) + 1
              ≤ 0.0174 * (k : ℝ) := by
            have h8 : 23.084 * Real.sqrt (k : ℝ) ≤ 23.084 * ((k : ℝ) / 2387) := by linarith [hsqrt_le]
            have h9 : 13 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ 13 * ((k : ℝ) / 2387) := by linarith [hq_le]
            linarith [h8, h9, hkR]
          linarith [h7, hL1, htot]
        linarith [hprod, hT', hmain]
  exact le_trans hentropy hfin

/-- **Hanson's bound** `log (ulcm k) ≤ 1.1 k`, the input BW (13) needs for `u(h)^{t₀}`. -/
theorem bwDuplicate408_hanson_ulcm_log_le (k : ℕ) : Real.log (ulcm k) ≤ 1.1 * (k : ℝ) := by
  rcases lt_or_ge k 4096 with hk | hk
  · have hsmall := ulcm_le_three_pow_small k hk
    have h1 : (ulcm k : ℝ) ≤ (3 : ℝ) ^ k := by
      have h2 : ((ulcm k : ℕ) : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast hsmall
      simpa using h2
    have hlog := Real.log_le_log (show (0 : ℝ) < (ulcm k : ℝ) by exact_mod_cast ulcm_pos k) h1
    rw [Real.log_pow] at hlog
    have h3 : Real.log 3 ≤ 1.0987 := syl_log_facts.2.1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [hlog, h3]
  · have hMpos : 0 < sylBlocks k := Nat.pos_of_ne_zero (sylBlocks_ne_zero k)
    have hdvd := syl_divisibility k
    have hle : ulcm k ≤ k.factorial / sylBlocks k := by
      rw [Nat.le_div_iff_mul_le hMpos]
      exact Nat.le_of_dvd (Nat.factorial_pos k) hdvd
    have hdvd' : sylBlocks k ∣ k.factorial := (dvd_mul_left (sylBlocks k) (ulcm k)).trans hdvd
    have hcast : ((k.factorial / sylBlocks k : ℕ) : ℝ) = (k.factorial : ℝ) / (sylBlocks k : ℝ) :=
      Nat.cast_div hdvd' (by positivity)
    have hcastle : (ulcm k : ℝ) ≤ (k.factorial : ℝ) / (sylBlocks k : ℝ) := by
      rw [← hcast]
      exact_mod_cast hle
    have hlog1 : Real.log (ulcm k) ≤ Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) :=
      Real.log_le_log (by exact_mod_cast ulcm_pos k) hcastle
    exact le_trans hlog1 (bwLocal408_log_multinomial_bound k hk)

/-! ### BW (13) -/

set_option maxHeartbeats 4000000 in
/-- BW (1993) §13–§14, p. 43 (the estimate (13)): for the level-`J` descended auxiliary polynomial
`Q^{(J)}` evaluated along `Y₀ = z`, `Y_j = e^{z M_j}` (`M = ellM`), i.e. `acf`,
`log‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤ ln p + h·T* + 0.204·(1/d)·S·D + 1.008·2^{-J}‖z‖·D`
for `t₀ + ⋯ + t_{r−1} ≤ T* ≤ T`.  Identical statement to `Submission.Work.BW.est13`, restated so
that the module does **not** clash: `est13.lean` declares `two_pow_le_syl` (`Work.BW.two_pow_le_syl`)
while `log_ulcm_le.lean` — transitively imported by `est13` through `num_13` — declares the same name
publicly, and Lean rejects the duplicate fully-qualified name, so `est13.olean` never appears and
every module importing it fails (including the live `est21_l` assembly).  A port should copy
`est13.lean` verbatim, dropping (or renaming) its `two_pow_le_syl` and using `log_ulcm_le`'s copy of
the same statement instead; it should also avoid importing `Submission.Work.BW.syl_divisibility`
(whose `sylBlocks_ne_zero` collides with `ulcm_le_three_pow`'s).  Expect the same dependencies
(`split_aux`, `est_Pi`, `norm_Delta_le`, `Theta_eq_taylor_coeff`, `ulcm_le_four_pow`,
`ulcm_le_three_pow`, `syl_log_facts`, `acH_lower`, `num_13`, `num_T`, `sigma_ge`) and the same
private helpers (`bwLocal408_log_multinomial_bound`, `bwDuplicate408_est13_corr`, `bwLocal408_norm_taylor_coeff_le`, ...). -/
theorem est13_clean {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (z : ℂ) :
    ‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤
      Real.exp (lnp φ p + (acH K b v : ℝ) * Tst + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
        1.008 * (‖z‖ / 2 ^ J) * acD K σ) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := by
    have hpos : 0 < dK K := by
      haveI : Nontrivial K := inferInstance
      exact Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hdR : (0:ℝ) < (dK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
  have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  have hh : 19 ≤ acH K b v := (acH_lower H).1
  have hh1 : 1 ≤ acH K b v := le_trans (by norm_num) hh
  have hhR : (0:ℝ) < (acH K b v : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hh1)
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hDpos : 0 < acD K σ := pD_pos hr hd σ hσ
  have hDnn : 0 ≤ acD K σ := le_of_lt hDpos
  have hSnn : 0 ≤ acS K r b v := by
    have h1 : (0:ℝ) ≤ (pS r (dK K) (acH K b v) : ℝ) := by positivity
    exact h1
  have hTst' : Tst ≤ (pT r (dK K) σ : ℝ) := hTst
  have hpt : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := by
    have h1 : (t0 : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    exact le_trans h1 (le_trans ht hTst')
  -- the numerical input
  set x : ℝ := ‖z‖ / 2 ^ J with hxdef
  have hx : 0 ≤ x := by rw [hxdef]; positivity
  -- the four numerical inputs of BW (13).  `num13_*` are the *proved* arithmetic helper
  -- lemmas of the sibling node `num_13` (they do not depend on `ulcm_le_three_pow`), while the
  -- Hanson bound enters only through the logarithmic form `log_ulcm_le` needed for `u(h)^{t₀}`.
  have h13a : Real.log 1.7 < 0.028 * (acH K b v : ℝ) := by
    have h := num13_log_17_lt
    have h19 : (19:ℝ) ≤ (acH K b v : ℝ) := by exact_mod_cast hh
    nlinarith [h, h19]
  have h13d : Real.log ((acH K b v : ℝ) * (pD0 r (dK K) σ + 1) *
        ∏ j, ((pDj r (dK K) σ j : ℝ) + 1)) ≤
      0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) :=
    num13_logN hr hd hh σ hσ
  have h13b : (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ)) * (t0 : ℝ)
      ≤ 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
    have hupos : (0:ℝ) < (ulcm (acH K b v) : ℝ) := by
      have hne : ulcm (acH K b v) ≠ 0 := ulcm_ne_zero _
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hlogu : Real.log (ulcm (acH K b v)) ≤ (acH K b v : ℝ) * 1.1 := by
      have h := bwDuplicate408_hanson_ulcm_log_le (acH K b v)
      linarith [h]
    have hkey : Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) ≤ 0.1 * (acH K b v : ℝ) := by
      linarith [hlogu]
    have ht0nn : (0:ℝ) ≤ (t0 : ℝ) := Nat.cast_nonneg _
    calc (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ)) * (t0 : ℝ)
        ≤ (0.1 * (acH K b v : ℝ)) * (t0 : ℝ) := mul_le_mul_of_nonneg_right hkey ht0nn
      _ = 0.1 * (acH K b v : ℝ) * (t0 : ℝ) := by ring
      _ ≤ 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
          have h2 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := hpt
          have h3 : (0:ℝ) ≤ 0.1 * (acH K b v : ℝ) := by positivity
          nlinarith [h2, h3]
  have h13c : ((Real.log (57 * r * dK K) + 2 / (57 * r * dK K)) * (acH K b v : ℝ)
        + x / (57 * r * dK K)) * ((pD0 r (dK K) σ : ℝ) + 1)
      ≤ (0.108 * acS K r b v + 0.007 * x) * acD K σ / (dK K : ℝ) := by
    have hpart := num13_hpart hr hd σ hσ
    have xpart := num13_xpart hr hd σ hσ
    have hh0 : (0:ℝ) ≤ (acH K b v : ℝ) := by positivity
    have hS : (pS r (dK K) (acH K b v) : ℝ) = 16 * (r:ℝ) * (dK K:ℝ) * (acH K b v:ℝ) := by
      simp only [pS]; push_cast; ring
    have h1 : (Real.log (57 * (r:ℝ) * (dK K:ℝ)) + 2 / (57 * (r:ℝ) * (dK K:ℝ)))
          * (acH K b v:ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
        ≤ 0.108 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ / (dK K:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hpart hh0
      rw [hS]
      have hd0 : (0:ℝ) < (dK K:ℝ) := by positivity
      rw [le_div_iff₀ hd0]
      nlinarith [h, hd0.le]
    have h2 : x / (57 * (r:ℝ) * (dK K:ℝ)) * ((pD0 r (dK K) σ : ℝ) + 1)
        ≤ 0.007 * x * pD r (dK K) σ / (dK K:ℝ) := by
      have hstep : x / (57 * (r:ℝ) * (dK K:ℝ)) * ((pD0 r (dK K) σ : ℝ) + 1)
          ≤ x / (57 * (r:ℝ) * (dK K:ℝ)) * (0.399 * ((r:ℝ) * pD r (dK K) σ)) :=
        mul_le_mul_of_nonneg_left xpart (by positivity)
      have hxe : x / (57 * (r:ℝ) * (dK K:ℝ)) * (0.399 * ((r:ℝ) * pD r (dK K) σ))
          = 0.007 * x * pD r (dK K) σ / (dK K:ℝ) := by
        field_simp
        ring
      rw [hxe] at hstep
      exact hstep
    have hgoal : ((Real.log (57 * (r:ℝ) * (dK K:ℝ)) + 2 / (57 * (r:ℝ) * (dK K:ℝ)))
          * (acH K b v:ℝ) + x / (57 * (r:ℝ) * (dK K:ℝ))) * ((pD0 r (dK K) σ : ℝ) + 1)
        = (Real.log (57 * (r:ℝ) * (dK K:ℝ)) + 2 / (57 * (r:ℝ) * (dK K:ℝ)))
            * (acH K b v:ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
          + x / (57 * (r:ℝ) * (dK K:ℝ)) * ((pD0 r (dK K) σ : ℝ) + 1) := by ring
    have hcomb : ((Real.log (57 * (r:ℝ) * (dK K:ℝ)) + 2 / (57 * (r:ℝ) * (dK K:ℝ)))
          * (acH K b v:ℝ) + x / (57 * (r:ℝ) * (dK K:ℝ))) * ((pD0 r (dK K) σ : ℝ) + 1)
        ≤ 0.108 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ / (dK K:ℝ)
          + 0.007 * x * pD r (dK K) σ / (dK K:ℝ) := by
      rw [hgoal]; linarith [h1, h2]
    have hfin : 0.108 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ / (dK K:ℝ)
          + 0.007 * x * pD r (dK K) σ / (dK K:ℝ)
        = (0.108 * acS K r b v + 0.007 * x) * acD K σ / (dK K : ℝ) := by ring
    rw [hfin] at hcomb
    exact hcomb
  obtain ⟨hTa, hTb, hTc, hTd⟩ := num_T (r := r) (d := dK K) (h := acH K b v) hr hd hh σ hσ
  -- the exponent of the estimate
  set M : ℝ := 57 * (r : ℝ) * (dK K : ℝ) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  set Θe : ℝ := ((Real.log M + 3 / M) * (acH K b v : ℝ) + x / M) * ((pD0 r (dK K) σ : ℝ) + 1)
    with hΘe
  set Ept : ℝ := lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
      + Real.log (ulcm (acH K b v)) * (t0 : ℝ) + Real.log 1.7 * (pT r (dK K) σ : ℝ) + Θe
      + 1.001 * x * acD K σ with hEpt
  -- the unfolded sum
  have hdecomp : acf φ α b k L ι v σ p J μ t0 t z =
      ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0
            * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
            * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0) := by
    simp only [acf, fAt, QJ, Qdesc, MvPolynomial.eval_sum]
    exact Finset.sum_congr rfl fun lm _ =>
      bwDuplicate408_eval_Qdesc_summand φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t
        (fun j => ellM φ α b k v L j) z lm
  -- each summand is bounded by `exp Ept`
  have hterm : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      ‖(if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0
            * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
            * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0)‖ ≤ Real.exp Ept := by
    intro lm
    by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
    · rw [if_pos hc]
      -- (1) `‖φ (p lm)‖ ≤ e^{lnp}`
      have h1 : ‖φ (p lm)‖ ≤ Real.exp (lnp φ p) := by
        have hpne : ∃ i, p i ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact H.hp0 (funext hcon)
        obtain ⟨i0, hi0⟩ := hpne
        have hφ0 : φ (p i0) ≠ 0 := by
          intro h0
          have h1' : φ (p i0) * φ ((p i0)⁻¹) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hi0, map_one]
          rw [h0, zero_mul] at h1'
          exact one_ne_zero h1'.symm
        have hpos : 0 < ‖φ (p i0)‖ := norm_pos_iff.mpr hφ0
        have hbdd : BddAbove (Set.range fun i : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) =>
            ‖φ (p i)‖) := (Set.finite_range _).bddAbove
        have hsup : 0 < ⨆ i, ‖φ (p i)‖ := lt_of_lt_of_le hpos (le_ciSup hbdd i0)
        rw [lnp, Real.exp_log hsup]
        exact le_ciSup hbdd lm
      -- (2) the `Δ`-product (`est_Pi`)
      have h2 : ‖∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)‖
          ≤ Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σ := by
        refine est_Pi H (fun i => (lm.2.2 i : ℕ)) (fun i => ?_) t ?_
        · exact Nat.lt_succ_iff.mp (lm.2.2 i).isLt
        · have h1' : ((∑ m, t m : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
            push_cast
            exact le_add_of_nonneg_left (by positivity)
          exact le_trans h1' (le_trans ht hTst)
      -- (3) `u(h)^{t₀}`
      have h3 : ‖((ulcm (acH K b v) : ℂ)) ^ t0‖
          ≤ Real.exp (Real.log (ulcm (acH K b v)) * (t0 : ℝ)) := by
        have hu : (0:ℝ) < (ulcm (acH K b v) : ℝ) := by
          have h := ulcm_pos (acH K b v)
          exact_mod_cast h
        rw [norm_pow, Complex.norm_natCast, ← Real.rpow_natCast (ulcm (acH K b v) : ℝ) t0,
          Real.rpow_def_of_pos hu]
      -- (4) the `Θ` factor
      have hwnorm : ‖((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)‖ ≤ x + (acH K b v : ℝ) := by
        have hnorm : ‖(2 : ℂ)‖ = 2 := Complex.norm_natCast 2
        have hA : ‖((2 : ℂ) ^ J)⁻¹ * z‖ ≤ x := by
          have he : ‖((2 : ℂ) ^ J)⁻¹ * z‖ = ‖z‖ / (2:ℝ) ^ J := by
            rw [norm_mul, norm_inv, norm_pow, hnorm, div_eq_mul_inv]
            ring
          rw [he, hxdef]
        have hB : ‖(((lm.1 : ℕ) : ℂ))‖ ≤ (acH K b v : ℝ) := by
          rw [Complex.norm_natCast]
          exact_mod_cast le_of_lt (lm.1).isLt
        calc ‖((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)‖
            ≤ ‖((2 : ℂ) ^ J)⁻¹ * z‖ + ‖(((lm.1 : ℕ) : ℂ))‖ := norm_add_le _ _
          _ ≤ x + (acH K b v : ℝ) := add_le_add hA hB
      have hbase : Real.exp 1 * (2 + ‖((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)‖ / (acH K b v : ℝ))
          ≤ Real.exp 1 * (3 + x / (acH K b v : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        have h2' : ‖((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)‖ / (acH K b v : ℝ)
            ≤ (x + (acH K b v : ℝ)) / (acH K b v : ℝ) :=
          div_le_div_of_nonneg_right hwnorm hhR.le
        have h3' : 2 + (x + (acH K b v : ℝ)) / (acH K b v : ℝ) = 3 + x / (acH K b v : ℝ) := by
          field_simp
          ring
        linarith
      have hexp : (acH K b v) * ((lm.2.1 : ℕ) + 1) ≤ (acH K b v) * ((pD0 r (dK K) σ) + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr (lm.2.1).isLt)
      have h4a := bwDuplicate408_Theta_bound (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v)
        ((lm.2.1 : ℕ) + 1) t0 hh1
      have h4b : (Real.exp 1 * (2 + ‖((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)‖ / (acH K b v : ℝ)))
            ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1))
          ≤ (Real.exp 1 * (3 + x / (acH K b v : ℝ))) ^ ((acH K b v) * ((pD0 r (dK K) σ) + 1)) := by
        have hbase1 : (1:ℝ) ≤ Real.exp 1 * (3 + x / (acH K b v : ℝ)) := by
          have h1 : (1:ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp 1
            linarith
          have h2 : (1:ℝ) ≤ 3 + x / (acH K b v : ℝ) := by
            have h3 : (0:ℝ) ≤ x / (acH K b v : ℝ) := by positivity
            linarith
          nlinarith [h1, h2]
        calc (Real.exp 1 * (2 + ‖((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)‖ / (acH K b v : ℝ)))
              ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1))
            ≤ (Real.exp 1 * (3 + x / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1)) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ ≤ (Real.exp 1 * (3 + x / (acH K b v : ℝ))) ^ ((acH K b v) * ((pD0 r (dK K) σ) + 1)) :=
              pow_le_pow_right₀ hbase1 hexp
      have h4c : (Real.exp 1 * (3 + x / (acH K b v : ℝ))) ^ ((acH K b v) * ((pD0 r (dK K) σ) + 1))
          = Real.exp ((((acH K b v) * ((pD0 r (dK K) σ) + 1) : ℕ) : ℝ)
              * (1 + Real.log (3 + x / (acH K b v : ℝ)))) := by
        rw [← Real.rpow_natCast (Real.exp 1 * (3 + x / (acH K b v : ℝ)))
            ((acH K b v) * ((pD0 r (dK K) σ) + 1)),
          Real.rpow_def_of_pos (by positivity),
          Real.log_mul (ne_of_gt (Real.exp_pos 1))
            (ne_of_gt (by positivity : (0:ℝ) < 3 + x / (acH K b v : ℝ))),
          Real.log_exp]
        congr 1
        ring
      have h4d : Real.log (3 + x / (acH K b v : ℝ))
          ≤ Real.log M + (3 + x / (acH K b v : ℝ)) / M - 1 := by
        have h1' : (0:ℝ) < (3 + x / (acH K b v : ℝ)) / M := by positivity
        have h2' := Real.log_le_sub_one_of_pos h1'
        rw [Real.log_div (ne_of_gt (by positivity : (0:ℝ) < 3 + x / (acH K b v : ℝ)))
          (ne_of_gt hMpos)] at h2'
        linarith
      have h4e : Real.exp ((((acH K b v) * ((pD0 r (dK K) σ) + 1) : ℕ) : ℝ)
            * (1 + Real.log (3 + x / (acH K b v : ℝ)))) ≤ Real.exp Θe := by
        apply Real.exp_le_exp.mpr
        rw [hΘe]
        have heq : (((acH K b v) * ((pD0 r (dK K) σ) + 1) : ℕ) : ℝ)
            = (acH K b v : ℝ) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [heq]
        have hne : ((acH K b v : ℝ)) ≠ 0 := ne_of_gt hhR
        have h1' : 1 + Real.log (3 + x / (acH K b v : ℝ))
            ≤ Real.log M + 3 / M + x / ((acH K b v : ℝ) * M) := by
          have h := h4d
          have hsplit : (3 + x / (acH K b v : ℝ)) / M
              = 3 / M + x / ((acH K b v : ℝ) * M) := by
            field_simp
          linarith [h, hsplit.le]
        have h2' := mul_le_mul_of_nonneg_left h1'
          (by positivity : (0:ℝ) ≤ (acH K b v : ℝ) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1))
        have h3' : (acH K b v : ℝ) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)
              * (Real.log M + 3 / M + x / ((acH K b v : ℝ) * M))
            = ((Real.log M + 3 / M) * (acH K b v : ℝ) + x / M)
              * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) := by
          field_simp
        linarith [h2', h3'.le]
      have h4 : ‖Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖
          ≤ Real.exp Θe :=
        le_trans h4a (le_trans h4b (le_trans (le_of_eq h4c) h4e))
      -- (5) the `e^{zM}` product
      have h5 : ‖∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)‖
          ≤ Real.exp (1.001 * x * acD K σ) := by
        have hprod : ∏ j : Fin r, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
            = Complex.exp (z * ∑ j, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ) * ellM φ α b k v L j) := by
          have h1' : ∀ j : Fin r, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
              = Complex.exp ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ) * (z * ellM φ α b k v L j)) := by
            intro j
            rw [← Complex.exp_nat_mul]
          rw [Finset.prod_congr rfl (fun j _ => h1' j), ← Complex.exp_sum Finset.univ]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [hprod, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hS := bwDuplicate408_ellM_sum_le H J (fun j => (lm.2.2 j : ℕ) / 2 ^ J)
          (fun j => le_trans (Nat.div_mul_le_self _ _) (Nat.lt_succ_iff.mp (lm.2.2 j).isLt))
        calc (z * ∑ j, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ) * ellM φ α b k v L j).re
            ≤ ‖z * ∑ j, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ) * ellM φ α b k v L j‖ :=
              Complex.re_le_norm _
          _ = ‖z‖ * ‖∑ j, (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ) * ellM φ α b k v L j‖ := norm_mul _ _
          _ ≤ ‖z‖ * (1.001 * acD K σ / 2 ^ J) := mul_le_mul_of_nonneg_left hS (norm_nonneg _)
          _ = 1.001 * x * acD K σ := by rw [hxdef]; ring
      -- assemble the five factors
      have hA5 : (0:ℝ) ≤ Real.exp (lnp φ p) := by positivity
      have hB5 : (0:ℝ) ≤ Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σ := by
        positivity
      have hC5 : (0:ℝ) ≤ Real.exp (Real.log (ulcm (acH K b v)) * (t0 : ℝ)) := by positivity
      have hD5 : (0:ℝ) ≤ Real.exp Θe := by positivity
      have hE5 : (0:ℝ) ≤ Real.exp (1.001 * x * acD K σ) := by positivity
      have hchain :
          ‖φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm (acH K b v) : ℂ) ^ t0
              * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
              * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)‖
            ≤ Real.exp (lnp φ p)
              * (Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σ)
              * Real.exp (Real.log (ulcm (acH K b v)) * (t0 : ℝ)) * Real.exp Θe
              * Real.exp (1.001 * x * acD K σ) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hA5)
            h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity))
            h5 (norm_nonneg _) (by positivity)
      have h17 : (1.7 : ℝ) ^ (pT r (dK K) σ)
          = Real.exp (Real.log 1.7 * (pT r (dK K) σ : ℝ)) := by
        rw [← Real.rpow_natCast (1.7 : ℝ) (pT r (dK K) σ),
          Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1.7)]
      have hexpand : Real.exp (lnp φ p)
              * (Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σ)
              * Real.exp (Real.log (ulcm (acH K b v)) * (t0 : ℝ)) * Real.exp Θe
              * Real.exp (1.001 * x * acD K σ)
            = Real.exp Ept := by
        rw [h17, hEpt, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        congr 1
        ring
      linarith [hchain, hexpand.le, hexpand.ge]
    · rw [if_neg hc]
      simp only [norm_zero]
      exact Real.exp_pos Ept |>.le
  -- the sum
  have hsum : ‖∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0
            * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
            * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0)‖
      ≤ (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ) * Real.exp Ept := by
    calc ‖∑ lm, (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0
            * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
            * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0)‖
        ≤ ∑ lm, ‖(if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0
            * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
            * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0)‖ := norm_sum_le Finset.univ _
      _ ≤ ∑ _lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ), Real.exp Ept :=
          Finset.sum_le_sum (fun lm _ => hterm lm)
      _ = (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ) * Real.exp Ept := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the cardinality
  have hcard : (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ)
      = (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℕ) : ℝ) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1) + (acH K b v : ℝ) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1) := by
    simp only [AuxIdx, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    push_cast
    ring
  have hlogN : Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ)
      ≤ 0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
    have h := h13d
    have harg : (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℕ) : ℝ) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1)
          + (acH K b v : ℝ) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1)
        = (acH K b v : ℝ) * (pD0 r (dK K) σ + 1) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1) := by
      push_cast
      ring
    rw [hcard, harg]
    exact h
  -- the final arithmetic
  have hA : (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ) + Real.log (ulcm (acH K b v)) * (t0 : ℝ)
      ≤ (acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) := by
    have hkey : Real.log (ulcm (acH K b v)) * (t0 : ℝ)
        = (acH K b v : ℝ) * (t0 : ℝ)
          + (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ)) * (t0 : ℝ) := by ring
    rw [hkey]
    have h1 : (acH K b v : ℝ) * (((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ)) ≤ (acH K b v : ℝ) * Tst := by
      refine mul_le_mul_of_nonneg_left ?_ hhR.le
      have ht' := ht
      have hcast : ((t0 + ∑ m, t m : ℕ) : ℝ) = (t0:ℝ) + ((∑ m, t m : ℕ) : ℝ) := by push_cast; ring
      linarith [ht', hcast.le, hcast.ge]
    nlinarith [h1, h13b]
  have hB : Real.log 1.7 * (pT r (dK K) σ : ℝ)
      ≤ 0.028 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt h13a) (by positivity)
  have hC : Θe ≤ (0.108 * acS K r b v + 0.007 * x) * acD K σ / (dK K : ℝ)
      + 0.0005 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ := by
    have hsplit : Θe = ((Real.log M + 2 / M) * (acH K b v : ℝ) + x / M) * ((pD0 r (dK K) σ : ℝ) + 1)
        + (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1) / (57 * (r:ℝ) * (dK K : ℝ)) := by
      rw [hΘe, hMdef]
      field_simp
      ring
    rw [hsplit]
    have h1 : ((Real.log M + 2 / M) * (acH K b v : ℝ) + x / M) * ((pD0 r (dK K) σ : ℝ) + 1)
        = ((Real.log (57 * r * dK K) + 2 / (57 * r * dK K)) * (acH K b v : ℝ)
            + x / (57 * r * dK K)) * (pD0 r (dK K) σ + 1) := by
      rw [hMdef]
    have h2 : (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1) / (57 * (r:ℝ) * (dK K : ℝ))
        ≤ 0.0005 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ :=
      bwDuplicate408_est13_corr hr hd σ hσ
    linarith [h2]
  have hPT : 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + 0.028 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + 0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
      ≤ 0.09482 * acS K r b v * acD K σ / (dK K : ℝ) := by
    have h1 : (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        ≤ 0.735 * acS K r b v * acD K σ / (dK K : ℝ) := by
      rw [le_div_iff₀ hdR]
      linarith [hTc]
    have h2 : 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + 0.028 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        + 0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)
        = 0.129 * ((acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 0.129)
    have h4 : 0.129 * (0.735 * acS K r b v * acD K σ / (dK K : ℝ))
        = 0.094815 * acS K r b v * acD K σ / (dK K : ℝ) := by ring
    have h5 : (0:ℝ) ≤ acS K r b v * acD K σ / (dK K : ℝ) :=
      div_nonneg (mul_nonneg hSnn hDnn) hdR.le
    have h6 : 0.129 * (0.735 * acS K r b v * acD K σ / (dK K : ℝ))
        ≤ 0.09482 * acS K r b v * acD K σ / (dK K : ℝ) := by
      have hc : (0.129 * 0.735 : ℝ) ≤ 0.09482 := by norm_num
      have h7 := mul_le_mul_of_nonneg_right hc h5
      calc 0.129 * (0.735 * acS K r b v * acD K σ / (dK K : ℝ))
          = (0.129 * 0.735) * (acS K r b v * acD K σ / (dK K : ℝ)) := by ring
        _ ≤ 0.09482 * (acS K r b v * acD K σ / (dK K : ℝ)) := h7
        _ = 0.09482 * acS K r b v * acD K σ / (dK K : ℝ) := by ring
    linarith [h3, h4.le, h4.ge, h6]
  have hxd : 0.007 * x * acD K σ / (dK K : ℝ) ≤ 0.007 * x * acD K σ := by
    have h2 : (0:ℝ) ≤ 0.007 * x * acD K σ := by positivity
    calc 0.007 * x * acD K σ / (dK K : ℝ)
        = 0.007 * x * acD K σ * (1 / (dK K : ℝ)) := by ring
      _ ≤ 0.007 * x * acD K σ * 1 := by
          apply mul_le_mul_of_nonneg_left _ h2
          rw [div_le_one hdR]
          exact hd1
      _ = 0.007 * x * acD K σ := by ring
  have hC' : Θe ≤ 0.108 * (acS K r b v * acD K σ / (dK K : ℝ))
      + 0.007 * (x * acD K σ / (dK K : ℝ))
      + 0.0005 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
    calc Θe ≤ (0.108 * acS K r b v + 0.007 * x) * acD K σ / (dK K : ℝ)
            + 0.0005 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ := hC
      _ = 0.108 * (acS K r b v * acD K σ / (dK K : ℝ))
          + 0.007 * (x * acD K σ / (dK K : ℝ))
          + 0.0005 * (acS K r b v * acD K σ / (dK K : ℝ)) := by ring
  have harith : Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ)
        + Ept
      ≤ lnp φ p + (acH K b v : ℝ) * Tst
        + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ + 1.008 * x * acD K σ := by
    rw [hEpt]
    have h0 : (0:ℝ) ≤ acD K σ * (dK K : ℝ)⁻¹ * acS K r b v := by positivity
    have hxx : (1.001 * x * acD K σ + 0.007 * x * acD K σ : ℝ) = 1.008 * x * acD K σ := by
      ring
    have hz : (0:ℝ) ≤ acS K r b v * acD K σ / (dK K : ℝ) :=
      div_nonneg (mul_nonneg hSnn hDnn) hdR.le
    rw [show 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ
        = 0.204 * (acS K r b v * acD K σ / (dK K : ℝ)) by ring]
    -- the linear combination of the five bounds above
    linear_combination (norm := ring_nf)
      hlogN + hA + hB + hC' + hxd + hPT + hxx + (0.00068 : ℝ) * hz <;> norm_num
  -- final
  have hNpos : (0:ℝ) < (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ) := by
    haveI : Nonempty (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :=
      ⟨(⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, Nat.succ_pos _⟩)⟩
    have h1 : 0 < Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :=
      Fintype.card_pos
    exact_mod_cast h1
  calc ‖acf φ α b k L ι v σ p J μ t0 t z‖
      = ‖∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0
            * Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
            * ∏ j, (Complex.exp (z * ellM φ α b k v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
        else 0)‖ := by rw [hdecomp]
    _ ≤ (Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℝ) * Real.exp Ept := hsum
    _ = Real.exp (Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) + Ept) := by
        have h1 : Real.exp (Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) + Ept)
            = ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) * Real.exp Ept := by
          rw [Real.exp_add, Real.exp_log hNpos]
        exact h1.symm
    _ ≤ Real.exp (lnp φ p + (acH K b v : ℝ) * Tst
          + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ + 1.008 * x * acD K σ) :=
        Real.exp_le_exp.mpr harith
    _ = Real.exp (lnp φ p + (acH K b v : ℝ) * Tst
          + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ + 1.008 * (‖z‖ / 2 ^ J) * acD K σ) := by
        rw [hxdef]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpbA_coeff_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `(u(h))^{t₀} ≤ exp(h t₀ + 0·1 h T)`, from the sorry-free `hanson_ulcm_log_le`. -/
lemma est21_dpbA_ulcm_bound {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) {t0 : ℕ}
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ)) :
    ‖((ulcm (acH K b v) : ℂ) ^ t0)‖ ≤
      Real.exp ((acH K b v : ℝ) * (t0 : ℝ) + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
  have hlog := hanson_ulcm_log_le (acH K b v)
  have hh0 : (0:ℝ) ≤ (acH K b v : ℝ) := by positivity
  have ht0nn : (0:ℝ) ≤ (t0 : ℝ) := Nat.cast_nonneg t0
  rw [norm_pow, Complex.norm_natCast]
  refine Real.le_exp_of_log_le ?_
  rw [Real.log_pow]
  nlinarith [hlog, ht0, hh0, ht0nn]

/-- Port of `Work.BW.est21_dpb_coeff_le` — the coefficient bound of the BW p. 49 `0.255` estimate.  The original lives in `Submission/Work/BW/est21_dpb_clean.lean` (line 192) and its proof should be copied; that file imports `Submission.Work.BW.est13`, which does NOT compile (its `two_pow_le_syl` clashes with `log_ulcm_le`'s declaration of the same public name), so import `Submission.Work.BW.est13_clean` instead, which has the same statements (in particular `hanson_ulcm_log_le`).

The only local helper the original proof needs is `est21_dpb_ulcm_bound` (`‖(ulcm h)^t0‖ ≤ exp(h·t0 + 0.1·h·T)`); port it too.  ANY extra declaration you make must have a name starting with `est21_dpbA_` and must be public lemma/theorem (never shadow another module's name), so that this module can be imported together with the other `est21_dpb*` ports. -/
lemma est21_dpbA_coeff_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) {t0 : ℕ} {t : Fin (r - 1) → ℕ}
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
  have hul := est21_dpbA_ulcm_bound H ht0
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
        ring_nf

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpbB_aeval_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The third conjunct of `num_13`, isolated: the `Θ`-arithmetic.  Sorry-free. -/
lemma est21_dpbB_num13_third {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (x : ℝ) (hx : 0 ≤ x) :
    ((Real.log (57 * r * d) + 2 / (57 * r * d)) * h + x / (57 * r * d)) * (pD0 r d σ + 1) ≤
      (0.108 * (pS r d h : ℝ) + 0.007 * x) * pD r d σ / d := by
  push_cast
  have hpart := num13_hpart hr hd σ hσ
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

/-- Port of `Work.BW.est21_dpb_aeval_le` — the `Θ`-evaluation bound of the BW p. 49 `0.255` estimate.  The original lives in `Submission/Work/BW/est21_dpb_clean.lean` (line 86) and its proof should be copied; that file imports `Submission.Work.BW.est13`, which does NOT compile, so nothing there is importable — you must import the sorry-free `Submission.Work.BW.est13_clean` if you need anything from `est13` (this statement does not).  The proof needs the local helper `est21_dpb_num13_third` (line 61 of `est21_dpb_clean.lean`), a sorry-free variant of the third conjunct of `num_13` built on `num13_hpart`/`num13_xpart`; port it too.  ANY extra declaration you make must have a name starting with `est21_dpbB_` and be public, so that this module can be imported together with the other `est21_dpb*` ports. -/
lemma est21_dpbB_aeval_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (t0 : ℕ) (z : ℂ)
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ))
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
        (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))‖ ≤
      Real.exp ((0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) *
        acD K σ / (dK K : ℝ)) := by
  have hHn : 0 < acH K b v := by have h := (acH_lower H).1; omega
  have hHpos : (0:ℝ) < (acH K b v : ℝ) := by exact_mod_cast hHn
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hr2' : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
  have hdr : (0:ℝ) < (dK K : ℝ) := by
    have : (0:ℕ) < dK K := Module.finrank_pos (R := ℚ) (M := K)
    exact_mod_cast this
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
    have h := est21_dpbB_num13_third H.hr (by
        have : (0:ℕ) < dK K := Module.finrank_pos (R := ℚ) (M := K); omega)
      (acH_lower H).1 σ hσ (‖z‖ / 2 ^ J + (acH K b v : ℝ)) (by positivity)
    simpa only [acS, acD, mul_comm, mul_left_comm, mul_assoc] using h
  have hTheta : ‖Theta w (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖ ≤
      (Real.exp 1 * (1 + ‖w‖ / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1)) :=
    est_Theta_yu w (acH K b v) ((lm.2.1 : ℕ) + 1) t0 (by have h := (acH_lower H).1; omega)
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

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpbC_count_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `1 ≤ dK K = [K : ℚ]`. -/
theorem est21_dpbC_one_le_dK (K : Type*) [Field K] [NumberField K] : 1 ≤ dK K := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos (R := ℚ) (M := K)
  change 1 ≤ Module.finrank ℚ K
  omega

/-- Port of `Work.BW.est21_dpb_count_le` — the summand-count bound of the BW p. 49 `0.255` estimate.  The original lives in `Submission/Work/BW/est21_dpb_clean.lean` (line 224) and its proof is a three-line consequence of `card_auxIdx` (`Fintype.card (AuxIdx …) = …`) and `num13_logN` (from `num_13`); it also uses `(acH_lower H).1` and `sigma_ge H` — copy it.  That file is not importable because it imports `Submission.Work.BW.est13`, which does not compile.  ANY extra declaration you make must have a name starting with `est21_dpbC_` and be public. -/
lemma est21_dpbC_count_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) {t0 : ℕ}
    (ht0 : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ)) :
    ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) ≤
      Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) := by
  have hlog := num13_logN H.hr (est21_dpbC_one_le_dK K) (acH_lower H).1 σ
    (fun j => sigma_ge H j)
  rw [card_auxIdx]
  refine Real.le_exp_of_log_le ?_
  push_cast
  exact hlog

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpbD_expSig_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

section Bounds

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
  {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
  {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
  {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}

/-- Port of `Work.BW.est21_dpb_log_bound`. -/
theorem est21_dpbD_log_bound {t A : ℝ} (ht : 0 ≤ t) (hA : Real.log 1000 ≤ 0.001 * A) :
    t ≤ Real.exp (0.001 * A + 0.001 * t) := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0]; positivity
  · refine Real.le_exp_of_log_le ?_
    have h1 : Real.log (t / 1000) ≤ t / 1000 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num))
    rw [Real.log_div (ne_of_gt hpos) (by norm_num : (1000:ℝ) ≠ 0)] at h1
    linarith

/-- Port of `Work.BW.est21_dpb_one_le_dK`. -/
lemma est21_dpbD_one_le_dK : 1 ≤ dK K := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos
  simp only [dK]
  omega

/-- Port of `Work.BW.est21_dpb_dK_pos_real`. -/
lemma est21_dpbD_dK_pos_real : (0:ℝ) < (dK K : ℝ) := by
  have h : 0 < dK K := lt_of_lt_of_le Nat.zero_lt_one est21_dpbD_one_le_dK
  exact_mod_cast h

/-- Port of `Work.BW.est21_dpb_lam_ne_zero`. -/
lemma est21_dpbD_lam_ne_zero (H : ACHyp φ α b k c v L α' σ ι p) : lam φ α b ≠ 0 := by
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

/-- Port of `Work.BW.est21_dpb_lambda_le`. -/
lemma est21_dpbD_lambda_le (H : ACHyp φ α b k c v L α' σ ι p) :
    ‖lam φ α b‖ ≤ Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ)) := by
  have hne := est21_dpbD_lam_ne_zero H
  have hpos : 0 < ‖lam φ α b‖ := norm_pos_iff.mpr hne
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr H.h10

/-- Port of `Work.BW.est21_dpb_num_basic`. -/
lemma est21_dpbD_num_basic (H : ACHyp φ α b k c v L α' σ ι p) :
    1000 ≤ 9 * 2 ^ r * acS K r b v * acD K σ ∧
      Real.log 1000 ≤ 0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) := by
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hS : (608:ℝ) ≤ acS K r b v :=
    (num_T H.hr est21_dpbD_one_le_dK (acH_lower H).1 σ hσ).2.2.2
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
    exact_mod_cast est21_dpbD_one_le_dK
  have hl : (1:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h4 : (4:ℝ) ≤ 2 * (r:ℝ) * (dK K : ℝ) := by
      have hdr : (0:ℝ) < (dK K : ℝ) := est21_dpbD_dK_pos_real
      nlinarith [hdr, hr1]
    linarith [Real.exp_one_lt_three]
  have hD262 : (262144:ℝ) ≤ acD K σ := by
    have h := (num_D_lower H.hr est21_dpbD_one_le_dK σ hσ).1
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
      rw [hprod, div_eq_iff (ne_of_gt est21_dpbD_dK_pos_real)]
      ring
    rw [hquot]
    have h1 : Real.log 1000 ≤ (1000:ℝ) := Real.log_le_self (by norm_num)
    linarith

/-- Port of `Work.BW.est21_dpb_lam_small`. -/
lemma est21_dpbD_lam_small (H : ACHyp φ α b k c v L α' σ ι p) :
    lam φ α b ≠ 0 ∧ ‖lam φ α b‖ ≤ 0.001 := by
  refine ⟨est21_dpbD_lam_ne_zero H, ?_⟩
  have hkey := (est21_dpbD_num_basic H).1
  have hlog1000 : Real.log 1000 ≤ 9 * 2 ^ r * acS K r b v * acD K σ :=
    le_trans (Real.log_le_self (by norm_num)) hkey
  refine le_trans (est21_dpbD_lambda_le H) ?_
  refine (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 0.001)).1 ?_
  have h1 : Real.log (0.001:ℝ) = -Real.log 1000 := by
    rw [show (0.001:ℝ) = (1000:ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h1]
  linarith [hlog1000]

/-- Port of `Work.BW.est21_dpb_expSig_le` — the `‖e^{δ_λ} − 1‖` bound of the BW p. 49 `0.255` estimate.  The original lives in `Submission/Work/BW/est21_dpb_clean.lean` (line 366); copy its proof (it uses `est14_sigbound` and the lemmas below).  That file imports `Submission.Work.BW.est13`, which does not compile, so nothing is importable from it.

IMPORTANT: in the SAME file, declare the following five lemmas too, ported verbatim from `est21_dpb_clean.lean`, PUBLIC and with EXACTLY these names (the consumer refers to them by name):
* `est21_dpbD_log_bound {t A : ℝ} (ht : 0 ≤ t) (hA : Real.log 1000 ≤ 0.001 * A) : t ≤ Real.exp (0.001 * A + 0.001 * t)`  (line 242)
* `est21_dpbD_lam_ne_zero (H : ACHyp …) : lam φ α b ≠ 0`  (line 254)
* `est21_dpbD_lambda_le (H : ACHyp …) : ‖lam φ α b‖ ≤ Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ))`  (line 282)
* `est21_dpbD_num_basic (H : ACHyp …) : 1000 ≤ 9 * 2 ^ r * acS K r b v * acD K σ ∧ Real.log 1000 ≤ 0.001 * (acS K r b v * acD K σ / (dK K : ℝ))`  (line 290)
* `est21_dpbD_lam_small (H : ACHyp …) : lam φ α b ≠ 0 ∧ ‖lam φ α b‖ ≤ 0.001`  (line 348)
Any OTHER helper must be named with the prefix `est21_dpbD_` and be public. -/
lemma est21_dpbD_expSig_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (z : ℂ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) :
    ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖ ≤
      ‖lam φ α b‖ * (‖z‖ * acD K σ / 2 ^ J) * Real.exp (0.001 * (‖z‖ * acD K σ / 2 ^ J)) := by
  have hsig := est14_sigbound H J z lm
  have hs := (est21_dpbD_lam_small H).2
  have hDDnn : (0:ℝ) ≤ acD K σ := by
    have hσpos : ∀ j, 0 < σ j := by
      intro j
      have h := sigma_ge H j
      have h2 : (0:ℝ) < 1 / (dK K : ℝ) := div_pos one_pos est21_dpbD_dK_pos_real
      linarith
    have hprod : (0:ℝ) ≤ ∏ j, σ j := le_of_lt (Finset.prod_pos (fun j _ => hσpos j))
    have h1 : (0:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
      have hr1 : (1:ℝ) ≤ (r:ℝ) := by
        have h := H.hr
        have h2 : 1 ≤ r := by omega
        exact_mod_cast h2
      have h2 : (1:ℝ) ≤ 2 * (r:ℝ) * (dK K : ℝ) := by
        have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast est21_dpbD_one_le_dK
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

end Bounds

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpbE_diff -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-! # Port of `Work.BW.est21_dpb_diff`

`est21_dpb_diff` is the identity underlying BW's comparison `f^{(J)} - g^{(J)}`: applying the
twisted derivative `∂₀^a ∏_i (∂*_i)^{t'_i}` to the descended auxiliary polynomial `Q^{(J)}` and
evaluating first with the determination `ℓ = ellM` (BW's `f`) and then with `ℓ = lamP` (BW's `g`),
the difference is the sum over the residue index `λ`, of the `g`-summand times `e^{δ_λ} - 1`.

The two ingredients are the `λ`-decomposition of the twisted derivative
(`applyDer_n_Qdesc_eq_sum`, `est21_l_vanish_n_red`) together with the evaluation of a descended
summand at `ptC ℓ z` (`est21_dpbE_eval_Qdescbase_ptC`, ported here from `est21_dpb_pt`), and the
one-line factorisation `∏ e^{zM_j n_j} - ∏ e^{zℓ_j n_j} = ∏ e^{zℓ_j n_j} (e^{δ} - 1)`
(`prod_exp_sub`, `est14_defs`). -/

/-- Evaluating a descended summand `Qdescbase lm t0` at the point `(z, e^{zℓ₁}, …)` (port of
`eval_Qdescbase_ptC` of `Submission/Work/BW/est21_dpb_pt.lean`, stated against the sorry-free
`est13_clean`). -/
lemma est21_dpbE_eval_Qdescbase_ptC {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (J : ℕ)
    (lm : AuxIdx r h D0 Dj) (t0 : ℕ) (ℓ : Fin r → ℂ) (z : ℂ) :
    MvPolynomial.eval (ptC ℓ z) (Qdescbase h D0 Dj J lm t0)
      = Theta (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) h ((lm.2.1 : ℕ) + 1) t0
          * ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J) := by
  rw [Qdescbase, MvPolynomial.eval_mul, dy0part, eval_aeval_scaled, dymon, ymon,
    eval_prod_X_succ_ptC]
  rfl

/-- Port of `est21_dpb_diff_fAt_sum`.  Evaluating the twisted derivative
`∂₀^a∏_{i:Fin n}(∂*_i)^{t'_i}Q^{(J)}(·;t₀,t)` at the point `ptC ℓ z = (z, e^{zℓ₁}, …)`: the `∂*_i`
contribute `γ_i(⌊λ/2^J⌋)^{t'_i}`, the `∂₀^a` contributes `a!·2^{-Ja}·C(a+t₀,a)` and the Hasse order
of the `Y₀`-part moves from `t₀` to `a+t₀`. -/
lemma est21_dpbE_diff_fAt_sum {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {b : Fin n → ℤ} {k : Fin n} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (a : ℕ) (t' : Fin n → ℕ)
    (z : ℂ) (ℓ : Fin r → ℂ) :
    fAt ℓ
        (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) z
      = ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
          (if estCond J μ lm then
            (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm (acH K b v) : ℂ) ^ t0
              * (∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))
              * (((a.factorial : ℂ)) * (((2 : ℂ) ^ J)⁻¹) ^ a
                  * ((Nat.choose (a + t0) a : ℕ) : ℂ)))
              * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
                  (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
              * estTorus J ℓ z (fun i => (lm.2.2 i : ℕ))
          else 0) := by
  have hmain := applyDer_n_Qdesc_eq_sum (φ := φ) b k L ι (acH K b v)
    (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t a t'
  simp only [QJ] at hmain ⊢
  rw [hmain, fAt_sum_red]
  refine Finset.sum_congr rfl fun lm _ => ?_
  rw [fAt_smul_red]
  by_cases hc : estCond J μ lm
  · rw [if_pos hc, if_pos hc]
    rw [fAt, est21_dpbE_eval_Qdescbase_ptC]
    simp only [Theta, estTorus]
    ring
  · rw [if_neg hc, if_neg hc]
    simp

/-- Port of `Work.BW.est21_dpb_diff` (the explicit `(f−g)`-decomposition of the twisted derivative, BW §17/§20).  The original lives in `Submission/Work/BW/est21_dpb_diff.lean` (line 58) — copy its proof verbatim, together with the two lemmas it uses from its own file / from `est21_dpb_pt.lean`:
* `est21_dpbE_diff_fAt_sum` = the lemma `est21_dpb_diff_fAt_sum` of `est21_dpb_diff.lean` (line 27),
* `est21_dpbE_eval_Qdescbase_ptC` = the lemma `eval_Qdescbase_ptC` of `Submission/Work/BW/est21_dpb_pt.lean` (line 17).
All those files import `Submission.Work.BW.est13`, which does NOT compile, so import `Submission.Work.BW.est13_clean` instead (it provides `eval_aeval_scaled` and `eval_prod_X_succ_ptC`, the two lemmas `eval_Qdescbase_ptC` needs).  Also replace `import Submission.Work.BW.est21_l_vanish_n` by `Submission.Work.BW.est21_l_vanish_n_red`: there the lemmas `fAt_sum` and `fAt_smul` are called `fAt_sum_red` and `fAt_smul_red` (use those names in the proof), while `applyDer_n_Qdesc_eq_sum` keeps its name.  ANY extra declaration must have a name starting with `est21_dpbE_` and be public. -/
theorem est21_dpbE_diff {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (a : ℕ) (t' : Fin n → ℕ) (z : ℂ) :
    fAt (ellM φ α b k v L)
        (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) z
      - fAt (fun j => lamP φ α v L j)
        (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) z
    = ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        (if estCond J μ lm then
            (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm (acH K b v) : ℂ) ^ t0
              * (∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))
              * (((a.factorial : ℂ)) * (((2 : ℂ) ^ J)⁻¹) ^ a
                  * ((Nat.choose (a + t0) a : ℕ) : ℂ)))
              * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
                  (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
              * estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
              * (Complex.exp (estSig φ α b k v L J z lm) - 1)
          else 0) := by
  rw [est21_dpbE_diff_fAt_sum (ℓ := fun j => ellM φ α b k v L j) (z := z)
        J μ t0 t a t',
      est21_dpbE_diff_fAt_sum (ℓ := fun j => lamP φ α v L j) (z := z) J μ t0 t a t',
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun lm _ => ?_
  by_cases hc : estCond J μ lm
  · rw [if_pos hc, if_pos hc, if_pos hc]
    have hT : estTorus J (fun j => ellM φ α b k v L j) z (fun i => (lm.2.2 i : ℕ))
        - estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
        = estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
          * (Complex.exp (estSig φ α b k v L J z lm) - 1) := by
      have h := prod_exp_sub (a := fun j => z * ellM φ α b k v L j)
        (b := fun j => z * lamP φ α v L j) (n := fun j => (lm.2.2 j : ℕ) / 2 ^ J)
      have hsum : (∑ j, ((((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℂ)
            * (z * ellM φ α b k v L j - z * lamP φ α v L j)))
          = estSig φ α b k v L J z lm := by
        rw [estSig]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum] at h
      exact h
    have hT1 : estTorus J (fun j => ellM φ α b k v L j) z (fun i => (lm.2.2 i : ℕ))
        = estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
          + estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
            * (Complex.exp (estSig φ α b k v L J z lm) - 1) := by
      rw [← hT]; ring
    rw [hT1]
    ring
  · rw [if_neg hc, if_neg hc, if_neg hc]
    ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_17 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num_17`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

open scoped BigOperators

/-- `pD r d σ` is bounded below by a positive constant (independent of `σ` beyond
`σ_j ≥ 1/d`), since `(32d)^{r+1} · ∏σ_j ≥ 32^{r+1} d`. Used downstream by `num_17`. -/
private lemma bwLocal414_one_le_pD {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : (1 : ℝ) ≤ pD r d σ := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdRpos : (0 : ℝ) < (d : ℝ) := by linarith
  -- 4 ≤ r^r
  have hRr : (4 : ℝ) ≤ (r : ℝ) ^ r := by
    have h1 : ((2 : ℝ) ^ 2) ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hrR 2
    have h2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ r :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (r : ℝ)) hr
    have h3 : ((2 : ℝ) ^ 2 : ℝ) = 4 := by norm_num
    rw [h3] at h1
    exact le_trans h1 h2
  -- 32^r ≤ ∏_j (32 d σ_j)
  have hprod2 : (32 : ℝ) ^ r ≤ ∏ j : Fin r, (32 * (d : ℝ) * σ j) := by
    have h := Finset.prod_le_prod (s := Finset.univ)
        (f := fun _ : Fin r => (32 : ℝ)) (g := fun j : Fin r => 32 * (d : ℝ) * σ j)
        (fun i _ => by norm_num)
        (fun j _ => by
          have h1 : 32 * (d : ℝ) * (1 / (d : ℝ)) ≤ 32 * (d : ℝ) * σ j :=
            mul_le_mul_of_nonneg_left (hσ j) (by positivity : (0 : ℝ) ≤ 32 * (d : ℝ))
          have h2 : 32 * (d : ℝ) * (1 / (d : ℝ)) = (32 : ℝ) := by
            rw [mul_assoc, mul_one_div, div_self (ne_of_gt hdRpos), mul_one]
          linarith [h1, h2])
    simpa [Finset.prod_const, Fintype.card_fin] using h
  have hsplit : ∏ j : Fin r, (32 * (d : ℝ) * σ j)
      = ((32 : ℝ) * (d : ℝ)) ^ r * ∏ j, σ j := by
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_const, Fintype.card_fin]
  -- (32d)^{r+1} ∏σ ≥ 32^{r+1} d
  have hBE : (32 : ℝ) ^ (r + 1) * (d : ℝ)
      ≤ ((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j := by
    have step : ((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j
        = 32 * (d : ℝ) * (((32 : ℝ) * (d : ℝ)) ^ r * ∏ j, σ j) := by
      rw [pow_succ]; ring
    rw [step, ← hsplit]
    have hmul := mul_le_mul_of_nonneg_left hprod2 (by positivity : (0 : ℝ) ≤ 32 * (d : ℝ))
    calc (32 : ℝ) ^ (r + 1) * (d : ℝ) = 32 * (d : ℝ) * 32 ^ r := by rw [pow_succ]; ring
      _ ≤ 32 * (d : ℝ) * ∏ j : Fin r, (32 * (d : ℝ) * σ j) := hmul
  -- log (2rd) ≥ 1
  have hlog : (1 : ℝ) ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (r : ℝ) * (d : ℝ) := by nlinarith [hrR, hdR]
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)]
      linarith [Real.exp_one_lt_d9]
    exact le_trans hlog4 (Real.log_le_log (by norm_num) h4)
  -- reassociate pD
  have hform : pD r d σ = 2 * (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j)
      * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    unfold pD; ring
  rw [hform]
  have hX0 : (0 : ℝ) ≤ (32 : ℝ) ^ (r + 1) * (d : ℝ) := by positivity
  have hR0 : (0 : ℝ) ≤ (r : ℝ) ^ r := by positivity
  have hσ0 : (0 : ℝ) ≤ ∏ j, σ j :=
    Finset.prod_nonneg (fun j _ => le_trans (by positivity) (hσ j))
  have hY0 : (0 : ℝ) ≤ ((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j :=
    mul_nonneg (by positivity) hσ0
  have hmain : 2 * 4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ)) * 1
      ≤ 2 * (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j)
        * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    have hRY0 : (0 : ℝ) ≤ (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j) :=
      mul_nonneg hR0 hY0
    have h4X : 4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ))
        ≤ (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j) := by
      have a : 4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ)) ≤ (r : ℝ) ^ r * ((32 : ℝ) ^ (r + 1) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hRr hX0
      have b : (r : ℝ) ^ r * ((32 : ℝ) ^ (r + 1) * (d : ℝ))
          ≤ (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j) :=
        mul_le_mul_of_nonneg_left hBE hR0
      linarith
    have hfin2 : 4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ))
        ≤ ((r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j))
          * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
      have b : (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j)
          ≤ ((r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j))
            * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hlog hRY0
        simpa using h
      linarith
    have e : 2 * 4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ)) * 1
        = 2 * (4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ))) := by ring
    have e2 : 2 * (r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j)
          * Real.log (2 * (r : ℝ) * (d : ℝ))
        = 2 * ((r : ℝ) ^ r * (((32 : ℝ) * (d : ℝ)) ^ (r + 1) * ∏ j, σ j)
            * Real.log (2 * (r : ℝ) * (d : ℝ))) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left hfin2 (by norm_num : (0 : ℝ) ≤ 2)
  have hge1 : (1 : ℝ) ≤ 2 * 4 * ((32 : ℝ) ^ (r + 1) * (d : ℝ)) * 1 := by
    have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ (r + 1) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) (Nat.zero_le (r + 1))
      simpa using this
    nlinarith [h32, hdR]
  linarith [hmain, hge1]

/-- BW §17 decimals: `(n−1)eD + T log 1·7 ≤ 0·06hT` (uses `h ≥ 5n`, `T ≥ 11·75rD − 1`); `T log 2 < 0·027 SD/d`; hence 0·226, 0·255, 0·282 and 1·133, −7·893. Checked numerically (ratios ≤ 0·61, 0·993). -/
theorem num_17 {r d h n : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) (hn : 5 * n ≤ h)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    ((n : ℝ) - 1) * Real.exp 1 * pD r d σ + pT r d σ * Real.log 1.7 ≤ 0.06 * h * pT r d σ ∧
      pT r d σ * Real.log 2 < 0.027 * (pS r d h : ℝ) * pD r d σ / d := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdRpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hhR : (19 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hnR : (5 : ℝ) * (n : ℝ) ≤ (h : ℝ) := by
    have h5 : ((5 * n : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hn
    push_cast at h5
    linarith
  have hD1 : (1 : ℝ) ≤ pD r d σ := bwLocal414_one_le_pD hr hd σ hσ
  have hD0 : (0 : ℝ) ≤ pD r d σ := le_trans zero_le_one hD1
  -- T bounds
  have hTup : (pT r d σ : ℝ) ≤ 11.75 * (r : ℝ) * pD r d σ := by
    have hx0 : (0 : ℝ) ≤ 11.75 * (r : ℝ) * pD r d σ := by nlinarith [hD1, hrR]
    simp only [pT]
    exact Nat.floor_le hx0
  have hTlow : 11.75 * (r : ℝ) * pD r d σ - 1 ≤ (pT r d σ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((11.75 : ℝ) * (r : ℝ) * pD r d σ)
    simp only [pT]
    linarith [hlt]
  have hTlow22 : (22.5 : ℝ) * pD r d σ ≤ (pT r d σ : ℝ) := by
    have hfac : (1 : ℝ) ≤ 11.75 * (r : ℝ) - 22.5 := by nlinarith [hrR]
    have hmul : (1 : ℝ) * 1 ≤ (11.75 * (r : ℝ) - 22.5) * pD r d σ :=
      mul_le_mul hfac hD1 zero_le_one (by linarith [hfac])
    have hkey : (22.5 : ℝ) * pD r d σ ≤ 11.75 * (r : ℝ) * pD r d σ - 1 := by nlinarith [hmul]
    linarith [hkey, hTlow]
  have hlog17 : Real.log 1.7 ≤ 0.7 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.7)
    linarith
  have hexp : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexppos : (0 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  constructor
  · -- first inequality
    by_cases hn4 : 4 ≤ n
    · -- n ≥ 4
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hnm1 : (n : ℝ) - 1 ≤ (n : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith
      have hA : (0.125 : ℝ) * (n : ℝ) ≤ 0.06 * (h : ℝ) - Real.log 1.7 := by
        have h5 : (0.3 : ℝ) * (n : ℝ) ≤ 0.06 * (h : ℝ) := by nlinarith [hnR]
        nlinarith [h5, hlog17, hn4R]
      have hL : ((n : ℝ) - 1) * Real.exp 1 * pD r d σ ≤ (n : ℝ) * 2.72 * pD r d σ := by
        have hfac : (0 : ℝ) ≤ Real.exp 1 * pD r d σ := mul_nonneg hexppos hD0
        calc ((n : ℝ) - 1) * Real.exp 1 * pD r d σ
            = ((n : ℝ) - 1) * (Real.exp 1 * pD r d σ) := by ring
          _ ≤ (n : ℝ) * (Real.exp 1 * pD r d σ) := mul_le_mul_of_nonneg_right hnm1 hfac
          _ = (n : ℝ) * Real.exp 1 * pD r d σ := by ring
          _ ≤ (n : ℝ) * 2.72 * pD r d σ := by
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hn0) hD0
      have hAT : (0.125 * (n : ℝ)) * (22.5 * pD r d σ)
          ≤ (0.06 * (h : ℝ) - Real.log 1.7) * (pT r d σ : ℝ) := by
        have hc : (0 : ℝ) ≤ 22.5 * pD r d σ := by linarith [hD1]
        exact mul_le_mul hA hTlow22 hc (by linarith [hA])
      have hfin : ((n : ℝ) - 1) * Real.exp 1 * pD r d σ
          ≤ (0.06 * (h : ℝ) - Real.log 1.7) * (pT r d σ : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hge : (n : ℝ) * 2.72 * pD r d σ ≤ (0.125 * (n : ℝ)) * (22.5 * pD r d σ) := by
          nlinarith [hD1, hn0]
        linarith [hL, hAT, hge]
      have hid : (0.06 * (h : ℝ) - Real.log 1.7) * (pT r d σ : ℝ) + (pT r d σ : ℝ) * Real.log 1.7
          = 0.06 * (h : ℝ) * (pT r d σ : ℝ) := by ring
      linarith [hfin, hid]
    · -- n ≤ 3
      have hn3 : n ≤ 3 := by omega
      have hnm1 : (n : ℝ) - 1 ≤ 2 := by
        have hle : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
        linarith
      have hA : (0.44 : ℝ) ≤ 0.06 * (h : ℝ) - Real.log 1.7 := by
        have h19 : (1.14 : ℝ) ≤ 0.06 * (h : ℝ) := by nlinarith [hhR]
        linarith
      have hL : ((n : ℝ) - 1) * Real.exp 1 * pD r d σ ≤ 2 * 2.72 * pD r d σ := by
        have hfac : (0 : ℝ) ≤ Real.exp 1 * pD r d σ := mul_nonneg hexppos hD0
        calc ((n : ℝ) - 1) * Real.exp 1 * pD r d σ
            = ((n : ℝ) - 1) * (Real.exp 1 * pD r d σ) := by ring
          _ ≤ 2 * (Real.exp 1 * pD r d σ) := mul_le_mul_of_nonneg_right hnm1 hfac
          _ = 2 * Real.exp 1 * pD r d σ := by ring
          _ ≤ 2 * 2.72 * pD r d σ := by
              exact mul_le_mul_of_nonneg_right (by nlinarith [hexp]) hD0
      have hAT : (0.44 : ℝ) * (22.5 * pD r d σ)
          ≤ (0.06 * (h : ℝ) - Real.log 1.7) * (pT r d σ : ℝ) := by
        have hc : (0 : ℝ) ≤ 22.5 * pD r d σ := by linarith [hD1]
        exact mul_le_mul hA hTlow22 hc (by linarith [hA])
      have hfin : ((n : ℝ) - 1) * Real.exp 1 * pD r d σ
          ≤ (0.06 * (h : ℝ) - Real.log 1.7) * (pT r d σ : ℝ) := by
        have hge : 2 * 2.72 * pD r d σ ≤ (0.44 : ℝ) * (22.5 * pD r d σ) := by nlinarith [hD1]
        linarith [hL, hAT, hge]
      have hid : (0.06 * (h : ℝ) - Real.log 1.7) * (pT r d σ : ℝ) + (pT r d σ : ℝ) * Real.log 1.7
          = 0.06 * (h : ℝ) * (pT r d σ : ℝ) := by ring
      linarith [hfin, hid]
  · -- second inequality
    have hpS : (pS r d h : ℝ) = 16 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
      simp only [pS, Nat.cast_mul, Nat.cast_ofNat]
    have hRHS : 0.027 * (pS r d h : ℝ) * pD r d σ / (d : ℝ)
        = 0.432 * (r : ℝ) * (h : ℝ) * pD r d σ := by
      rw [hpS]
      have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdRpos
      field_simp
      ring
    rw [hRHS]
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2 : 11.75 * Real.log 2 < 0.432 * (h : ℝ) := by
      have h1 : 11.75 * Real.log 2 < 11.75 * 0.6931471808 := by nlinarith [Real.log_two_lt_d9]
      have h2 : (0.432 : ℝ) * 19 ≤ 0.432 * (h : ℝ) := by nlinarith [hhR]
      nlinarith [h1, h2]
    have hrpos : (0 : ℝ) < (r : ℝ) := by linarith [hrR]
    have hrDpos : (0 : ℝ) < (r : ℝ) * pD r d σ := mul_pos hrpos (lt_of_lt_of_le zero_lt_one hD1)
    have hbound : (pT r d σ : ℝ) * Real.log 2 ≤ 11.75 * (r : ℝ) * pD r d σ * Real.log 2 :=
      mul_le_mul_of_nonneg_right hTup (le_of_lt hlog2pos)
    have hstrict : 11.75 * (r : ℝ) * pD r d σ * Real.log 2
        < 0.432 * (r : ℝ) * (h : ℝ) * pD r d σ := by
      have hh := mul_lt_mul_of_pos_right hlog2 hrDpos
      nlinarith [hh]
    linarith [hbound, hstrict]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpb_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The purely real-arithmetic core of (21).  With `H = h`, `S = 16 r d h`, `T = ⌊11.75 r D⌋`,
`D` the parameter of §13, the "non-`X`" part of the estimate
`0.001hT + neD + T log 2 + T log 1.7 + 0.007(X+h)D/d ≤ 0.255 SD/d` reduces (after moving the
`S`-terms whose coefficients differ by `0.146`) to
`0.101 hT + neD + T(log 2 + log 1.7) + 0.007 hD/d ≤ 0.146·16 r hD = 2.336 r hD`.
We use `n ≤ h/5`, `T ≤ 11.75 r D`, `r ≥ 2`, `h ≥ 19`. -/
private lemma bwLocal415_key_arith (d H D T r n e l2 l17 q : ℝ)
    (_hd : 1 ≤ d) (hH : 19 ≤ H) (hn : 5*n ≤ H) (hr : 2 ≤ r) (hD : 0 ≤ D)
    (hT : T ≤ 11.75*r*D) (hT0 : 0 ≤ T) (hn0 : 0 ≤ n) (he : e ≤ 2.7182818286)
    (he0 : 0 ≤ e) (hl2 : l2 ≤ 0.6931471808) (_hl20 : 0 ≤ l2) (hl17 : l17 ≤ 0.532)
    (_hl170 : 0 ≤ l17) (hq : q ≤ 1) (_hq0 : 0 ≤ q) :
    0.101*H*T + n*e*D + T*l2 + T*l17 + 0.007*H*D*q ≤ 2.336*r*H*D := by
  have hn0' : (0:ℝ) ≤ n := hn0
  have hH0 : (0:ℝ) ≤ H := by linarith
  have hr0 : (0:ℝ) ≤ r := by linarith
  have hHD : (0:ℝ) ≤ H*D := mul_nonneg hH0 hD
  -- `0.101 H T ≤ 1.18675 r H D`
  have hA : 0.101*H*T ≤ 1.186750*(r*H*D) := by
    have h1 : 0.101*H*T ≤ 0.101*H*(11.75*r*D) :=
      mul_le_mul_of_nonneg_left hT (by nlinarith [hH0])
    nlinarith [h1, hD, hr0, hH0]
  -- `n e D ≤ (e/5) H D ≤ 0.543661 H D`
  have hB : n*e*D ≤ 0.543661*(H*D) := by
    have hn' : n ≤ H/5 := by linarith
    have h1 : n*e ≤ (H/5)*2.7182818286 := by nlinarith [hn', he, hn0', he0, hH0]
    have h2 : n*e*D ≤ (H/5)*2.7182818286*D := mul_le_mul_of_nonneg_right h1 hD
    nlinarith [h2, hHD, hH0, hD]
  -- `T log 2 ≤ 8.1444795 r D`
  have hC : T*l2 ≤ 8.1444795*(r*D) := by
    have h1 : T*l2 ≤ T*0.6931471808 := mul_le_mul_of_nonneg_left hl2 hT0
    have h2 : T*0.6931471808 ≤ (11.75*r*D)*0.6931471808 :=
      mul_le_mul_of_nonneg_right hT (by norm_num)
    nlinarith [h1, h2]
  -- `T log 1.7 ≤ 6.251 r D`
  have hD' : T*l17 ≤ 6.251*(r*D) := by
    have h1 : T*l17 ≤ T*0.532 := mul_le_mul_of_nonneg_left hl17 hT0
    have h2 : T*0.532 ≤ (11.75*r*D)*0.532 := mul_le_mul_of_nonneg_right hT (by norm_num)
    nlinarith [h1, h2]
  -- `0.007 H D q ≤ 0.007 H D`
  have hE : 0.007*H*D*q ≤ 0.007*(H*D) := by
    have h1 : H*D*q ≤ H*D*1 := mul_le_mul_of_nonneg_left hq hHD
    nlinarith [h1]
  -- `H D ≤ r H D / 2` and `14.3954795 r D ≤ 0.8739195 r H D` (from `H ≥ 19`)
  have hS1 : 0.550661*(H*D) ≤ 0.2753305*(r*H*D) := by nlinarith [hHD, hr, hH0, hD]
  have hS2 : 14.3954795*(r*D) ≤ 0.8739195*(r*H*D) := by nlinarith [hD, hr0, hH]
  linarith [hA, hB, hC, hD', hE, hS1, hS2]

theorem est21_dpb_arith {K : Type*} [Field K] [NumberField K] {n r : ℕ} {b : Fin n → ℤ} {v : ℕ}
    {σ : Fin r → ℝ} (hr : 2 ≤ r) (hh : 19 ≤ acH K b v) (h5n : 5 * n ≤ acH K b v)
    (hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j) {X : ℝ} (hX : 0 ≤ X) :
    0.001 * (acH K b v : ℝ) * acT K σ + (n : ℝ) * Real.exp 1 * acD K σ
      + acT K σ * Real.log 2 + acT K σ * Real.log 1.7 + 0.1 * (acH K b v : ℝ) * acT K σ
      + (0.108 * acS K r b v + 0.007 * (X + (acH K b v : ℝ))) * acD K σ / (dK K : ℝ)
      + X * acD K σ + 0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) + 0.002 * X * acD K σ
    ≤ (0.255 / (dK K : ℝ)) * acS K r b v * acD K σ + 1.01 * X * acD K σ := by
  set d : ℝ := (dK K : ℝ) with hd_def
  set H : ℝ := (acH K b v : ℝ) with hH_def
  set D : ℝ := acD K σ with hD_def
  set T : ℝ := acT K σ with hT_def
  set S : ℝ := acS K r b v with hS_def
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ (r:ℝ) := by linarith
  have hd1 : (1:ℝ) ≤ d := by
    rw [hd_def]
    have : (0:ℕ) < dK K := Module.finrank_pos
    exact_mod_cast this
  have hd0 : (0:ℝ) < d := by linarith
  have hH19 : (19:ℝ) ≤ H := by rw [hH_def]; exact_mod_cast hh
  have hn5 : (5:ℝ)*(n:ℝ) ≤ H := by rw [hH_def]; exact_mod_cast h5n
  -- `D ≥ 0`
  have hD0 : (0:ℝ) ≤ D := by
    rw [hD_def]; simp only [acD, pD]
    have hlog : (0:ℝ) ≤ Real.log (2*(r:ℝ)*(dK K:ℝ)) := by
      apply Real.log_nonneg; nlinarith
    have hprod : (0:ℝ) ≤ ∏ j, σ j := by
      apply Finset.prod_nonneg
      intro j _
      have : (0:ℝ) ≤ 1/(dK K:ℝ) := by positivity
      linarith [hσ j]
    have h1 : (0:ℝ) ≤ (r:ℝ)^r := pow_nonneg hr0 r
    have h2 : (0:ℝ) ≤ (32*(dK K:ℝ))^(r+1) := pow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h1) h2) hlog) hprod
  have hT0 : (0:ℝ) ≤ T := by rw [hT_def]; simp only [acT]; positivity
  -- `T ≤ 11.75 r D`
  have hTle : T ≤ 11.75 * (r:ℝ) * D := by
    have h2 : T = ((⌊(11.75:ℝ) * (r:ℝ) * pD r (dK K) σ⌋₊ : ℕ) : ℝ) := by
      simp only [hT_def, acT, pT]
    have hD0' : (0:ℝ) ≤ pD r (dK K) σ := hD0
    rw [h2]
    exact Nat.floor_le (by nlinarith [hD0', hr0])
  -- `S = 16 r d H`
  have hS : S = 16 * (r:ℝ) * d * H := by
    rw [hS_def, hd_def, hH_def]
    simp only [acS, pS]
    push_cast
    ring
  -- the `S`-free part of the left-hand side
  have hkey' : 0.101*H*T + (n:ℝ)*Real.exp 1*D + T*Real.log 2 + T*Real.log 1.7 + 0.007*H*D/d
      ≤ 2.336*(r:ℝ)*H*D := by
    have := bwLocal415_key_arith d H D T (r:ℝ) (n:ℝ) (Real.exp 1) (Real.log 2) (Real.log 1.7) (1/d)
      (by linarith) hH19 hn5 hr2 hD0 hTle hT0 (by positivity)
      (le_of_lt Real.exp_one_lt_d9) (le_of_lt (Real.exp_pos 1))
      (le_of_lt Real.log_two_lt_d9) (Real.log_nonneg (by norm_num))
      (le_of_lt num13_log_17_lt) (Real.log_nonneg (by norm_num))
      (by rw [div_le_one hd0]; exact hd1) (by positivity)
    simpa [div_eq_mul_inv] using this
  have hX0 : (0:ℝ) ≤ X := hX
  have hXD : (0:ℝ) ≤ X*D := mul_nonneg hX0 hD0
  -- the `X`-part: `0.007 X D/d + 1.002 X D ≤ 1.01 X D`
  have hXp' : 0.007*X*D/d + 1.002*X*D ≤ 1.01*X*D := by
    have h1 : 0.007*X*D/d ≤ 0.007*X*D := by
      rw [div_le_iff₀ hd0]
      nlinarith [hXD, hd1]
    nlinarith [h1, hXD]
  -- clear denominators from the two parts
  have hkey'' : 0.101*H*T*d + (n:ℝ)*Real.exp 1*D*d + T*Real.log 2*d + T*Real.log 1.7*d + 0.007*H*D
      ≤ 2.336*(r:ℝ)*H*D*d := by
    have h := mul_le_mul_of_nonneg_right hkey' (le_of_lt hd0)
    have h1 : (0.007*H*D/d) * d = 0.007*H*D := by field_simp
    nlinarith [h, h1]
  have hXp'' : 0.007*X*D + 1.002*X*D*d ≤ 1.01*X*D*d := by
    have h := mul_le_mul_of_nonneg_right hXp' (le_of_lt hd0)
    have h1 : (0.007*X*D/d) * d = 0.007*X*D := by field_simp
    nlinarith [h, h1]
  rw [hS]
  field_simp
  linarith [hkey'', hXp'']

end Work.BW

end

/- SOURCE: Submission.Work.BW.est_gamma_log -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, fix round 21:05) -- node `est_gamma_log`.
Definitions in `Submission.Work.BW.DefsAC`; the elementary facts about the modified height and the
sibling `est_gamma` come from `Submission.Work.BW.est_gamma`.

===== FIXES_2105.md (excerpt) =====
* **`est_gamma_log`.** Both bounds for all `i : Fin n`. The proof is identical to `est_gamma`'s;
  for `i = k` the row is `0`.
  * Consumers: `est21_l` (H325's child), and through it `est21` and `est22`.

BW's `a(t')` (§17) runs over **all** `n` operators `b_k ∂/∂z_i`, since `ellM_eq_sum_derVec` sums
over `i : Fin n`.  It therefore needs `|γ_i(λ) log α_i| ≤ e^{h+1}D` for every `i : Fin n`.  The
proved `est_gamma` gives this only for `i = ι m`.
-/

namespace Work.BW

/-- BW §13/§17 in the general form needed by §17: for any index `i0` of the coefficient vector
(distinct from the distinguished index `k`), any `X` with `‖X‖ ≤ d·h'(α_{i0})` satisfies
`‖γ_{i0} · X‖ ≤ e^{hL} 2^v D ≤ e^{h+1} D`.  Same proof as `est_gamma_aux`, the two columns `i0`
and `k` being distinct. -/
private lemma bwLocal416_est_gamma_aux_gen {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (i0 : Fin n) (hi0 : i0 ≠ k) (lm : Fin r → ℕ)
    (hlm : ∀ j, lm j ≤ pDj r (dK K) σ j) (X : ℂ)
    (hX : ‖X‖ ≤ (dK K : ℝ) * BakerWustholz.modifiedHeight φ (α i0)) :
    ‖gam b k L i0 lm * X‖ ≤ Real.exp ((acH K b v : ℝ) + 1) * pD r (dK K) σ := by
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
  -- §11 applied to the two distinct columns `i0` and `k` of the row `i`
  have htwo : ∀ i : Fin r,
      |((L i i0 : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i0)
        + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k) ≤ (2 : ℝ) ^ v * σ i := by
    intro i
    have hpair : |((L i i0 : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i0)
        + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k)
        ≤ ∑ t : Fin n, |((L i t : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α t) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i0, k} : Finset (Fin n)))
        (f := fun t => |((L i t : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α t))
        (Finset.subset_univ _) (fun x _ _ => mul_nonneg (abs_nonneg _) (hmh_nonneg x))
      rwa [Finset.sum_insert (by simp [hi0]), Finset.sum_singleton] at hsub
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
      |((derVec b k L i0 i : ℤ) : ℝ)| * (lm i : ℝ) * ‖X‖
        ≤ Real.exp (hL b (dK K)) * (dK K : ℝ) * (2 : ℝ) ^ v * σ i * (lm i : ℝ) := by
    intro i
    have hscale : (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) * ‖X‖
        ≤ (dK K : ℝ) * ((2 : ℝ) ^ v * σ i) := by
      have hmhjk : BakerWustholz.modifiedHeight φ (α i0)
          ≤ BakerWustholz.modifiedHeight φ (α k) := hmhle i0
      have step : (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) * ‖X‖
          ≤ (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|)
              * ((dK K : ℝ) * BakerWustholz.modifiedHeight φ (α i0)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      have step2 : (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|)
            * ((dK K : ℝ) * BakerWustholz.modifiedHeight φ (α i0))
          ≤ (dK K : ℝ) * ((2 : ℝ) ^ v * σ i) := by
        have hk : |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i0)
            ≤ |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k) :=
          mul_le_mul_of_nonneg_left hmhjk (abs_nonneg _)
        calc (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|)
              * ((dK K : ℝ) * BakerWustholz.modifiedHeight φ (α i0))
            = (dK K : ℝ) * (|((L i i0 : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i0)
                + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i0)) := by ring
          _ ≤ (dK K : ℝ) * (|((L i i0 : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α i0)
                + |((L i k : ℤ) : ℝ)| * BakerWustholz.modifiedHeight φ (α k)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hd); linarith
          _ ≤ (dK K : ℝ) * ((2 : ℝ) ^ v * σ i) :=
              mul_le_mul_of_nonneg_left (htwo i) (le_of_lt hd)
      exact step.trans step2
    have h1 : |((derVec b k L i0 i : ℤ) : ℝ)|
        ≤ Real.exp (hL b (dK K)) * (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) := by
      have hcast : ((derVec b k L i0 i : ℤ) : ℝ)
          = (b k : ℝ) * (L i i0 : ℝ) - (b i0 : ℝ) * (L i k : ℝ) := by
        simp only [derVec, Int.cast_sub, Int.cast_mul]
      rw [hcast]
      calc |(b k : ℝ) * (L i i0 : ℝ) - (b i0 : ℝ) * (L i k : ℝ)|
          ≤ |(b k : ℝ) * (L i i0 : ℝ)| + |(b i0 : ℝ) * (L i k : ℝ)| := abs_sub _ _
        _ = |(b k : ℝ)| * |(L i i0 : ℝ)| + |(b i0 : ℝ)| * |(L i k : ℝ)| := by
            rw [abs_mul, abs_mul]
        _ ≤ Real.exp (hL b (dK K)) * |(L i i0 : ℝ)|
              + Real.exp (hL b (dK K)) * |(L i k : ℝ)| := by
            gcongr
            · exact hb k
            · exact hb i0
        _ = Real.exp (hL b (dK K)) * (|(L i i0 : ℝ)| + |(L i k : ℝ)|) := by ring
    calc |((derVec b k L i0 i : ℤ) : ℝ)| * (lm i : ℝ) * ‖X‖
        ≤ (Real.exp (hL b (dK K)) * (|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|))
            * (lm i : ℝ) * ‖X‖ := by gcongr
      _ = Real.exp (hL b (dK K)) * (lm i : ℝ)
            * ((|((L i i0 : ℤ) : ℝ)| + |((L i k : ℤ) : ℝ)|) * ‖X‖) := by ring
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
  have hgnorm : ‖gam b k L i0 lm‖
      ≤ ∑ i : Fin r, |((derVec b k L i0 i : ℤ) : ℝ)| * (lm i : ℝ) := by
    rw [gam]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
  calc ‖gam b k L i0 lm‖ * ‖X‖
      ≤ (∑ i : Fin r, |((derVec b k L i0 i : ℤ) : ℝ)| * (lm i : ℝ)) * ‖X‖ :=
        mul_le_mul_of_nonneg_right hgnorm (norm_nonneg _)
    _ = ∑ i : Fin r, |((derVec b k L i0 i : ℤ) : ℝ)| * (lm i : ℝ) * ‖X‖ := by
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


/-- BW §17 (p. 48–49): for EVERY index `i : Fin n` (not only the chosen `ι m`), `|γ_i(λ)| ≤ e^{h+1}D` and `|γ_i(λ) log α_i| ≤ e^{h+1}D` for `λ_j ≤ D_j`, where `γ_i(λ) = Σ_j (b_k L_{ji} − b_i L_{jk}) λ_j`. Proof as `est_gamma`: `|b| ≤ e^{h'(L)}`, `|log α_i| ≤ d h'(α_i) ≤ d h'(α_k)` (`Standing`), the two terms `|L_{ji}| h'(α_i) + |L_{jk}| h'(α_k)` sit in one BH sum `≤ 2^v σ_j` (for `i = k` the row is `0`), `Σ_j dσ_jλ_j ≤ D`, `e^{h'(L)}2^v ≤ e^{h+1}`. Needed by `est21_l` for BW's `a(t')`, which runs over all `n` operators `b_k ∂/∂z_i` (`ellM_eq_sum_derVec` sums over `Fin n`). -/
theorem est_gamma_log {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (i : Fin n) (lm : Fin r → ℕ)
    (hlm : ∀ j, lm j ≤ pDj r (dK K) σ j) :
    ‖gam b k L i lm‖ ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ ∧
      ‖gam b k L i lm * Complex.log (φ (α i))‖ ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ := by
  by_cases hik : i = k
  · -- the degenerate index: the row of `derVec` is identically zero
    obtain ⟨hst, hr, hBH, hι, hp0, hp9, hp12, h10⟩ := H
    obtain ⟨hLI, hbspan, hα'ne, hKum, hσpos, hα'hmod, hrow, hkapp⟩ := hBH
    have hd : 0 < (dK K : ℝ) := by
      have : 0 < Module.finrank ℚ K := Module.finrank_pos
      exact_mod_cast this
    have hd1 : 1 ≤ dK K := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.cast_pos.mp hd))
    have hr1 : 1 ≤ r := le_trans (by norm_num) hr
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
    have hgam0 : gam b k L i lm = 0 := by
      rw [gam]
      refine Finset.sum_eq_zero (fun i' _ => ?_)
      rw [hik]
      simp [derVec]
    have hRnn : 0 ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ :=
      mul_nonneg (Real.exp_pos _).le hDnn
    exact ⟨by rw [hgam0, norm_zero]; exact hRnn,
      by rw [hgam0, zero_mul, norm_zero]; exact hRnn⟩
  · constructor
    · have hX1 : ‖(1 : ℂ)‖ ≤ (dK K : ℝ) * BakerWustholz.modifiedHeight φ (α i) := by
        rw [norm_one]
        have hd : 0 < (dK K : ℝ) := by
          have : 0 < Module.finrank ℚ K := Module.finrank_pos
          exact_mod_cast this
        have h := mul_le_mul_of_nonneg_left (modifiedHeight_ge_inv_dK φ (α i)) (le_of_lt hd)
        rwa [mul_one_div, div_self (ne_of_gt hd)] at h
      simpa using bwLocal416_est_gamma_aux_gen H i hik lm hlm (1 : ℂ) hX1
    · exact bwLocal416_est_gamma_aux_gen H i hik lm hlm (Complex.log (φ (α i)))
        (norm_log_le_dK_mul_modifiedHeight φ (α i))

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpn_eigfac -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Analytic input of `est21_dpn_eigfac`: if `‖a·g‖ ≤ e^{h+1}·D` and `D ≥ 0`, then the
normalised power `a^t/t! · g^t` is bounded by `e^{h·t + e·D}`.  Indeed
`‖a^t/t!·g^t‖ = ‖a g‖^t/t! ≤ (e^{h+1}D)^t/t! = e^{h t}·((e D)^t/t!) ≤ e^{h t}·e^{e D}`,
the last step being the exponential series (`Real.pow_div_factorial_le_exp`). -/
private lemma bwLocal417_norm_pow_div_fact_mul_le {h D : ℝ} (hD : 0 ≤ D) {a g : ℂ} {t : ℕ}
    (ha : ‖a * g‖ ≤ Real.exp (h + 1) * D) :
    ‖a ^ t / ((t.factorial : ℂ)) * g ^ t‖ ≤ Real.exp (h * (t : ℝ) + Real.exp 1 * D) := by
  have h1 : ‖a ^ t / ((t.factorial : ℂ)) * g ^ t‖ = ‖a * g‖ ^ t / ((t.factorial : ℝ)) := by
    simp only [norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
    ring
  rw [h1]
  have h2 : ‖a * g‖ ^ t / ((t.factorial : ℝ)) ≤
      (Real.exp (h + 1) * D) ^ t / ((t.factorial : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t.factorial)
    exact pow_le_pow_left₀ (norm_nonneg _) ha t
  have h3 : (Real.exp (h + 1) * D) ^ t = Real.exp (h * (t : ℝ)) * (Real.exp 1 * D) ^ t := by
    have hassoc : (Real.exp h * Real.exp 1) * D = Real.exp h * (Real.exp 1 * D) := by ring
    rw [Real.exp_add, hassoc, mul_pow, ← Real.exp_nat_mul, mul_comm (t : ℝ) h]
  have h5 : Real.exp (h * (t : ℝ)) * (Real.exp 1 * D) ^ t / ((t.factorial : ℝ))
      = Real.exp (h * (t : ℝ)) * ((Real.exp 1 * D) ^ t / ((t.factorial : ℝ))) := by ring
  have h4 : (Real.exp 1 * D) ^ t / ((t.factorial : ℝ)) ≤ Real.exp (Real.exp 1 * D) :=
    Real.pow_div_factorial_le_exp (Real.exp 1 * D) (mul_nonneg (Real.exp_pos 1).le hD) t
  have hB : (Real.exp (h + 1) * D) ^ t / ((t.factorial : ℝ))
      ≤ Real.exp (h * (t : ℝ)) * ((Real.exp 1 * D) ^ t / ((t.factorial : ℝ))) := by
    rw [h3]
    exact h5.le
  have hC : Real.exp (h * (t : ℝ)) * ((Real.exp 1 * D) ^ t / ((t.factorial : ℝ)))
      ≤ Real.exp (h * (t : ℝ) + Real.exp 1 * D) :=
    (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans
      (le_of_eq (Real.exp_add (h * (t : ℝ)) (Real.exp 1 * D)).symm)
  exact (h2.trans hB).trans hC

theorem est21_dpn_eigfac {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (lm : Fin r → ℕ)
    (hlm : ∀ j, lm j ≤ pDj r (dK K) σ j) (t' : Fin n → ℕ) :
    ‖∏ i, ((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))‖
      ≤ Real.exp ((acH K b v : ℝ) * ((∑ i, t' i : ℕ) : ℝ) + (n : ℝ) * Real.exp 1 * acD K σ) := by
  classical
  have hBH : BH φ α b v c r L α' σ := H.hBH
  obtain ⟨hLI, hbspan, hα'ne, hKum, hσpos, hα'hmod, hrow, hkapp⟩ := hBH
  have hst : Standing φ α b k c := H.hst
  obtain ⟨hn2, hαne, hlogind, hgcd, hbk, hmhle, hXbw, hexp1c, hlogc⟩ := hst
  have hr : 2 ≤ r := H.hr
  have hd : 0 < (dK K : ℝ) := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have hd1 : 1 ≤ dK K := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.cast_pos.mp hd))
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hDnn : 0 ≤ acD K σ := by
    show 0 ≤ pD r (dK K) σ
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
  have hbkabs : (1 : ℝ) ≤ |((b k : ℤ) : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hbk)
  have hstep : ∀ i : Fin n,
      ‖((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))‖
      ≤ Real.exp ((acH K b v : ℝ) * (t' i : ℝ) + Real.exp 1 * acD K σ) := by
    intro i
    have hg := (est_gamma_log H i lm hlm).2
    have hAnorm : ‖(((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ))‖
        = (((2 : ℝ) ^ v)⁻¹ * ‖Complex.log (φ (α i))‖) / |((b k : ℤ) : ℝ)| := by
      rw [norm_div, norm_mul, norm_inv, norm_pow, Complex.norm_two, Complex.norm_intCast]
    have hc : ((2 : ℝ) ^ v)⁻¹ / |((b k : ℤ) : ℝ)| ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le zero_lt_one hbkabs)]
      exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hbkabs
    have hlogg : ‖Complex.log (φ (α i))‖ * ‖gam b k L i lm‖
        ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ := by
      calc ‖Complex.log (φ (α i))‖ * ‖gam b k L i lm‖
          = ‖Complex.log (φ (α i)) * (gam b k L i lm)‖ := (norm_mul _ _).symm
        _ = ‖(gam b k L i lm) * Complex.log (φ (α i))‖ := by
              rw [mul_comm (Complex.log (φ (α i)))]
        _ ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ := hg
    have hAG : ‖(((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) * (gam b k L i lm)‖
        ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ := by
      rw [norm_mul, hAnorm]
      calc ((((2 : ℝ) ^ v)⁻¹ * ‖Complex.log (φ (α i))‖) / |((b k : ℤ) : ℝ)|)
            * ‖gam b k L i lm‖
          = (((2 : ℝ) ^ v)⁻¹ / |((b k : ℤ) : ℝ)|)
              * (‖Complex.log (φ (α i))‖ * ‖gam b k L i lm‖) := by ring
        _ ≤ 1 * (‖Complex.log (φ (α i))‖ * ‖gam b k L i lm‖) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖Complex.log (φ (α i))‖ * ‖gam b k L i lm‖ := by rw [one_mul]
        _ ≤ Real.exp ((acH K b v : ℝ) + 1) * acD K σ := hlogg
    exact bwLocal417_norm_pow_div_fact_mul_le hDnn hAG
  have hnorm : ‖∏ i, ((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))‖
      = ∏ i, ‖((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))‖ := by
    simpa using (norm_prod (Finset.univ : Finset (Fin n))
      (fun i => ((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))))
  have hexp : (∑ i : Fin n, ((acH K b v : ℝ) * (t' i : ℝ) + Real.exp 1 * acD K σ))
      = (acH K b v : ℝ) * ((∑ i, t' i : ℕ) : ℝ) + (n : ℝ) * Real.exp 1 * acD K σ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc ‖∏ i, ((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))‖
      = ∏ i, ‖((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
        ((t' i).factorial : ℂ) * (gam b k L i lm) ^ (t' i))‖ := hnorm
    _ ≤ ∏ i, Real.exp ((acH K b v : ℝ) * (t' i : ℝ) + Real.exp 1 * acD K σ) :=
        Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _)
          (fun i _ => hstep i)
    _ = Real.exp (∑ i : Fin n, ((acH K b v : ℝ) * (t' i : ℝ) + Real.exp 1 * acD K σ)) :=
        (Real.exp_sum Finset.univ _).symm
    _ = Real.exp ((acH K b v : ℝ) * ((∑ i, t' i : ℕ) : ℝ) + (n : ℝ) * Real.exp 1 * acD K σ) := by
        rw [hexp]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_dpoly_diff_final -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

namespace Work.BW

open MvPolynomial

/-- BW (1993) p. 49, the normalised `0.255` estimate for the derivative polynomials over BW's `n`
operators `∂*_i = eulerDer (derVec b k L i ·)` — the same statement as
`Submission.Work.BW.est21_dpoly_diff_bound` (already proved) and
`Submission.Work.BW.est21_dpoly_diff_norm`, restated in a module that builds: those modules'
closures contain `Submission.Work.BW.est13`, which does not compile (its `two_pow_le_syl` collides
with `log_ulcm_le`'s public copy of the same name), so the live `est21_l` assembly cannot import
them.  A port can copy `est21_dpoly_diff_bound.lean` verbatim, replacing `import
Submission.Work.BW.est13` (directly or through its helpers `est21_dpb_clean`, `est21_dpb_diff`,
`est21_dpb_arith`, `est21_dpb_pt`, `est21_dpn_term`) by `Submission.Work.BW.est13_clean` (same
statement) and `import Submission.Work.BW.est21_l_vanish_n` by
`Submission.Work.BW.est21_l_vanish_n_red` (same statement, helpers named `fAt_sum_red`,
`fAt_smul_red`), inlining any helper that cannot be imported as such. -/
theorem est21_dpoly_diff_final {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (a : ℕ) (t' : Fin n → ℕ)
    (hord : ((t0 + a + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (z : ℂ) :
    ‖((a.factorial : ℂ))⁻¹ *
        (∏ i, (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
          ((t' i).factorial : ℂ)) *
        (fAt (ellM φ α b k v L)
            (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) z
          - fAt (fun j => lamP φ α v L j)
            (applyDer (fun i j => (derVec b k L i j : ℚ)) a t' (QJ φ b k L ι v σ p J μ t0 t)) z)‖
      ≤ Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
          (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖z‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
            acS K r b v * acD K σ) := by
  classical
  -- ## 0. basic positivity / order facts
  have hd1 : 1 ≤ dK K := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos (R := ℚ) (M := K)
    show 1 ≤ Module.finrank ℚ K
    omega
  have hdR : (0 : ℝ) < (dK K : ℝ) := by
    have : (0:ℕ) < dK K := lt_of_lt_of_le Nat.zero_lt_one hd1
    exact_mod_cast this
  have hr2 : 2 ≤ r := H.hr
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hh19 : 19 ≤ acH K b v := (acH_lower H).1
  have hh1 : 1 ≤ acH K b v := by omega
  have hhR : (0 : ℝ) < (acH K b v : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hh1)
  have h5n : 5 * n ≤ acH K b v := (acH_lower H).2
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hσpos : ∀ j : Fin r, (0:ℝ) < σ j := fun j =>
    lt_of_lt_of_le (one_div_pos.mpr hdR) (hσ j)
  have hDpos : (0:ℝ) < acD K σ := by
    have hprod : (0:ℝ) < ∏ j : Fin r, σ j := Finset.prod_pos (fun j _ => hσpos j)
    have hd1R : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
    have h2rd : (0:ℝ) < Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
      rw [Real.log_pos_iff (by positivity)]
      nlinarith [hrR, hd1R]
    simp only [acD, pD]
    positivity
  have hSpos : (0:ℝ) < acS K r b v := by
    simp only [acS, pS]
    have h : (0:ℕ) < 16 * r * dK K * acH K b v := by
      have h1 : 0 < r := by omega
      have h2 : 0 < dK K := by omega
      have h3 : 0 < acH K b v := by omega
      positivity
    exact_mod_cast h
  have hSne : acS K r b v ≠ 0 := ne_of_gt hSpos
  -- order facts
  have hTst' : Tst ≤ (pT r (dK K) σ : ℝ) := hTst
  have hord' : ((t0 + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) ≤ Tst := by
    have h1 : t0 + ∑ i, t' i + ∑ m, t m ≤ t0 + a + ∑ i, t' i + ∑ m, t m := by omega
    have h2 : ((t0 + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ)
        ≤ ((t0 + a + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have ht0T : (t0 : ℝ) ≤ (pT r (dK K) σ : ℝ) := by
    have h1 : t0 ≤ t0 + ∑ i, t' i + ∑ m, t m := by omega
    have h2 : ((t0 : ℕ) : ℝ) ≤ ((t0 + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have htT : ((∑ m, t m : ℕ) : ℝ) ≤ acT K σ := by
    have h1 : (∑ m, t m) ≤ t0 + ∑ i, t' i + ∑ m, t m := by omega
    have h2 : (((∑ m, t m) : ℕ) : ℝ) ≤ ((t0 + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : Tst ≤ acT K σ := hTst
    linarith
  have hat0T : ((a + t0 : ℕ) : ℝ) ≤ (pT r (dK K) σ : ℝ) := by
    have h1 : a + t0 ≤ t0 + a + ∑ i, t' i + ∑ m, t m := by omega
    have h2 : ((a + t0 : ℕ) : ℝ) ≤ ((t0 + a + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hat0Tn : a + t0 ≤ pT r (dK K) σ := by
    exact_mod_cast hat0T
  -- ## the product-bound exponent
  set BIG : ℝ := (acH K b v : ℝ) * ((∑ i, t' i : ℕ) : ℝ) + (n : ℝ) * Real.exp 1 * acD K σ
      + Real.log 2 * (pT r (dK K) σ : ℝ)
      + (lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
          + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
          + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ))
      + (0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ))) * acD K σ / (dK K : ℝ)
      + (‖z‖ / 2 ^ J) * acD K σ
      + (0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) + 0.002 * ((‖z‖ / 2 ^ J) * acD K σ)
          - 9 * 2 ^ r * acS K r b v * acD K σ) with hBIG
  -- ## the per-summand bound
  have hterm : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
      ‖((a.factorial : ℂ))⁻¹ *
        (∏ i, (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
          ((t' i).factorial : ℂ)) *
        (if estCond J μ lm then
            (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm (acH K b v) : ℂ) ^ t0
              * (∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))
              * (((a.factorial : ℂ)) * (((2 : ℂ) ^ J)⁻¹) ^ a
                  * ((Nat.choose (a + t0) a : ℕ) : ℂ)))
              * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
                  (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
              * estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
              * (Complex.exp (estSig φ α b k v L J z lm) - 1)
          else 0)‖ ≤ Real.exp BIG := by
    intro lm
    by_cases hc : estCond J μ lm
    · rw [if_pos hc]
      have hlm_le : ∀ j, (lm.2.2 j : ℕ) ≤ pDj r (dK K) σ j :=
        fun j => Nat.lt_succ_iff.mp (lm.2.2 j).isLt
      have b1 : ‖∏ i, ((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
            ((t' i).factorial : ℂ)
            * (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))‖
          ≤ Real.exp ((acH K b v : ℝ) * ((∑ i, t' i : ℕ) : ℝ)
              + (n : ℝ) * Real.exp 1 * acD K σ) :=
        est21_dpn_eigfac H (fun j => (lm.2.2 j : ℕ) / 2 ^ J)
          (fun j => le_trans (Nat.div_le_self _ _) (hlm_le j)) t'
      have b2 : ‖(((2 : ℂ) ^ J)⁻¹) ^ a * ((Nat.choose (a + t0) a : ℕ) : ℂ)‖
          ≤ Real.exp (Real.log 2 * (pT r (dK K) σ : ℝ)) := by
        rw [norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
        have hle1 : (((2:ℝ) ^ J)⁻¹) ^ a ≤ 1 := by
          rw [inv_pow]
          apply inv_le_one_of_one_le₀
          exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        have hch : ((Nat.choose (a + t0) a : ℕ) : ℝ) ≤ (2:ℝ) ^ (a + t0) := by
          exact_mod_cast (Nat.choose_le_two_pow (a + t0) a)
        have h2T : (2:ℝ) ^ (a + t0) ≤ (2:ℝ) ^ (pT r (dK K) σ) :=
          pow_le_pow_right₀ (by norm_num) hat0Tn
        calc (((2:ℝ) ^ J)⁻¹) ^ a * ((Nat.choose (a + t0) a : ℕ) : ℝ)
            ≤ 1 * (2:ℝ) ^ (a + t0) :=
              mul_le_mul hle1 hch (Nat.cast_nonneg _) (by norm_num)
          _ = (2:ℝ) ^ (a + t0) := one_mul _
          _ ≤ (2:ℝ) ^ (pT r (dK K) σ) := h2T
          _ = Real.exp (Real.log 2 * (pT r (dK K) σ : ℝ)) := by
              rw [← Real.rpow_natCast (2:ℝ) (pT r (dK K) σ),
                Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      have b3 : ‖φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
            * (ulcm (acH K b v) : ℂ) ^ t0‖
          ≤ Real.exp (lnp φ p + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
              + (pT r (dK K) σ : ℝ) * Real.log 1.7 + (acH K b v : ℝ) * (t0 : ℝ)
              + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) :=
        est21_dpbA_coeff_le H ht0T htT lm
      have b4 : ‖Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
            (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))‖
          ≤ Real.exp ((0.108 * acS K r b v + 0.007 * (‖z‖ / 2 ^ J + (acH K b v : ℝ)))
              * acD K σ / (dK K : ℝ)) :=
        est21_dpbB_aeval_le H J (a + t0) z hat0T lm
      have b5 : ‖estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))‖
          ≤ Real.exp ((‖z‖ / 2 ^ J) * acD K σ) := by
        have h := est14_torusbound H J z lm
        rwa [show ‖z‖ * acD K σ / 2 ^ J = (‖z‖ / 2 ^ J) * acD K σ from by ring] at h
      have b6 : ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖
          ≤ Real.exp (0.001 * (acS K r b v * acD K σ / (dK K : ℝ))
              + 0.002 * ((‖z‖ / 2 ^ J) * acD K σ) - 9 * 2 ^ r * acS K r b v * acD K σ) := by
        have hXDnn : (0:ℝ) ≤ (‖z‖ / 2 ^ J) * acD K σ :=
          mul_nonneg (div_nonneg (norm_nonneg z) (by positivity)) hDpos.le
        have hlog1000 : Real.log 1000
            ≤ 0.001 * (acS K r b v * acD K σ / (dK K : ℝ)) := (est21_dpbD_num_basic H).2
        have hXDle : (‖z‖ / 2 ^ J) * acD K σ
            ≤ Real.exp (0.001 * (acS K r b v * acD K σ / (dK K : ℝ))
                + 0.001 * ((‖z‖ / 2 ^ J) * acD K σ)) :=
          est21_dpbD_log_bound hXDnn hlog1000
        have hsig := est21_dpbD_expSig_le H J z lm
        rw [show ‖z‖ * acD K σ / 2 ^ J = (‖z‖ / 2 ^ J) * acD K σ from by ring] at hsig
        calc ‖Complex.exp (estSig φ α b k v L J z lm) - 1‖
            ≤ ‖lam φ α b‖ * ((‖z‖ / 2 ^ J) * acD K σ)
                * Real.exp (0.001 * ((‖z‖ / 2 ^ J) * acD K σ)) := hsig
          _ ≤ Real.exp (-(9 * 2 ^ r * acS K r b v * acD K σ))
                * Real.exp (0.001 * (acS K r b v * acD K σ / (dK K : ℝ))
                    + 0.001 * ((‖z‖ / 2 ^ J) * acD K σ))
                * Real.exp (0.001 * ((‖z‖ / 2 ^ J) * acD K σ)) :=
              mul_le_mul (mul_le_mul (est21_dpbD_lambda_le H) hXDle hXDnn (Real.exp_pos _).le)
                (le_refl _) (Real.exp_pos _).le (by positivity)
          _ = Real.exp (0.001 * (acS K r b v * acD K σ / (dK K : ℝ))
                + 0.002 * ((‖z‖ / 2 ^ J) * acD K σ) - 9 * 2 ^ r * acS K r b v * acD K σ) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
      have hfac : ((a.factorial : ℂ))⁻¹ *
            (∏ i, (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i)
              / ((t' i).factorial : ℂ)) *
            (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm (acH K b v) : ℂ) ^ t0
              * (∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))
              * (((a.factorial : ℂ)) * (((2 : ℂ) ^ J)⁻¹) ^ a
                  * ((Nat.choose (a + t0) a : ℕ) : ℂ))
              * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
                  (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
              * estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
              * (Complex.exp (estSig φ α b k v L J z lm) - 1))
          = (∏ i, ((((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i)
                / ((t' i).factorial : ℂ)
                * (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i)))
            * ((((2 : ℂ) ^ J)⁻¹) ^ a * ((Nat.choose (a + t0) a : ℕ) : ℂ))
            * (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
                * (ulcm (acH K b v) : ℂ) ^ t0)
            * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
                (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
            * estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
            * (Complex.exp (estSig φ α b k v L J z lm) - 1) := by
        have ha0 : ((a.factorial : ℂ)) ≠ 0 := by
          exact_mod_cast (Nat.factorial_ne_zero a)
        rw [Finset.prod_mul_distrib]
        first
          | (field_simp [ha0]; ring)
          | field_simp [ha0]
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul b1 b2
          (norm_nonneg _) (by positivity)) b3 (norm_nonneg _) (by positivity)) b4
          (norm_nonneg _) (by positivity)) b5 (norm_nonneg _) (by positivity)) b6
          (norm_nonneg _) (by positivity)) (le_of_eq ?_)
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    · rw [if_neg hc, mul_zero, norm_zero]
      exact (Real.exp_pos BIG).le
  -- ## assemble
  rw [est21_dpbE_diff (J := J) (μ := μ) (t0 := t0) (t := t) (a := a) (t' := t') (z := z)]
  rw [Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) ?_
  have hcard : (∑ _lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ), Real.exp BIG)
      = ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ)
        * Real.exp BIG := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        ‖((a.factorial : ℂ))⁻¹ *
        (∏ i, (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (t' i) /
          ((t' i).factorial : ℂ)) *
        (if estCond J μ lm then
            (φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
              * (ulcm (acH K b v) : ℂ) ^ t0
              * (∏ i, (gam b k L i (fun j => (lm.2.2 j : ℕ) / 2 ^ J)) ^ (t' i))
              * (((a.factorial : ℂ)) * (((2 : ℂ) ^ J)⁻¹) ^ a
                  * ((Nat.choose (a + t0) a : ℕ) : ℂ)))
              * Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * z + ((lm.1 : ℕ) : ℂ))
                  (Polynomial.hasseDeriv (a + t0) (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
              * estTorus J (fun j => lamP φ α v L j) z (fun i => (lm.2.2 i : ℕ))
              * (Complex.exp (estSig φ α b k v L J z lm) - 1)
          else 0)‖)
      ≤ ∑ _lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ), Real.exp BIG :=
        Finset.sum_le_sum (fun lm _ => hterm lm)
    _ = ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ)
          * Real.exp BIG := hcard
    _ ≤ Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ)) * Real.exp BIG :=
        mul_le_mul_of_nonneg_right (est21_dpbC_count_le H (t0 := 0) (by rw [Nat.cast_zero]; exact Nat.cast_nonneg _))
          (Real.exp_pos _).le
    _ = Real.exp (0.001 * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) + BIG) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
          (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖z‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
            acS K r b v * acD K σ) := by
        apply Real.exp_le_exp.mpr
        have harith := est21_dpb_arith (K := K) (n := n) (r := r) (b := b) (v := v)
          (σ := σ) hr2 hh19 h5n hσ (X := ‖z‖ / 2 ^ J)
          (div_nonneg (norm_nonneg z) (by positivity))
        have hkeyc : (acH K b v : ℝ) * ((∑ i, t' i : ℕ) : ℝ)
              + (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ) + (acH K b v : ℝ) * (t0 : ℝ)
            ≤ (acH K b v : ℝ) * Tst := by
          rw [← mul_add, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ hhR.le
          have hcast : ((∑ i, t' i : ℕ) : ℝ) + ((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ)
              = ((t0 + ∑ i, t' i + ∑ m, t m : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]
          exact hord'
        have hE' : (0.255 * (1 / (dK K : ℝ))
              + 1.01 * ((‖z‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) * acS K r b v * acD K σ
            = (0.255 / (dK K : ℝ)) * acS K r b v * acD K σ
              + 1.01 * (‖z‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ := by
          field_simp
        rw [hBIG, hE']
        nlinarith [harith, hkeyc]



end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_l_count -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## Term count of the p. 48 expansion

BW §17, closing sentence of p. 49 (the last `0.027` of the `0.282`): a sum with at most
`(m+1)^n` normalized terms (`m ≤ T`, one index `a` and `n` indices `t'_i` with
`a + Σ t'_i = m`), each bounded by `exp (0.255·(1/d)SD + …)`, is bounded by the same
quantity with `0.255` raised to `0.282`; equivalently
`(m+1)^n ≤ exp (0.027·(1/d)·S·D) = exp (0.432·r·h·D)`.

The arithmetic: `log (m+1) ≤ log (T+1) ≤ 2.16 rD`, `n ≤ h/5`, and `0.027·16/5 = 0.0864 = 0.432/5`.
The only analytic input is `log y ≤ 2√y`; the only size input is `D ≥ 268` (from `pD_low`),
which gives `rD ≥ 536 ≥ 100`. -/

/-- `log y ≤ 2√y` (from `Real.log_le_rpow_div` at `ε = 1/2`). -/
private lemma bwLocal419_log_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h := Real.log_le_rpow_div hy (show (0:ℝ) < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have h' : Real.sqrt y / (1/2) = 2 * Real.sqrt y := by ring
  linarith [h, h'.le, h'.ge]

/-- `log (11.75 x + 1) ≤ 2.16 x` for `x ≥ 100`. -/
private lemma bwLocal419_log_1175_le {x : ℝ} (hx : 100 ≤ x) : Real.log (11.75 * x + 1) ≤ 2.16 * x := by
  have hx0 : 0 < x := by linarith
  have h12 : 11.75 * x + 1 ≤ 12 * x := by linarith
  have hpos : (0:ℝ) < 11.75 * x + 1 := by linarith
  have h1 : Real.log (11.75 * x + 1) ≤ Real.log (12 * x) := Real.log_le_log hpos h12
  have h2 : Real.log (12 * x) ≤ 2 * Real.sqrt (12 * x) := bwLocal419_log_le_two_sqrt (by linarith)
  have h3 : Real.sqrt (12 * x) ≤ 1.08 * x := by
    rw [Real.sqrt_le_left (by linarith : (0:ℝ) ≤ 1.08 * x)]
    nlinarith
  linarith

/-- `D ≥ 268` (`≥ 2·4·32³·(4/3)` actually) from `σ_j ≥ 1/d`. -/
private lemma bwLocal419_pD_ge_268 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d:ℝ) ≤ σ j) : (268:ℝ) ≤ pD r d σ := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hlog : (4/3:ℝ) ≤ Real.log (2*r*d) := log_2rd_ge hr hd
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^(2:ℕ) ≤ (r:ℝ)^(2:ℕ) := pow_le_pow_left₀ (by norm_num) hrR 2
    have h2 : (r:ℝ)^(2:ℕ) ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) hr
    calc (4:ℝ) = (2:ℝ)^(2:ℕ) := by norm_num
      _ ≤ (r:ℝ)^(2:ℕ) := h1
      _ ≤ (r:ℝ)^r := h2
  have h32 : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) (by omega : 3 ≤ r + 1)
    norm_num at h
    exact h
  have hD := pD_low hr hd σ hσ
  have hkey : 2 * 4 * 32768 * 1 * (4/3 : ℝ)
      ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2*r*d) := by
    gcongr
  linarith [hD, hkey]

/-- The general arithmetic form of the term count, in the notation `pD`, `pS`, `pT`. -/
private lemma bwLocal419_est21_aux {r d h n : ℕ} {σ : Fin r → ℝ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h)
    (hn : 5 * n ≤ h) (hσ : ∀ j, 1 / (d:ℝ) ≤ σ j) (m : ℕ) (hm : (m:ℝ) ≤ (pT r d σ : ℝ)) :
    ((m + 1 : ℕ) : ℝ) ^ n ≤
      Real.exp (0.027 * (1 / (d : ℝ)) * (pS r d h : ℝ) * pD r d σ) := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hhR : (19:ℝ) ≤ h := by exact_mod_cast hh
  have hnR : (5:ℝ) * n ≤ (h:ℝ) := by exact_mod_cast hn
  have hDpos : (0:ℝ) < pD r d σ := pD_pos hr hd σ hσ
  have hx100 : (100:ℝ) ≤ (r:ℝ) * pD r d σ := by
    have h268 : (268:ℝ) ≤ pD r d σ := bwLocal419_pD_ge_268 hr hd σ hσ
    have h := mul_le_mul hrR h268 (by norm_num : (0:ℝ) ≤ 268) (by linarith : (0:ℝ) ≤ (r:ℝ))
    linarith [h]
  have hTle : (pT r d σ : ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by
    have h0 : (0:ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by nlinarith
    simpa only [pT] using Nat.floor_le h0
  set A : ℝ := ((m + 1 : ℕ) : ℝ) with hAdef
  have hAeq : A = (m:ℝ) + 1 := by rw [hAdef]; push_cast; ring
  have hApos : 0 < A := by rw [hAeq]; positivity
  have hm1 : A ≤ 11.75 * (r:ℝ) * pD r d σ + 1 := by
    rw [hAeq]; linarith
  have hlogb : Real.log A ≤ 2.16 * ((r:ℝ) * pD r d σ) := by
    have h1 : Real.log A ≤ Real.log (11.75 * (r:ℝ) * pD r d σ + 1) :=
      Real.log_le_log hApos hm1
    have h2 := bwLocal419_log_1175_le hx100
    have heq : 11.75 * ((r:ℝ) * pD r d σ) + 1 = 11.75 * (r:ℝ) * pD r d σ + 1 := by ring
    rw [heq] at h2
    linarith
  have hmain : (n:ℝ) * Real.log A ≤ 0.432 * (r:ℝ) * (h:ℝ) * pD r d σ := by
    have hnle : (n:ℝ) ≤ (h:ℝ) / 5 := by linarith
    have hlpos : 0 ≤ Real.log A := Real.log_nonneg (by rw [hAeq]; linarith)
    have h1 : (n:ℝ) * Real.log A ≤ ((h:ℝ)/5) * Real.log A :=
      mul_le_mul_of_nonneg_right hnle hlpos
    have h2 : ((h:ℝ)/5) * Real.log A ≤ ((h:ℝ)/5) * (2.16 * ((r:ℝ) * pD r d σ)) := by
      apply mul_le_mul_of_nonneg_left hlogb
      linarith
    have h3 : ((h:ℝ)/5) * (2.16 * ((r:ℝ) * pD r d σ)) = 0.432 * (r:ℝ) * (h:ℝ) * pD r d σ := by
      ring
    linarith [h1, h2, h3.le]
  calc A ^ n = Real.exp ((n:ℝ) * Real.log A) := by
        rw [Real.exp_nat_mul, Real.exp_log hApos]
    _ ≤ Real.exp (0.432 * (r:ℝ) * (h:ℝ) * pD r d σ) := Real.exp_le_exp.mpr hmain
    _ = Real.exp (0.027 * (1 / (d:ℝ)) * (pS r d h : ℝ) * pD r d σ) := by
        congr 1
        have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
          simp only [pS]; push_cast; ring
        rw [hS]
        field_simp
        ring

/-- The term count of BW's p. 48 expansion (`taylorC_acf_expand`): the number of pairs
`(a, t') : ℕ × (Fin n → ℕ)` with `a + Σᵢ t'_i = m` is at most `(m+1)^n`, and this is at most
`exp (0.027·(1/d)·S·D)` — the `2^T`-type loss of BW p. 49 (`num_17`: `T log 2 ≤ 0.027·SD/d`).
Used in `est21_l` to raise the `0.255` of `est21_dpoly_diff_norm` to the final `0.282`.
Concretely: `m ≤ T`, `5n ≤ h`, `h ≥ 19`, `σ_j ≥ 1/d`, and `log(11.75 rD + 1) ≤ 2.16 rD`. -/
theorem est21_l_count {K : Type*} [Field K] [NumberField K] {r n : ℕ} {b : Fin n → ℤ} {v : ℕ}
    {σ : Fin r → ℝ} (hr : 2 ≤ r) (hh : 19 ≤ acH K b v) (hn : 5 * n ≤ acH K b v)
    (hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j) (m : ℕ) (hm : m ≤ acT K σ) :
    ((m + 1 : ℕ) : ℝ) ^ n ≤
      Real.exp (0.027 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ) := by
  have hd : 1 ≤ dK K := Module.finrank_pos (R := ℚ) (M := K)
  exact bwLocal419_est21_aux (d := dK K) (h := acH K b v) hr hd hh hn hσ m hm

end Work.BW

end

/- SOURCE: Submission.Work.BW.est21_l -/
section


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Work.BW

/-- BW (1993) §17, p. 47–50: the desired estimate for `f_m(l)`, the l-side input to (21).
Setting: `Q^{(J)}` is the level-`J` descended auxiliary polynomial (`QJ`); `acf` is its evaluation
along `Y₀ = z, Y_j = e^{z M_j}` with `M = ellM`, and `acg` along `Y_j = α'_j^z` (`lamP`).
Hypothesis: `g(l;t') = 0` for ALL twists `t'` with `t'_0 + … + t'_{r-1} ≤ T' + T''`.
Conclusion: `log‖taylorC (acf t) m l‖ ≤ ln(p) + h·T* + 0.282·(1/d)SD + 1.01·2^{-J}‖l‖D − 9·2^r SD`.
Route (BW §16–17, p. 46–50; every ingredient is already in the workspace). Write `V_λ P := fAt λ P l`
and let `D = ∂₀ + Σ_j ℓ_j Y_j∂_j` (`ℓ = ellM`) be the chain-rule operator of `iteratedDeriv_fAt`, so
`f^{(m)}(l) = V_ellM (D^[m] QJ(t0,t))`.  (1) `ellM_eq_sum_derVec` + `derVec_mem_span_iota`: the
`z`-derivative direction `M = ellM` is a ℂ-combination of `∂₀` and the `r−1` chosen `∂*`-directions
`E_m = eulerDer (derVec b k L (ι m) ·)`, hence `D^[m]` expands into `∂₀^a ∏E_m^{t'_m}` with
`a + Σt' = m`; by `applyDer_Qdesc_span` each such derivative of `Qdesc … J μ t0 t` is a combination
of the twists `QJ(t0+a, t')` with `Σt' ≤ Σt + Σt''`, whose orders are `≤ T' + T''`, so by `hvan` all
of them vanish at the `lamP`-point `l`.  Hence `f^{(m)}(l) = (V_ellM − V_lamP)(D^[m] QJ(t0,t))` (no
coefficient bound is needed for this step).  (2) The two evaluations of the SAME polynomial at the
`M`-point and at the `α'`-point differ by the factor `e^{δ} − 1`, `δ(z;λ) = z·(Σ_jλ_j)(M_j − lamP_j)`;
this is the `f − g` comparison of `est14` (`log‖acf − acg‖ ≤ ln p + hT* + (0.205/d + 1.01·2^{-J}‖z‖/S − 9·2^r)SD`),
which is linear in the polynomial, so it applies to `D^[m]QJ` and to its twist-expansion terms as
well; the `−9·2^r SD` comes from the standing smallness (10), `log‖1 − e^{δ}‖ ≤ 0.001((1/d)SD + ‖z‖D) − 9·2^r SD`.
(3) Bookkeeping: the `Σ_λ` of the difference (at most `2^T` terms; `num_17`: `T log 2 ≤ 0.027·SD/d`)
raises `0.205` to `0.226`; the `Σ_{a}∏E^{t'}`-expansion (at most `2^m`, `m ≤ T`, again `num_17`)
raises it to `0.255`; the `Σ_λ` of the derivative polynomial gives the final `0.282`.  Numeric inputs:
`num_17`, `num_kum` (`log 2 ≤ 0.001 SD`), `num_T` (`dhT ≤ 0.735 SD`), `acH_lower`, `sigma_ge`,
`num_D_lower`, `num_13`.  Proved helpers: `norm_Delta_le`, `norm_Theta_le`,
`norm_Delta_pow_le_sphere`, `est_Pi`, `est_Theta_yu`, `ulcm_le_three_pow`.  Auxiliary sizes:
`‖γ_m(λ)‖ ≤ e^{h+1}D`, and `‖l‖·Σ_jλ_j|M_j| ≤ 2^{-J}‖l‖D` (from `hmod(α'_j,lamP_j) ≤ σ_j` and
`Σ_jλ_jD_j ≤ D`).  Sanity: `m = 0` — `hvan` gives `g(l;t) = 0`, so `f(l) = (f−g)(l)` and `est14` at
`z = l` gives the claim with `0.205 ≤ 0.282`.  This is exactly BW's p. 49 estimate for `f^{(t)}(l)`,
which p. 50 combines with (15) to give (21); the final assembly is done in `Submission/Work/BW/est21`. -/
theorem est21_l {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (Tp Tpp : ℝ) (hTp : 0 ≤ Tp) (hsum : Tp + Tpp ≤ Tst)
    (l : ℂ)
    (hvan : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ), ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ Tp + Tpp →
      acg φ α b k L ι v σ p J μ t0' t' l = 0)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tpp) (m : ℕ)
    (hm : (m : ℝ) ≤ Tp) :
    ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖ ≤
      Real.exp (lnp φ p + (acH K b v : ℝ) * Tst + 0.282 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
        1.01 * (‖l‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ) := by
  classical
  -- BW's p. 48 expansion of `f_m` over the pairs `(a, t')` with `a + Σt' = m`
  set S : Finset (Fin (m + 1) × (Fin n → Fin (m + 1))) :=
    Finset.univ.filter (fun at' => (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) = m) with hS
  set coeff : Fin (m + 1) × (Fin n → Fin (m + 1)) → ℂ := fun at' =>
    (((at'.1 : ℕ).factorial : ℂ))⁻¹ *
      ∏ i, (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (at'.2 i : ℕ) /
        (((at'.2 i : ℕ).factorial : ℂ)) with hcoeff
  set PP : Fin (m + 1) × (Fin n → Fin (m + 1)) → MvPolynomial (Fin (r + 1)) ℂ := fun at' =>
    applyDer (fun i j => (derVec b k L i j : ℚ)) (at'.1 : ℕ) (fun i => (at'.2 i : ℕ))
      (QJ φ b k L ι v σ p J μ t0 t) with hPP
  have hmem : ∀ at' ∈ S, (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) = m := by
    intro at' hat'
    simpa only [hS, Finset.mem_filter, Finset.mem_univ, true_and] using hat'
  have hd1 : 1 ≤ dK K := by
    have h := Module.finrank_pos (R := ℚ) (M := K)
    show 1 ≤ Module.finrank ℚ K
    omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) H.hr)
  have hdpos : (0 : ℝ) < (dK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hd1)
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  have hhpos : (0 : ℝ) < (acH K b v : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 19) h19)
  have hSpos : (0 : ℝ) < acS K r b v := by
    have h2 : (0 : ℝ) < (r : ℝ) := hrpos
    have h3 : (0 : ℝ) < (dK K : ℝ) := hdpos
    have h4 : (0 : ℝ) < (acH K b v : ℝ) := hhpos
    simp only [acS, pS]
    push_cast
    positivity
  have hSne : acS K r b v ≠ 0 := ne_of_gt hSpos
  have h0Tpp : 0 ≤ Tpp := by
    have h2 : (0 : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by positivity
    linarith [ht]
  have hmT : (m : ℝ) ≤ acT K σ :=
    le_trans hm (le_trans (le_add_of_nonneg_right h0Tpp) (le_trans hsum hTst))
  have hzero : ∀ at' ∈ S, fAt (fun j => lamP φ α v L j) (PP at') l = 0 := by
    intro at' hat'
    have h1 := hmem at' hat'
    have hord : ((t0 + (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) + ∑ m, t m : ℕ) : ℝ) ≤ Tp + Tpp := by
      have h2n : (t0 + (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) + ∑ m, t m : ℕ)
          = (t0 + ∑ m, t m) + m := by omega
      have h2 : ((t0 + (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) + ∑ m, t m : ℕ) : ℝ)
          = ((t0 + ∑ m, t m : ℕ) : ℝ) + (m : ℝ) := by
        rw [h2n]
        push_cast
        ring
      rw [h2]
      linarith [ht, hm]
    simpa only [hPP] using
      est21_l_vanish_n_red H J μ Tp Tpp l hvan t0 t (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) hord
  have hstep : taylorC (acf φ α b k L ι v σ p J μ t0 t) m l
      = ∑ at' ∈ S, coeff at' * (fAt (ellM φ α b k v L) (PP at') l
          - fAt (fun j => lamP φ α v L j) (PP at') l) := by
    rw [taylorC_acf_expand_clean H J μ t0 t m l, ← hS]
    refine Finset.sum_congr rfl fun at' hat' => ?_
    simp only [hcoeff, hPP]
    rw [show fAt (fun j => lamP φ α v L j)
        (applyDer (fun i j => (derVec b k L i j : ℚ)) (at'.1 : ℕ) (fun i => (at'.2 i : ℕ))
          (QJ φ b k L ι v σ p J μ t0 t)) l = 0 from hzero at' hat']
    ring
  have hterm : ∀ at' ∈ S,
      ‖coeff at' * (fAt (ellM φ α b k v L) (PP at') l
          - fAt (fun j => lamP φ α v L j) (PP at') l)‖
        ≤ Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
            (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
              acS K r b v * acD K σ) := by
    intro at' hat'
    have h1 := hmem at' hat'
    have hord : ((t0 + (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) + ∑ m, t m : ℕ) : ℝ) ≤ Tst := by
      have h2n : (t0 + (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) + ∑ m, t m : ℕ)
          = (t0 + ∑ m, t m) + m := by omega
      have h2 : ((t0 + (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) + ∑ m, t m : ℕ) : ℝ)
          = ((t0 + ∑ m, t m : ℕ) : ℝ) + (m : ℝ) := by
        rw [h2n]
        push_cast
        ring
      rw [h2]
      linarith [ht, hm, hsum]
    simpa only [hcoeff, hPP] using
      est21_dpoly_diff_final H J hJ μ Tst hTst t0 t (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) hord l
  have hcard : (S.card : ℝ) ≤ (((m + 1) ^ n : ℕ) : ℝ) := by
    have hinj : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → x = y := by
      intro x hx y hy hxy
      have hx1 := hmem x hx
      have hy1 := hmem y hy
      have h1 : (x.1 : ℕ) = (y.1 : ℕ) := by
        have hsum : ∑ i, (x.2 i : ℕ) = ∑ i, (y.2 i : ℕ) := by rw [hxy]
        omega
      exact Prod.ext (Fin.ext h1) hxy
    have hcard' : S.card ≤ (Finset.univ : Finset (Fin n → Fin (m + 1))).card :=
      calc S.card = (S.image (fun x => x.2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin n → Fin (m + 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
    have hc : (((Finset.univ : Finset (Fin n → Fin (m + 1))).card : ℕ) : ℝ)
        = (((m + 1) ^ n : ℕ) : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fun]
      simp
    rw [← hc]
    exact_mod_cast hcard'
  have hcount : ((((m + 1) ^ n : ℕ)) : ℝ)
      ≤ Real.exp (0.027 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ) := by
    have h := est21_l_count H.hr h19 (acH_lower H).2 (fun j => sigma_ge H j) m hmT
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h
  have hexpeq : lnp φ p + (acH K b v : ℝ) * Tst +
        (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
          acS K r b v * acD K σ + 0.027 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ
      = lnp φ p + (acH K b v : ℝ) * Tst +
          0.282 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
        1.01 * (‖l‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ := by
    field_simp
    ring
  calc ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
      = ‖∑ at' ∈ S, coeff at' * (fAt (ellM φ α b k v L) (PP at') l
          - fAt (fun j => lamP φ α v L j) (PP at') l)‖ := by rw [hstep]
    _ ≤ ∑ at' ∈ S, ‖coeff at' * (fAt (ellM φ α b k v L) (PP at') l
          - fAt (fun j => lamP φ α v L j) (PP at') l)‖ := norm_sum_le _ _
    _ ≤ ∑ _at' ∈ S, Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
            (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
              acS K r b v * acD K σ) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
            (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
              acS K r b v * acD K σ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((((m + 1) ^ n : ℕ)) : ℝ) * Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
            (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
              acS K r b v * acD K σ) := by
          exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ ≤ Real.exp (0.027 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ) *
          Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
            (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
              acS K r b v * acD K σ) := by
          exact mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ = Real.exp (0.027 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
          (lnp φ p + (acH K b v : ℝ) * Tst +
            (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
              acS K r b v * acD K σ)) :=
          (Real.exp_add (0.027 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ)
            (lnp φ p + (acH K b v : ℝ) * Tst +
              (0.255 * (1 / (dK K : ℝ)) + 1.01 * ((‖l‖ / 2 ^ J) / acS K r b v) - 9 * 2 ^ r) *
                acS K r b v * acD K σ)).symm
    _ = Real.exp (lnp φ p + (acH K b v : ℝ) * Tst +
          0.282 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
        1.01 * (‖l‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ) := by
          congr 1
          rw [add_comm]
          exact hexpeq

end Work.BW

end

/- SOURCE: Submission.Work.BW.kummer_setup -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Definitions and elementary lemmas for the Kummer crux (`Work.BW.kummer_crux`).

We fix a field `K`, a ring hom `φ : K →+* ℂ`, elements `η : Fin r → K` and chosen square roots
`ρ : Fin r → ℂ` with `ρ i ^ 2 = φ (η i)`. Write `B_ε = ∏ i, ρ i ^ (ε i : ℕ)` for
`ε : Fin r → Fin 2`, and `T d = ∑ ε, φ (d ε) * B_ε` for a coefficient function `d`.

The main algebraic content is `Bfun_mul`: `B_ε * B_δ = φ (∏ i, η i ^ (ε i * δ i)) * B_{ε+δ}`,
which exhibits `T` as a ring homomorphism onto a `ℤ/2`-graded algebra: `cMul` is the induced
product on coefficient functions, and functions supported on `{ε | ε i = v}` multiply into
functions supported on `{γ | γ i = w + w'}`. -/

namespace Work.BW

open Finset

/-- `B_ε = ∏ i, ρ i ^ (ε i : ℕ)`. -/
noncomputable def Bfun {r : ℕ} (ρ : Fin r → ℂ) (ε : Fin r → Fin 2) : ℂ :=
  ∏ i, ρ i ^ (ε i : ℕ)

/-- `T d = ∑ ε, φ (d ε) * B_ε`. -/
noncomputable def Tfun {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (d : (Fin r → Fin 2) → K) : ℂ :=
  ∑ ε, φ (d ε) * Bfun ρ ε

/-- Coefficient-level product on the `2^r`-dimensional space: the coefficients of the product
`T d * T d'` are `(cMul η d d') γ = ∑_{ε+δ=γ} (∏ i, η i ^ (ε i * δ i)) d ε d' δ`. -/
noncomputable def cMul {K : Type*} [Field K] {r : ℕ} (η : Fin r → K)
    (d d' : (Fin r → Fin 2) → K) : (Fin r → Fin 2) → K :=
  fun γ => ∑ p ∈ ((Finset.univ : Finset ((Fin r → Fin 2) × (Fin r → Fin 2))).filter
      (fun p => p.1 + p.2 = γ)), (∏ i, η i ^ ((p.1 i : ℕ) * (p.2 i : ℕ))) * d p.1 * d' p.2

/-- `d` is supported on the "hyperplane" `{ε | ε i = v}`, i.e. it vanishes off it. -/
def Supp {K : Type*} [Field K] {r : ℕ} (i : Fin r) (v : Fin 2)
    (d : (Fin r → Fin 2) → K) : Prop :=
  ∀ ε, ε i ≠ v → d ε = 0

/-! ### Elementary `Fin 2` facts -/

theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

theorem fin2_ne_one (a : Fin 2) (h : a ≠ 1) : a = 0 := by
  rcases fin2_eq_zero_or_one a with h0 | h1
  · exact h0
  · exact absurd h1 h

theorem fin2_ne_zero (a : Fin 2) (h : a ≠ 0) : a = 1 := by
  rcases fin2_eq_zero_or_one a with h0 | h1
  · exact absurd h0 h
  · exact h1

theorem fin2_zero_add_zero : (0 : Fin 2) + 0 = 0 := by decide
theorem fin2_one_add_one : (1 : Fin 2) + 1 = 0 := by decide
theorem fin2_zero_add_one : (0 : Fin 2) + 1 = 1 := by decide

/-- `(x ^ n) ^ 2 = (x ^ 2) ^ n`. -/
theorem pow_swap_two (x : ℂ) (n : ℕ) : (x ^ n) ^ 2 = (x ^ 2) ^ n := by
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul]

/-! ### The product formula and linearity of `T` -/

theorem Bfun_mul {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K)
    (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i)) (ε δ : Fin r → Fin 2) :
    Bfun ρ ε * Bfun ρ δ
      = φ (∏ i, η i ^ ((ε i : ℕ) * (δ i : ℕ))) * Bfun ρ (ε + δ) := by
  unfold Bfun
  rw [← Finset.prod_mul_distrib]
  have key : ∀ i : Fin r, ρ i ^ (ε i : ℕ) * ρ i ^ (δ i : ℕ)
      = (φ (η i)) ^ ((ε i : ℕ) * (δ i : ℕ)) * ρ i ^ (((ε + δ) i : Fin 2) : ℕ) := by
    intro i
    rw [← pow_add]
    rw [← hρ i]
    have hkey : ∀ (a b : Fin 2), ρ i ^ ((a : ℕ) + (b : ℕ))
        = (ρ i ^ 2) ^ ((a : ℕ) * (b : ℕ)) * ρ i ^ (((a + b : Fin 2) : ℕ)) := by
      intro a b; fin_cases a <;> fin_cases b <;> simp
    rw [hkey (ε i) (δ i)]
    simp only [Pi.add_apply]
  rw [Finset.prod_congr rfl (fun i _ => key i)]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [← map_pow]
  rw [← map_prod]

theorem Tfun_add {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (d d' : (Fin r → Fin 2) → K) :
    Tfun φ ρ (d + d') = Tfun φ ρ d + Tfun φ ρ d' := by
  unfold Tfun Bfun
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Pi.add_apply, map_add]
  ring

theorem Tfun_smul {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (c : K) (d : (Fin r → Fin 2) → K) :
    Tfun φ ρ (c • d) = φ c * Tfun φ ρ d := by
  unfold Tfun Bfun
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem Tfun_zero {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ) :
    Tfun φ ρ (0 : (Fin r → Fin 2) → K) = 0 := by
  unfold Tfun Bfun
  simp

theorem Tfun_neg {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (d : (Fin r → Fin 2) → K) : Tfun φ ρ (-d) = -Tfun φ ρ d := by
  have h : (-d : (Fin r → Fin 2) → K) = (-1 : K) • d := by
    funext ε; simp [Pi.smul_apply, Pi.neg_apply]
  rw [h, Tfun_smul]
  simp

theorem Tfun_sub {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (d d' : (Fin r → Fin 2) → K) :
    Tfun φ ρ (d - d') = Tfun φ ρ d - Tfun φ ρ d' := by
  rw [sub_eq_add_neg, Tfun_add, Tfun_neg, sub_eq_add_neg]

theorem Tfun_cMul {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K)
    (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i)) (d d' : (Fin r → Fin 2) → K) :
    Tfun φ ρ d * Tfun φ ρ d' = Tfun φ ρ (cMul η d d') := by
  have stepL : Tfun φ ρ d * Tfun φ ρ d'
      = ∑ p : (Fin r → Fin 2) × (Fin r → Fin 2),
          φ ((∏ i, η i ^ ((p.1 i : ℕ) * (p.2 i : ℕ))) * d p.1 * d' p.2) *
            Bfun ρ (p.1 + p.2) := by
    unfold Tfun
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    calc (φ (d ε) * Bfun ρ ε) * (φ (d' δ) * Bfun ρ δ)
        = φ (d ε) * φ (d' δ) * (Bfun ρ ε * Bfun ρ δ) := by ring
      _ = φ (d ε) * φ (d' δ) * (φ (∏ i, η i ^ ((ε i : ℕ) * (δ i : ℕ))) * Bfun ρ (ε + δ)) := by
            rw [Bfun_mul φ η ρ hρ ε δ]
      _ = φ ((∏ i, η i ^ ((ε i : ℕ) * (δ i : ℕ))) * d ε * d' δ) * Bfun ρ (ε + δ) := by
            rw [map_mul, map_mul]; ring
  rw [stepL]
  unfold Tfun
  have hunfold : ∀ γ, cMul η d d' γ
      = ∑ p ∈ ((Finset.univ : Finset ((Fin r → Fin 2) × (Fin r → Fin 2))).filter
          (fun p => p.1 + p.2 = γ)),
          (∏ i, η i ^ ((p.1 i : ℕ) * (p.2 i : ℕ))) * d p.1 * d' p.2 := fun γ => rfl
  simp only [hunfold, map_sum]
  trans ∑ γ, ∑ p ∈ ((Finset.univ : Finset ((Fin r → Fin 2) × (Fin r → Fin 2))).filter
      (fun p => p.1 + p.2 = γ)),
        φ ((∏ i, η i ^ ((p.1 i : ℕ) * (p.2 i : ℕ))) * d p.1 * d' p.2) * Bfun ρ (p.1 + p.2)
  · rw [Finset.sum_fiberwise]
  · apply Finset.sum_congr rfl
    intro γ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]

/-! ### Support of `cMul`, and closure of `Supp` -/

theorem cMul_supp {K : Type*} [Field K] {r : ℕ} (η : Fin r → K) (i : Fin r)
    (d d' : (Fin r → Fin 2) → K) (vd vd' : Fin 2)
    (hd : Supp i vd d) (hd' : Supp i vd' d') :
    Supp i (vd + vd') (cMul η d d') := by
  intro γ hγ
  unfold cMul
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = γ := (Finset.mem_filter.mp hp).2
  by_cases h1 : d p.1 = 0
  · rw [h1]; ring
  · have h1i : p.1 i = vd := by
      by_contra hc; exact h1 (hd p.1 hc)
    by_cases h2 : d' p.2 = 0
    · rw [h2]; ring
    · exfalso
      have h2i : p.2 i = vd' := by
        by_contra hc; exact h2 (hd' p.2 hc)
      apply hγ
      rw [← hp', Pi.add_apply, h1i, h2i]

theorem Supp.sub {K : Type*} [Field K] {r : ℕ} (i : Fin r) (v : Fin 2)
    {a b : (Fin r → Fin 2) → K} (ha : Supp i v a) (hb : Supp i v b) :
    Supp i v (a - b) := by
  intro ε hε
  rw [Pi.sub_apply, ha ε hε, hb ε hε, sub_zero]

theorem Supp.smul {K : Type*} [Field K] {r : ℕ} (i : Fin r) (v : Fin 2) (c : K)
    {a : (Fin r → Fin 2) → K} (ha : Supp i v a) : Supp i v (c • a) := by
  intro ε hε
  rw [Pi.smul_apply, ha ε hε, smul_zero]

/-- Functions supported on two distinct hyperplanes `{ε | ε i = v}` are zero. -/
theorem Supp_disjoint {K : Type*} [Field K] {r : ℕ} (i : Fin r) {v v' : Fin 2} (hvv : v ≠ v')
    {w : (Fin r → Fin 2) → K} (h0 : Supp i v w) (h1 : Supp i v' w) : w = 0 := by
  funext ε
  by_cases h : ε i = v
  · exact h1 ε (by rw [h]; exact hvv)
  · exact h0 ε h

/-! ### Evaluating `T` on a function supported at a single point -/

theorem Tfun_eq_single {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (d : (Fin r → Fin 2) → K) (γ : Fin r → Fin 2) (hd : ∀ ε, ε ≠ γ → d ε = 0) :
    Tfun φ ρ d = φ (d γ) * Bfun ρ γ := by
  unfold Tfun Bfun
  have : (∑ ε, φ (d ε) * ∏ i, ρ i ^ (ε i : ℕ))
      = ∑ ε ∈ Finset.univ,
          (if ε = γ then φ (d γ) * ∏ i, ρ i ^ (γ i : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro ε _
    by_cases h : ε = γ
    · subst h; simp
    · simp [h, hd ε h]
  rw [this, Finset.sum_ite_eq']
  simp

/-- `T` of the "single coordinate" function `δ ↦ if δ = 0 then a0 else 0` is `φ a0`. -/
theorem Tfun_single {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ) (a0 : K) :
    Tfun φ ρ (fun ε : Fin r → Fin 2 => if ε = 0 then a0 else 0) = φ a0 := by
  have h0 : Bfun ρ (0 : Fin r → Fin 2) = 1 := by
    unfold Bfun; simp
  rw [Tfun_eq_single φ ρ _ (0 : Fin r → Fin 2)
      (by intro ε hε; simp [hε]), h0, mul_one]
  simp

/-- Squaring a product of square roots: `B_γ ^ 2 = φ (∏ i, η i ^ (γ i : ℕ))`. -/
theorem Bfun_sq {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K)
    (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i)) (γ : Fin r → Fin 2) :
    Bfun ρ γ ^ 2 = φ (∏ i, η i ^ (γ i : ℕ)) := by
  unfold Bfun
  rw [← Finset.prod_pow]
  have key : ∀ i : Fin r, (ρ i ^ (γ i : ℕ)) ^ 2 = φ (η i) ^ (γ i : ℕ) := by
    intro i
    rw [pow_swap_two, hρ i]
  rw [Finset.prod_congr rfl (fun i _ => key i)]
  simp_rw [← map_pow]
  rw [← map_prod]

end Work.BW

end

/- SOURCE: Submission.Work.BW.kummer_crux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Crux for the multi-quadratic Kummer independence lemma (`Work.BW.kummer_indep`).

The argument is the sign / `ℤ/2`-grading argument: writing `T d = ∑ ε, φ (d ε) * B_ε` with
`B_ε = ∏ i, ρ i ^ (ε i:ℕ)`, the products satisfy `B_ε * B_δ = φ (∏ i, η i ^ (ε i * δ i)) * B_{ε+δ}`
(`Bfun_mul`), so `T` is a ring homomorphism.  Splitting the coefficients according to the value of
a fixed coordinate `ε i` exhibits `x = T c = U + V` with `U` supported on `ε i = 0` and `V`
supported on `ε i = 1`; from `x ^ 2 = φ a₀ ∈ K` one deduces `U * V = 0`, whence `U - V = ± x`
and the coordinate `i` is constant on the support of `c`.  Doing this for every `i` shows the
support of `c` is a single point `γ`, and then `a₀ * ∏ i, η i ^ (γ i)` is a square. -/

namespace Work.BW

open Finset

private theorem bwLocal422_sign_factor {U V : ℂ} (hUV : U * V = 0) :
    ((U - V) - (U + V)) * ((U - V) + (U + V)) = 0 := by
  have h : (U - V) ^ 2 = (U + V) ^ 2 := by
    have h1 : (U - V) ^ 2 - (U + V) ^ 2 = -4 * (U * V) := by ring
    rw [← sub_eq_zero, h1, hUV]; ring
  calc ((U - V) - (U + V)) * ((U - V) + (U + V))
      = (U - V) ^ 2 - (U + V) ^ 2 := by ring
    _ = 0 := by rw [h]; ring

private theorem bwLocal422_sub_sign_eq_zero {U V : ℂ} (h : (U - V) - (U + V) = 0) : V = 0 := by
  have h1 : (U - V) - (U + V) = -2 * V := by ring
  rw [h1] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem bwLocal422_add_sign_eq_zero {U V : ℂ} (h : (U - V) + (U + V) = 0) : U = 0 := by
  have h1 : (U - V) + (U + V) = 2 * U := by ring
  rw [h1] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem bwLocal422_two_UV_eq {U V a0 : ℂ} (hx : (U + V) ^ 2 = a0) :
    (a0 - U * U) - V * V = 2 * (U * V) := by
  rw [← hx]; ring

/-- Crux for multi-quadratic Kummer independence (see `Work.BW.kummer_indep`). If
`x = ∑_ε φ(c_ε) ∏_i ρ_i^{ε_i}` (a `φ(K)`-linear combination of the `2^r` products of the chosen
square roots `ρ_i² = φ(η_i)`) satisfies `x ^ 2 = φ a₀`, and the `2^r` products are linearly
independent over `φ(K)` (hypothesis `hind`), then `a₀` times some product `∏_i η_i^{γ_i}` is a
square in `K`.

Route (sign/`ℤ/2`-grading, no automorphisms needed). Let `S := span_K{∏_i ρ_i^{ε_i}}`; one has
`B_ε * B_δ = φ(∏_i η_i^{ε_i·δ_i}) * B_{ε+δ}` where `+` is pointwise in `Fin 2 = ℤ/2`, so `S` is a
subalgebra. For fixed `i`, let `W₀`/`W₁` be the spans of `{B_ε : ε_i = 0}` / `{B_ε : ε_i = 1}`; then
`W₀·W₀ ⊆ W₀`, `W₁·W₁ ⊆ W₀`, `W₀·W₁ ⊆ W₁`, and `W₀ ⊓ W₁ = ⊥` (the latter by `hind`). Split
`x = U + V` with `U = ∑_{ε_i=0} φ(c_ε)B_ε ∈ W₀`, `V = ∑_{ε_i=1} φ(c_ε)B_ε ∈ W₁`. As `x² = φ a₀ ∈ K`
and `U², V² ∈ W₀`, `2UV = x² - U² - V² ∈ W₀` while `UV ∈ W₁`, so `UV = 0` and `y := U - V` has
`y² = U² - 2UV + V² = x²`, whence `y = ±x`. `y = x` forces `V = 0`, `y = -x` forces `U = 0`; by
`hind` this kills all `c_ε` with `ε_i` of one parity, so every coordinate `ε_i` is constant on the
support of `c`, i.e. the support is a single `γ`. Then `x = φ(c_γ)B_γ` and
`φ a₀ = x² = φ(c_γ² ∏_i η_i^{γ_i})`, giving `u = c_γ · ∏_i η_i^{γ_i}`. The case `x = 0` gives
`a₀ = 0`, `u = 0`. -/
theorem kummer_crux {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K) (ρ : Fin r → ℂ)
    (hρ : ∀ i, ρ i ^ 2 = φ (η i))
    (hind : ∀ (b : (Fin r → Fin 2) → K),
      (∑ ε, φ (b ε) * ∏ i, ρ i ^ (ε i : ℕ)) = 0 → b = 0)
    (c : (Fin r → Fin 2) → K) (a0 : K)
    (hx : (∑ ε, φ (c ε) * ∏ i, ρ i ^ (ε i : ℕ)) ^ 2 = φ a0) :
    ∃ (γ : Fin r → Fin 2) (u : K), a0 * (∏ i, η i ^ (γ i : ℕ)) = u ^ 2 := by
  classical
  have hxT : Tfun φ ρ c ^ 2 = φ a0 := by simpa [Tfun, Bfun] using hx
  have hind' : ∀ b : (Fin r → Fin 2) → K, Tfun φ ρ b = 0 → b = 0 :=
    fun b hb => hind b (by simpa [Tfun, Bfun] using hb)
  -- Step 1: for each coordinate `i`, the value `ε i` is constant on the support of `c`.
  have hcoord : ∀ i : Fin r, (∀ ε, ε i = 1 → c ε = 0) ∨ (∀ ε, ε i = 0 → c ε = 0) := by
    intro i
    set c0 : (Fin r → Fin 2) → K := fun ε => if ε i = 0 then c ε else 0 with hc0def
    set c1 : (Fin r → Fin 2) → K := fun ε => if ε i = 1 then c ε else 0 with hc1def
    have hc0 : Supp i 0 c0 := by
      intro ε hε; simp [hc0def, hε]
    have hc1 : Supp i 1 c1 := by
      intro ε hε; simp [hc1def, hε]
    have hc01 : c0 + c1 = c := by
      funext ε
      rcases fin2_eq_zero_or_one (ε i) with h | h <;> simp [hc0def, hc1def, h]
    have hxUV : Tfun φ ρ c = Tfun φ ρ c0 + Tfun φ ρ c1 := by
      rw [← hc01, Tfun_add]
    have hU : Tfun φ ρ (cMul η c0 c0) = Tfun φ ρ c0 * Tfun φ ρ c0 :=
      (Tfun_cMul φ η ρ hρ c0 c0).symm
    have hV : Tfun φ ρ (cMul η c1 c1) = Tfun φ ρ c1 * Tfun φ ρ c1 :=
      (Tfun_cMul φ η ρ hρ c1 c1).symm
    have hUV' : Tfun φ ρ (cMul η c0 c1) = Tfun φ ρ c0 * Tfun φ ρ c1 :=
      (Tfun_cMul φ η ρ hρ c0 c1).symm
    have hp00 : Supp i 0 (cMul η c0 c0) := by
      simpa [fin2_zero_add_zero] using cMul_supp η i c0 c0 0 0 hc0 hc0
    have hp11 : Supp i 0 (cMul η c1 c1) := by
      simpa [fin2_one_add_one] using cMul_supp η i c1 c1 1 1 hc1 hc1
    have hp01 : Supp i 1 (cMul η c0 c1) := by
      simpa [fin2_zero_add_one] using cMul_supp η i c0 c1 0 1 hc0 hc1
    set δ0 : (Fin r → Fin 2) → K := fun ε => if ε = 0 then a0 else 0 with hδdef
    have hδ0 : Supp i 0 δ0 := by
      intro ε hε
      have hne : ε ≠ (0 : Fin r → Fin 2) := fun h => hε (by rw [h]; rfl)
      simp [hδdef, hne]
    have hTδ : Tfun φ ρ δ0 = φ a0 := by rw [hδdef]; exact Tfun_single φ ρ a0
    set P : (Fin r → Fin 2) → K := δ0 - cMul η c0 c0 - cMul η c1 c1 with hPdef
    set Q : (Fin r → Fin 2) → K := (2 : K) • cMul η c0 c1 with hQdef
    have hP0 : Supp i 0 P := by
      rw [hPdef]
      exact Supp.sub i 0 (Supp.sub i 0 hδ0 hp00) hp11
    have hQ1 : Supp i 1 Q := by
      rw [hQdef]
      exact Supp.smul i 1 (2 : K) hp01
    have hTP : Tfun φ ρ P = 2 * (Tfun φ ρ c0 * Tfun φ ρ c1) := by
      rw [hPdef, Tfun_sub, Tfun_sub, hTδ, hU, hV]
      have hxloc : (Tfun φ ρ c0 + Tfun φ ρ c1) ^ 2 = φ a0 := by
        rw [← hxUV]; exact hxT
      exact bwLocal422_two_UV_eq hxloc
    have hTQ : Tfun φ ρ Q = 2 * (Tfun φ ρ c0 * Tfun φ ρ c1) := by
      rw [hQdef, Tfun_smul, hUV', map_ofNat]
    have hPQ : P = Q := by
      have h : Tfun φ ρ (P - Q) = 0 := by rw [Tfun_sub, hTP, hTQ, sub_self]
      exact sub_eq_zero.mp (hind' (P - Q) h)
    have hP1 : Supp i 1 P := by rw [hPQ]; exact hQ1
    have hPz : P = 0 := Supp_disjoint i (by decide) hP0 hP1
    have hUV0 : Tfun φ ρ c0 * Tfun φ ρ c1 = 0 := by
      have h2 : (2 : ℂ) * (Tfun φ ρ c0 * Tfun φ ρ c1) = 0 := by
        rw [← hTP, hPz, Tfun_zero]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rcases mul_eq_zero.mp (bwLocal422_sign_factor hUV0) with hcase | hcase
    · left
      have hV0 : Tfun φ ρ c1 = 0 := bwLocal422_sub_sign_eq_zero hcase
      have hc1z : c1 = 0 := hind' c1 hV0
      intro ε hε
      have h1 : c1 ε = 0 := congrFun hc1z ε
      rw [hc1def] at h1
      simpa [hε] using h1
    · right
      have hU0 : Tfun φ ρ c0 = 0 := bwLocal422_add_sign_eq_zero hcase
      have hc0z : c0 = 0 := hind' c0 hU0
      intro ε hε
      have h1 : c0 ε = 0 := congrFun hc0z ε
      rw [hc0def] at h1
      simpa [hε] using h1
  -- Step 2: the support of `c` is a single point.
  by_cases hker : ∃ ε, c ε ≠ 0
  · obtain ⟨γ, hγ⟩ := hker
    have huniq : ∀ ε, c ε ≠ 0 → ε = γ := by
      intro ε hε
      funext i
      rcases hcoord i with h | h
      · have he : ε i = 0 := fin2_ne_one _ (fun hc => hε (h ε hc))
        have hg : γ i = 0 := fin2_ne_one _ (fun hc => hγ (h γ hc))
        rw [he, hg]
      · have he : ε i = 1 := fin2_ne_zero _ (fun hc => hε (h ε hc))
        have hg : γ i = 1 := fin2_ne_zero _ (fun hc => hγ (h γ hc))
        rw [he, hg]
    have hc_single : ∀ ε, ε ≠ γ → c ε = 0 := by
      intro ε hε
      by_contra hne
      exact hε (huniq ε hne)
    have hTc : Tfun φ ρ c = φ (c γ) * Bfun ρ γ := Tfun_eq_single φ ρ c γ hc_single
    have hsq : (φ (c γ) * Bfun ρ γ) ^ 2 = φ a0 := by rw [← hTc]; exact hxT
    have hsq2 : φ (c γ ^ 2 * ∏ i, η i ^ (γ i : ℕ)) = φ a0 := by
      rw [map_mul, map_pow, ← Bfun_sq φ η ρ hρ γ, ← hsq]
      ring
    have ha0 : a0 = c γ ^ 2 * ∏ i, η i ^ (γ i : ℕ) := (RingHom.injective φ) hsq2.symm
    exact ⟨γ, c γ * ∏ i, η i ^ (γ i : ℕ), by rw [ha0]; ring⟩
  · push Not at hker
    have hc0 : c = 0 := funext hker
    have hzero : Tfun φ ρ c = 0 := by rw [hc0]; exact Tfun_zero φ ρ
    have h0 : φ a0 = 0 := by rw [← hxT, hzero]; ring
    refine ⟨0, 0, ?_⟩
    have ha0 : a0 = 0 := (RingHom.injective φ) (by rw [h0, map_zero])
    rw [ha0]; simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.kummer_indep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Multi-quadratic Kummer theory (BW §9/§20)

`Work.BW.kummer_indep`: under `KummerCond η` and `ρ i ^ 2 = φ (η i)`, the `2 ^ r` products
`∏ i, ρ i ^ (ε i : ℕ)` are linearly independent over `φ(K)`.

The heart is `kummer_crux` (separate module): a `φ(K)`-linear combination `x` of the products
with `x ^ 2 = φ a₀` forces `a₀` times some product of the `η`'s to be a square. The induction
below peels off coordinate `0`, applies the crux to `ρ 0`, and contradicts `KummerCond`. -/

namespace Work.BW

open Complex
open scoped Classical
open scoped Pointwise

private lemma bwLocal423_pow_mod (ρ : ℂ) (m : ℕ) : ρ ^ m = (ρ ^ 2) ^ (m / 2) * ρ ^ (m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul]

private lemma bwLocal423_div2_mul (a b : Fin 2) : ((a : ℕ) + (b : ℕ)) / 2 = (a : ℕ) * (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> decide

/-- The set of `φ(K)`-linear combinations of the `2^r` products `∏ i, ρ i ^ (ε i : ℕ)`. -/
def ksp {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ) : Set ℂ :=
  {x | ∃ c : (Fin r → Fin 2) → K, x = ∑ ε, φ (c ε) * ∏ i, ρ i ^ (ε i : ℕ)}

private lemma bwLocal423_ksp_eq_span {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (ρ : Fin r → ℂ) :
    letI : Algebra K ℂ := φ.toAlgebra
    ksp φ ρ = (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) : Set ℂ) := by
  letI : Algebra K ℂ := φ.toAlgebra
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun ε _ => ?_
    rw [← RingHom.algebraMap_toAlgebra φ, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (c ε) (Submodule.subset_span (Set.mem_range_self ε))
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    refine ⟨c, ?_⟩
    rw [← hc]
    apply Finset.sum_congr rfl; intro ε _
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

/-- Multiplication rule: `(∏ ρ^ε)(∏ ρ^δ) = φ(∏ η^{ε·δ}) · ∏ ρ^{ε+δ}`. -/
private lemma bwLocal423_ksp_mul_rule {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K)
    (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i)) (ε δ : Fin r → Fin 2) :
    (∏ i, ρ i ^ (ε i : ℕ)) * (∏ i, ρ i ^ (δ i : ℕ)) =
      φ (∏ i, η i ^ ((ε i : ℕ) * (δ i : ℕ))) * (∏ i, ρ i ^ ((ε + δ) i : ℕ)) := by
  rw [map_prod φ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply, Fin.val_add]
  rw [← pow_add]
  rw [show ρ i ^ ((ε i : ℕ) + (δ i : ℕ)) =
        (ρ i ^ 2) ^ (((ε i : ℕ) + (δ i : ℕ)) / 2) * ρ i ^ (((ε i : ℕ) + (δ i : ℕ)) % 2)
      from bwLocal423_pow_mod (ρ i) ((ε i : ℕ) + (δ i : ℕ)), hρ i, ← map_pow, bwLocal423_div2_mul (ε i) (δ i)]

/-- The span of the products is closed under multiplication. -/
lemma ksp_mul {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K)
    (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i)) {x y : ℂ}
    (hx : x ∈ ksp φ ρ) (hy : y ∈ ksp φ ρ) : x * y ∈ ksp φ ρ := by
  letI : Algebra K ℂ := φ.toAlgebra
  have hS := bwLocal423_ksp_eq_span φ ρ
  rw [hS] at hx hy ⊢
  have hmul : (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) *
      (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) ⊆
      (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) : Set ℂ) := by
    rintro z ⟨a, ⟨ε, rfl⟩, b, ⟨δ, rfl⟩, rfl⟩
    show (∏ i, ρ i ^ (ε i : ℕ)) * (∏ i, ρ i ^ (δ i : ℕ)) ∈
      (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) : Set ℂ)
    rw [bwLocal423_ksp_mul_rule φ η ρ hρ, ← RingHom.algebraMap_toAlgebra φ, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (ε + δ)))
  have hSS : (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ)))) *
      (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ)))) ≤
      (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ)))) := by
    rw [Submodule.span_mul_span]
    exact Submodule.span_le.mpr hmul
  exact hSS (Submodule.mul_mem_mul hx hy)

/-- The span of the products is a field: every nonzero element is invertible inside it. -/
lemma ksp_inv {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (η : Fin r → K)
    (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i)) {y : ℂ}
    (hy : y ∈ ksp φ ρ) (hy0 : y ≠ 0) : y⁻¹ ∈ ksp φ ρ := by
  letI : Algebra K ℂ := φ.toAlgebra
  have hkS : ksp φ ρ =
      (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) : Set ℂ) :=
    bwLocal423_ksp_eq_span φ ρ
  set S := Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ))) with hSdef
  have hyS : y ∈ S := by rw [hkS] at hy; exact hy
  haveI : FiniteDimensional K S :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hmul : ∀ v ∈ S, ∀ w ∈ S, v * w ∈ S := by
    intro v hv w hw
    have h := ksp_mul φ η ρ hρ (x := v) (y := w) (by rw [hkS]; exact hv) (by rw [hkS]; exact hw)
    rwa [hkS] at h
  have h1mem : (1 : ℂ) ∈ S := by
    have h : (∏ i, ρ i ^ (((0 : Fin r → Fin 2) i) : ℕ)) ∈
        (Submodule.span K (Set.range (fun ε : Fin r → Fin 2 => ∏ i, ρ i ^ (ε i : ℕ)))) :=
      Submodule.subset_span (Set.mem_range_self (0 : Fin r → Fin 2))
    simpa using h
  let m : S →ₗ[K] S :=
    { toFun := fun v => ⟨y * v.1, hmul y hyS v.1 v.2⟩
      map_add' := by intro a b; ext; simp [mul_add]
      map_smul' := by
        intro c a
        apply Subtype.ext
        show y * (c • (a : ℂ)) = c • (y * (a : ℂ))
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        ring }
  have hinj : Function.Injective m := by
    intro a b hab
    have h1 : y * a.1 = y * b.1 := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel₀ hy0 h1)
  have hsurj := LinearMap.surjective_of_injective hinj
  obtain ⟨v, hv⟩ := hsurj ⟨1, h1mem⟩
  have hv1 : y * v.1 = 1 := congrArg Subtype.val hv
  have hv2 : v.1 = y⁻¹ := by
    calc v.1 = 1 * v.1 := by rw [one_mul]
      _ = (y⁻¹ * y) * v.1 := by rw [inv_mul_cancel₀ hy0]
      _ = y⁻¹ * (y * v.1) := by rw [mul_assoc]
      _ = y⁻¹ * 1 := by rw [hv1]
      _ = y⁻¹ := by rw [mul_one]
  rw [hkS, ← hv2]
  exact v.2

/-- The product over `Fin (r+1)` splits according to the `0`-th coordinate. -/
private lemma bwLocal423_prod_cons {r : ℕ} (ρ : Fin (r+1) → ℂ) (e : Fin 2) (ε : Fin r → Fin 2) :
    (∏ i : Fin (r+1), ρ i ^ (((Fin.cons e ε : Fin (r+1) → Fin 2) i) : ℕ)) =
      ρ 0 ^ (e : ℕ) * ∏ i : Fin r, ρ i.succ ^ (ε i : ℕ) := by
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- Reindexing a sum over `Fin (r+1) → Fin 2` by the first coordinate. -/
private lemma bwLocal423_sum_cons {M : Type*} [AddCommMonoid M] {r : ℕ}
    (f : (Fin (r+1) → Fin 2) → M) :
    (∑ γ : Fin (r+1) → Fin 2, f γ) = ∑ p : Fin 2 × (Fin r → Fin 2), f (Fin.cons p.1 p.2) := by
  symm
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 2))
    (fun p : Fin 2 × (Fin r → Fin 2) => f (Fin.cons p.1 p.2)) f (fun p => ?_)
  rw [show (Fin.consEquiv (fun _ => Fin 2)) p = Fin.cons p.1 p.2 from
    funext (fun i => by rw [Fin.consEquiv_apply])]

/-- Multi-quadratic Kummer independence (main induction). -/
theorem kummer_indep_aux {K : Type*} [Field K] :
    ∀ (r : ℕ) (φ : K →+* ℂ) (η : Fin r → K) (hη : ∀ i, η i ≠ 0)
      (hK : KummerCond η) (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ^ 2 = φ (η i))
      (a : (Fin r → Fin 2) → K),
      (∑ ε, φ (a ε) * ∏ i, ρ i ^ (ε i : ℕ)) = 0 → a = 0 := by
  intro r
  induction r with
  | zero =>
    intro φ η hη hK ρ hρ a ha
    funext ε
    have h1 : ∑ ε' : Fin 0 → Fin 2, φ (a ε') * ∏ i, ρ i ^ (ε' i : ℕ) = φ (a ε) := by
      have hc : ∀ x : Fin 0 → Fin 2, φ (a x) * ∏ i, ρ i ^ (x i : ℕ) = φ (a ε) := by
        intro x; rw [Subsingleton.elim x ε]; simp
      rw [Finset.sum_congr rfl (fun x _ => hc x)]; simp
    rw [h1] at ha
    exact RingHom.injective φ (by simpa using ha)
  | succ r ih =>
    intro φ η hη hK ρ hρ a ha
    set ρ' : Fin r → ℂ := fun i => ρ i.succ with hρ'e
    set η' : Fin r → K := fun i => η i.succ with hη'e
    have hρ' : ∀ i, ρ' i ^ 2 = φ (η' i) := fun i => hρ i.succ
    have hη' : ∀ i, η' i ≠ 0 := fun i => hη i.succ
    have hK' : KummerCond η' := by
      intro e he
      have he' : (Fin.cons 0 e : Fin (r+1) → Fin 2) ≠ 0 := by
        intro h0
        apply he
        funext i
        have := congrFun h0 i.succ
        simpa using this
      have h2 := hK (Fin.cons 0 e) he'
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
        one_mul] at h2
      exact h2
    have hind : ∀ (b : (Fin r → Fin 2) → K),
        (∑ ε, φ (b ε) * ∏ i, ρ' i ^ (ε i : ℕ)) = 0 → b = 0 :=
      ih φ η' hη' hK' ρ' hρ'
    set a0f : (Fin r → Fin 2) → K := fun ε => a (Fin.cons 0 ε) with ha0f
    set a1f : (Fin r → Fin 2) → K := fun ε => a (Fin.cons 1 ε) with ha1f
    set X : ℂ := ∑ ε, φ (a0f ε) * ∏ i, ρ' i ^ (ε i : ℕ) with hX
    set Y : ℂ := ∑ ε, φ (a1f ε) * ∏ i, ρ' i ^ (ε i : ℕ) with hY
    have hsplit : (∑ γ : Fin (r+1) → Fin 2, φ (a γ) * ∏ i, ρ i ^ (γ i : ℕ))
        = ∑ ε : Fin r → Fin 2, (φ (a0f ε) + φ (a1f ε) * ρ 0) * ∏ i, ρ' i ^ (ε i : ℕ) := by
      rw [bwLocal423_sum_cons (fun γ : Fin (r+1) → Fin 2 => φ (a γ) * ∏ i, ρ i ^ (γ i : ℕ)),
        Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro ε _
      rw [Fin.sum_univ_two]
      simp only [bwLocal423_prod_cons ρ 0 ε, bwLocal423_prod_cons ρ 1 ε, Fin.val_zero, pow_zero, mul_one,
        Fin.val_one, pow_one]
      have h0 : a (Fin.cons 0 ε) = a0f ε := by rw [ha0f]
      have h1 : a (Fin.cons 1 ε) = a1f ε := by rw [ha1f]
      rw [h0, h1]; ring
    have hrel : X + ρ 0 * Y = 0 := by
      have hXY : X + ρ 0 * Y =
          ∑ ε : Fin r → Fin 2, (φ (a0f ε) + φ (a1f ε) * ρ 0) * ∏ i, ρ' i ^ (ε i : ℕ) := by
        rw [hX, hY, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ε _
        ring
      rw [hXY, ← hsplit, ha]
    by_cases hY0 : Y = 0
    · have hX0 : X = 0 := by rw [hY0, mul_zero, add_zero] at hrel; exact hrel
      have ha0 : a0f = 0 := hind a0f (by rw [← hX]; exact hX0)
      have ha1 : a1f = 0 := hind a1f (by rw [← hY]; exact hY0)
      funext γ
      rw [← Fin.cons_self_tail γ]
      by_cases h : γ 0 = 0
      · rw [h]; exact congrFun ha0 (Fin.tail γ)
      · rw [Fin.eq_one_of_ne_zero (γ 0) h]; exact congrFun ha1 (Fin.tail γ)
    · exfalso
      have hYmem : Y ∈ ksp φ ρ' := ⟨a1f, hY⟩
      have hXmem : X ∈ ksp φ ρ' := ⟨a0f, hX⟩
      have hYinv : Y⁻¹ ∈ ksp φ ρ' := ksp_inv φ η' ρ' hρ' hYmem hY0
      have hXneg : -X ∈ ksp φ ρ' := by
        refine ⟨fun ε => -a0f ε, ?_⟩
        rw [hX, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro ε _
        rw [map_neg]; ring
      have hXY0 : -X * Y⁻¹ = ρ 0 := by
        have h1 : ρ 0 * Y = -X := eq_neg_of_add_eq_zero_right hrel
        calc -X * Y⁻¹ = (ρ 0 * Y) * Y⁻¹ := by rw [h1]
          _ = ρ 0 := by rw [mul_assoc, mul_inv_cancel₀ hY0, mul_one]
      have hρ0mem : ρ 0 ∈ ksp φ ρ' := by
        have := ksp_mul φ η' ρ' hρ' hXneg hYinv
        rwa [hXY0] at this
      obtain ⟨c, hc⟩ := hρ0mem
      have hx : (∑ ε, φ (c ε) * ∏ i, ρ' i ^ (ε i : ℕ)) ^ 2 = φ (η 0) := by
        rw [← hc, hρ 0]
      obtain ⟨γ, u, hu⟩ := kummer_crux φ η' ρ' hρ' hind c (η 0) hx
      refine (hK (Fin.cons 1 γ) ?_) ?_
      · intro h0
        have := congrFun h0 0
        simpa using this
      · refine ⟨u, ?_⟩
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_one, pow_one]
        rw [show (∏ i : Fin r, η i.succ ^ (γ i : ℕ)) = ∏ i, η' i ^ (γ i : ℕ) from by rw [hη'e]]
        rw [hu, sq]

/-- Multi-quadratic Kummer theory: under `KummerCond η`, for any choice of square roots
`ρᵢ² = φ(ηᵢ)` the `2^r` products `∏ ρᵢ^{εᵢ}` are linearly independent over `φ(K)`. -/
theorem kummer_indep {K : Type*} [Field K] [NumberField K] {r : ℕ} (φ : K →+* ℂ)
    (η : Fin r → K) (hη : ∀ i, η i ≠ 0) (hK : KummerCond η) (ρ : Fin r → ℂ)
    (hρ : ∀ i, ρ i ^ 2 = φ (η i)) (a : (Fin r → Fin 2) → K)
    (ha : ∑ ε, φ (a ε) * ∏ i, ρ i ^ (ε i : ℕ) = 0) :
    a = 0 :=
  kummer_indep_aux r φ η hη hK ρ hρ a ha

end Work.BW

end

/- SOURCE: Submission.Work.BW.Est17Ext -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Definitions for `est17`: the Kummer extension `L = ℚ(φ(K), ρ₁,…,ρ_r) ⊆ ℂ` with
`ρ_j² = φ(η_j)`, together with its number-field structure and the place `w₀` induced by the
inclusion `L ⊆ ℂ`. -/

namespace Work.BW

open Complex
open NumberField

/-- A `ℚ`-basis of `K`. -/
noncomputable def kbasis (K : Type*) [Field K] [NumberField K] :
    Module.Basis (Fin (Module.finrank ℚ K)) ℚ K :=
  Module.finBasis ℚ K

/-- An element of a number field is integral over `ℚ`, hence so is its image under any embedding. -/
theorem isIntegral_phi {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    IsIntegral ℚ (φ x) := by
  refine isAlgebraic_iff_isIntegral.mp ?_
  have h := (Algebra.IsAlgebraic.isAlgebraic x).ringHom_of_comp_eq (RingHom.id ℚ) φ
    Function.injective_id ?_
  · exact h
  · ext q
    simpa using map_ratCast φ q

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- `L = ℚ(φ(K), ρ₁, …, ρ_r)`, a subfield of `ℂ`. -/
noncomputable def EL (φ : K →+* ℂ) (ρ : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (Set.range (fun i => φ (kbasis K i)) ∪ Set.range ρ)

theorem EL_finite {φ : K →+* ℂ} {ρ : Fin r → ℂ} {η : Fin r → K}
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) : FiniteDimensional ℚ (EL φ ρ) := by
  rw [EL]
  refine IntermediateField.finiteDimensional_adjoin ?_
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, rfl⟩ := hx
    exact isIntegral_phi φ (kbasis K i)
  · obtain ⟨j, rfl⟩ := hx
    exact IsIntegral.of_pow (by norm_num) (hρ j ▸ isIntegral_phi φ (η j))

theorem EL_charZero {φ : K →+* ℂ} {ρ : Fin r → ℂ} : CharZero (EL φ ρ) :=
  charZero_of_inj_zero fun n hn => by
    have h2 : ((n : ℕ) : ℂ) = 0 := by
      have := congrArg (fun z : EL φ ρ => ((IntermediateField.val (EL φ ρ)).toRingHom z : ℂ)) hn
      simpa using this
    exact_mod_cast h2

theorem EL_numberField {φ : K →+* ℂ} {ρ : Fin r → ℂ} {η : Fin r → K}
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) : NumberField (EL φ ρ) := by
  haveI := EL_finite hρ
  haveI := EL_charZero (φ := φ) (ρ := ρ)
  exact NumberField.mk

/-- The natural map `K →+* L`. -/
noncomputable def inclE (φ : K →+* ℂ) (ρ : Fin r → ℂ) : K →+* EL φ ρ where
  toFun x := ⟨φ x, by
    rw [EL]
    have hxb : x = ∑ i, (kbasis K).repr x i • kbasis K i := ((kbasis K).sum_repr x).symm
    rw [hxb, map_sum]
    refine IntermediateField.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    have hq : φ (algebraMap ℚ K ((kbasis K).repr x i)) = algebraMap ℚ ℂ ((kbasis K).repr x i) := by
      simpa using map_ratCast φ ((kbasis K).repr x i)
    rw [hq]
    exact IntermediateField.mul_mem _
      (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))⟩
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp

@[simp] theorem inclE_coe {φ : K →+* ℂ} {ρ : Fin r → ℂ} (x : K) :
    ((inclE φ ρ x : EL φ ρ) : ℂ) = φ x := rfl

/-- `ρ_j` as an element of `L`. -/
noncomputable def rhoE (φ : K →+* ℂ) (ρ : Fin r → ℂ) (j : Fin r) : EL φ ρ :=
  ⟨ρ j, IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨j, rfl⟩)⟩

@[simp] theorem rhoE_coe {φ : K →+* ℂ} {ρ : Fin r → ℂ} (j : Fin r) :
    ((rhoE φ ρ j : EL φ ρ) : ℂ) = ρ j := rfl

theorem rhoE_sq {φ : K →+* ℂ} {ρ : Fin r → ℂ} {η : Fin r → K} (hρ : ∀ j, ρ j ^ 2 = φ (η j))
    (j : Fin r) : rhoE φ ρ j ^ 2 = inclE φ ρ (η j) := by
  ext
  simp [hρ j]

/-- The infinite place of `L` induced by the inclusion `L ⊆ ℂ`. -/
noncomputable def w0 (φ : K →+* ℂ) (ρ : Fin r → ℂ) : InfinitePlace (EL φ ρ) :=
  InfinitePlace.mk ((IntermediateField.val (EL φ ρ)).toRingHom)

@[simp] theorem w0_apply {φ : K →+* ℂ} {ρ : Fin r → ℂ} (x : EL φ ρ) :
    w0 φ ρ x = ‖(x : ℂ)‖ := rfl

/-! ### The points of the Kummer extension -/

variable {n : ℕ} (α : Fin n → K) (v : ℕ) (Lm : Fin r → Fin n → ℤ)

/-- `ρ_j = exp (lamP_j / 2)`, a square root of `φ(α'_j)` in `ℂ`. -/
noncomputable def rhoC (φ : K →+* ℂ) (α : Fin n → K) (v : ℕ) (Lm : Fin r → Fin n → ℤ)
    (j : Fin r) : ℂ :=
  Complex.exp (lamP φ α v Lm j / 2)

theorem rhoC_sq {φ : K →+* ℂ} {α' : Fin r → K}
    (hexp : ∀ j, Complex.exp (lamP φ α v Lm j) = φ (α' j)) (j : Fin r) :
    rhoC φ α v Lm j ^ 2 = φ (α' j) := by
  rw [rhoC, pow_two, ← Complex.exp_add, ← hexp j]
  congr 1
  ring

/-- `γ = acg … (s/2)` viewed as an element of `L`, given its membership in `L`. -/
noncomputable def gamE {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    (φ : K →+* ℂ) (b : Fin n → ℤ) (k : Fin n)
    (p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K)
    (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (h : acg φ α b k Lm ι v σ p J μ t0 t ((s : ℂ) / 2) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ)) :
    EL φ (rhoC φ α v Lm) :=
  ⟨acg φ α b k Lm ι v σ p J μ t0 t ((s : ℂ) / 2), h⟩

@[simp] theorem gamE_coe {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {φ : K →+* ℂ} {b : Fin n → ℤ} {k : Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    {J : ℕ} {μ : Fin r → ℕ} {t0 : ℕ} {t : Fin (r - 1) → ℕ} {s : ℤ}
    {h : acg φ α b k Lm ι v σ p J μ t0 t ((s : ℂ) / 2) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ)} :
    ((gamE α v Lm φ b k p J μ t0 t s h : EL φ (rhoC φ α v Lm)) : ℂ)
      = acg φ α b k Lm ι v σ p J μ t0 t ((s : ℂ) / 2) := rfl

/-- `Ω_w = Σ_j D_j log⁺ w(α'_j)` for a place `w` of the Kummer extension
(`w` an arbitrary absolute value of `L`, so that this applies to finite and infinite places). -/
noncomputable def acOmega {σl : Fin r → ℝ} (φ : K →+* ℂ) (ρ : Fin r → ℂ) (α' : Fin r → K)
    (w : AbsoluteValue (EL φ ρ) ℝ) : ℝ :=
  ∑ j, (pDj r (dK K) σl j : ℝ) * (w (inclE φ ρ (α' j))).posLog

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_finrank -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedSectionVars false

namespace Work.BW

open Complex

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-! ## The `2^r · [K : ℚ]` family spanning `ℚ(φ(K), ρ)`

`EL φ ρ` is the subfield `ℚ(φ(K), ρ₁,…,ρ_r) ⊆ ℂ`.  For `kᵢ` a `ℚ`-basis of `K` and
`ε : Fin r → Fin 2` we consider the complex numbers `φ(kᵢ)·∏ⱼ ρⱼ^{εⱼ}`.  They span `EL φ ρ` over
`ℚ` (because `ksp φ ρ`, the set of `φ(K)`-linear combinations of the `2^r` products `∏ⱼ ρⱼ^{εⱼ}`,
equals both `EL φ ρ` and the `ℚ`-span of this family), and under the Kummer condition they are
`ℚ`-linearly independent (`kummer_indep`).  Hence they form a `ℚ`-basis and
`[EL φ ρ : ℚ] = 2^r · [K : ℚ]`. -/

/-- The family of `2^r · [K : ℚ]` complex numbers `φ(kᵢ)·∏ⱼ ρⱼ^{εⱼ}`. -/
noncomputable def bwVec (φ : K →+* ℂ) (ρ : Fin r → ℂ) :
    Fin (Module.finrank ℚ K) × (Fin r → Fin 2) → ℂ :=
  fun p => φ (kbasis K p.1) * ∏ j, ρ j ^ (p.2 j : ℕ)

@[simp] theorem bwVec_apply (φ : K →+* ℂ) (ρ : Fin r → ℂ)
    (p : Fin (Module.finrank ℚ K) × (Fin r → Fin 2)) :
    bwVec φ ρ p = φ (kbasis K p.1) * ∏ j, ρ j ^ (p.2 j : ℕ) := rfl

/-- `algebraMap ℚ A q = (q : A)`. -/
theorem algebraMap_ratCast_eq (A : Type*) [DivisionRing A] [Algebra ℚ A] (q : ℚ) :
    algebraMap ℚ A q = (q : A) := by
  simpa using (algebraMap.coe_ratCast ℚ A q)

/-- `φ (algebraMap ℚ K q) = (q : ℂ)`. -/
theorem phi_algebraMap_rat (φ : K →+* ℂ) (q : ℚ) :
    φ (algebraMap ℚ K q) = (q : ℂ) := by
  rw [algebraMap_ratCast_eq K q]
  exact map_ratCast φ q

/-! ### `ksp` and its elementary members -/

/-- `ksp φ ρ` is the range of `Tfun φ ρ`. -/
theorem mem_ksp_iff {φ : K →+* ℂ} {ρ : Fin r → ℂ} {x : ℂ} :
    x ∈ ksp φ ρ ↔ ∃ c : (Fin r → Fin 2) → K, Tfun φ ρ c = x := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

theorem zero_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) : (0 : ℂ) ∈ ksp φ ρ :=
  mem_ksp_iff.mpr ⟨0, Tfun_zero φ ρ⟩

theorem one_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) : (1 : ℂ) ∈ ksp φ ρ :=
  mem_ksp_iff.mpr ⟨fun ε => if ε = 0 then (1 : K) else 0, by
    rw [Tfun_single φ ρ (1 : K), map_one]⟩

theorem add_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) {x y : ℂ}
    (hx : x ∈ ksp φ ρ) (hy : y ∈ ksp φ ρ) : x + y ∈ ksp φ ρ := by
  obtain ⟨c, rfl⟩ := mem_ksp_iff.mp hx
  obtain ⟨d, rfl⟩ := mem_ksp_iff.mp hy
  exact mem_ksp_iff.mpr ⟨c + d, Tfun_add φ ρ c d⟩

theorem neg_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) {x : ℂ} (hx : x ∈ ksp φ ρ) :
    -x ∈ ksp φ ρ := by
  obtain ⟨c, rfl⟩ := mem_ksp_iff.mp hx
  exact mem_ksp_iff.mpr ⟨-c, Tfun_neg φ ρ c⟩

theorem rat_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) (q : ℚ) : (q : ℂ) ∈ ksp φ ρ :=
  mem_ksp_iff.mpr ⟨fun ε => if ε = 0 then (q : K) else 0, by
    rw [Tfun_single φ ρ (q : K), map_ratCast]⟩

theorem phi_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) (a : K) : φ a ∈ ksp φ ρ :=
  mem_ksp_iff.mpr ⟨fun ε => if ε = 0 then a else 0, Tfun_single φ ρ a⟩

theorem mul_mem_ksp (φ : K →+* ℂ) (η : Fin r → K) (ρ : Fin r → ℂ)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) {x y : ℂ} (hx : x ∈ ksp φ ρ) (hy : y ∈ ksp φ ρ) :
    x * y ∈ ksp φ ρ :=
  ksp_mul φ η ρ hρ hx hy

/-! ### `Bfun` and `ρ_j` in `ksp` -/

theorem Bfun_single (ρ : Fin r → ℂ) (j : Fin r) :
    Bfun ρ (Pi.single j (1 : Fin 2)) = ρ j := by
  rw [Bfun, Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · intro h; exact absurd (Finset.mem_univ j) h

theorem Bfun_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) (ε : Fin r → Fin 2) :
    Bfun ρ ε ∈ ksp φ ρ := by
  refine mem_ksp_iff.mpr ⟨fun δ => if δ = ε then (1 : K) else 0, ?_⟩
  rw [Tfun_eq_single φ ρ _ ε (fun δ hδ => if_neg hδ)]
  simp

theorem rho_mem_ksp (φ : K →+* ℂ) (ρ : Fin r → ℂ) (j : Fin r) : ρ j ∈ ksp φ ρ := by
  refine mem_ksp_iff.mpr ⟨fun δ => if δ = Pi.single j (1 : Fin 2) then (1 : K) else 0, ?_⟩
  rw [Tfun_eq_single φ ρ _ (Pi.single j (1 : Fin 2)) (fun δ hδ => if_neg hδ)]
  simp [Bfun_single]

/-! ### `ksp ⊆ EL` -/

theorem ksp_subset_EL (φ : K →+* ℂ) (ρ : Fin r → ℂ) {x : ℂ} (hx : x ∈ ksp φ ρ) :
    x ∈ (EL φ ρ : Set ℂ) := by
  obtain ⟨c, rfl⟩ := mem_ksp_iff.mp hx
  simp only [Tfun, Bfun]
  refine (EL φ ρ).toSubfield.sum_mem (fun ε _ => ?_)
  refine (EL φ ρ).toSubfield.mul_mem (by simpa using (inclE φ ρ (c ε)).2) ?_
  refine (EL φ ρ).toSubfield.prod_mem (fun i _ => ?_)
  exact pow_mem (by simpa using (rhoE φ ρ i).2) (ε i : ℕ)

/-! ### `EL ⊆ ksp` -/

theorem EL_subset_ksp (φ : K →+* ℂ) (η : Fin r → K) (ρ : Fin r → ℂ)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) {x : ℂ} (hx : x ∈ (EL φ ρ : Set ℂ)) :
    x ∈ ksp φ ρ := by
  have hx' : x ∈ Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪
      (Set.range (fun i => φ (kbasis K i)) ∪ Set.range ρ)) := by
    have h1 : x ∈ (IntermediateField.adjoin ℚ
        (Set.range (fun i => φ (kbasis K i)) ∪ Set.range ρ) : Set ℂ) := hx
    rw [← IntermediateField.coe_toSubfield] at h1
    rw [IntermediateField.adjoin_toSubfield] at h1
    exact h1
  exact Subfield.closure_induction (p := fun x _ => x ∈ ksp φ ρ)
    (fun y hy => by
      rcases hy with hy | hy
      · obtain ⟨q, rfl⟩ := hy
        rw [algebraMap_ratCast_eq ℂ q]
        exact rat_mem_ksp φ ρ q
      · rcases hy with hy | hy
        · obtain ⟨i, rfl⟩ := hy; exact phi_mem_ksp φ ρ (kbasis K i)
        · obtain ⟨j, rfl⟩ := hy; exact rho_mem_ksp φ ρ j)
    (one_mem_ksp φ ρ)
    (fun y z _ _ hy hz => add_mem_ksp φ ρ hy hz)
    (fun y _ hy => neg_mem_ksp φ ρ hy)
    (fun y _ hy => by
      by_cases h : y = 0
      · rw [h, inv_zero]; exact zero_mem_ksp φ ρ
      · exact ksp_inv φ η ρ hρ hy h)
    (fun y z _ _ hy hz => mul_mem_ksp φ η ρ hρ hy hz)
    hx'

/-! ### `ksp ⊆ span` -/

theorem ksp_subset_span (φ : K →+* ℂ) (ρ : Fin r → ℂ) {x : ℂ} (hx : x ∈ ksp φ ρ) :
    x ∈ Submodule.span ℚ (Set.range (bwVec φ ρ)) := by
  obtain ⟨c, rfl⟩ := mem_ksp_iff.mp hx
  simp only [Tfun]
  have hrepr : ∀ ε : Fin r → Fin 2, φ (c ε)
      = ∑ i, ((kbasis K).repr (c ε) i : ℂ) * φ (kbasis K i) := by
    intro ε
    conv_lhs => rw [← (kbasis K).sum_repr (c ε)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, map_mul, phi_algebraMap_rat φ]
  have hε : (∑ ε : Fin r → Fin 2, φ (c ε) * Bfun ρ ε)
      = ∑ ε : Fin r → Fin 2, ∑ i, ((kbasis K).repr (c ε) i) • bwVec φ ρ (i, ε) := by
    apply Finset.sum_congr rfl
    intro ε _
    rw [hrepr ε, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [bwVec_apply, Bfun, Algebra.smul_def, algebraMap_ratCast_eq ℂ]
    ring
  have hpair : (∑ ε : Fin r → Fin 2, ∑ i, ((kbasis K).repr (c ε) i) • bwVec φ ρ (i, ε))
      = ∑ p : Fin (Module.finrank ℚ K) × (Fin r → Fin 2),
          ((kbasis K).repr (c p.2) p.1) • bwVec φ ρ p :=
    (Fintype.sum_prod_type_right (f := fun p : Fin (Module.finrank ℚ K) × (Fin r → Fin 2) =>
      ((kbasis K).repr (c p.2) p.1) • bwVec φ ρ p)).symm
  rw [hε, hpair]
  exact Submodule.sum_mem _ (fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p)))

/-! ### Linear independence of the family -/

theorem linIndep_bwVec (φ : K →+* ℂ) (η : Fin r → K) (hη : ∀ j, η j ≠ 0)
    (hK : KummerCond η) (ρ : Fin r → ℂ) (hρ : ∀ j, ρ j ^ 2 = φ (η j)) :
    LinearIndependent ℚ (bwVec φ ρ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ ε : Fin r → Fin 2,
      φ (∑ i, g (i, ε) • kbasis K i) * ∏ j, ρ j ^ (ε j : ℕ) = 0 := by
    have h1 : ∀ ε : Fin r → Fin 2,
        (∑ i, g (i, ε) • bwVec φ ρ (i, ε))
          = φ (∑ i, g (i, ε) • kbasis K i) * ∏ j, ρ j ^ (ε j : ℕ) := by
      intro ε
      have h2 : ∀ i, g (i, ε) • bwVec φ ρ (i, ε)
          = ((g (i, ε) : ℂ) * φ (kbasis K i)) * ∏ j, ρ j ^ (ε j : ℕ) := by
        intro i
        simp only [bwVec_apply, Bfun, Algebra.smul_def, algebraMap_ratCast_eq ℂ]
        ring
      rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.sum_mul]
      congr 1
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, map_mul, phi_algebraMap_rat φ]
    calc ∑ ε : Fin r → Fin 2, φ (∑ i, g (i, ε) • kbasis K i) * ∏ j, ρ j ^ (ε j : ℕ)
        = ∑ ε : Fin r → Fin 2, ∑ i, g (i, ε) • bwVec φ ρ (i, ε) := by
          apply Finset.sum_congr rfl; intro ε _; rw [h1 ε]
      _ = ∑ p : Fin (Module.finrank ℚ K) × (Fin r → Fin 2), g p • bwVec φ ρ p :=
          (Fintype.sum_prod_type_right (f := fun p : Fin (Module.finrank ℚ K) × (Fin r → Fin 2) =>
            g p • bwVec φ ρ p)).symm
      _ = 0 := hg
  have ha := kummer_indep φ η hη hK ρ hρ (fun ε => ∑ i, g (i, ε) • kbasis K i) hsum
  intro p
  obtain ⟨i, ε⟩ := p
  have h0 : ∑ i', g (i', ε) • kbasis K i' = 0 := congrFun ha ε
  exact Fintype.linearIndependent_iff.mp (kbasis K).linearIndependent (fun i' => g (i', ε)) h0 i

/-! ### The degree of the Kummer extension -/

/-- The degree of the Kummer extension: `[ℚ(φ(K), ρ₁,…,ρ_r) : ℚ] = 2^r · [K : ℚ]`
when `ρ_j² = φ(η_j)` and the `η_j` satisfy the Kummer condition. -/
theorem est17_finrank {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {η : Fin r → K} (hη : ∀ j, η j ≠ 0)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) (hK : KummerCond η) :
    Module.finrank ℚ (EL φ ρ) = 2 ^ r * Module.finrank ℚ K := by
  have hli := linIndep_bwVec φ η hη hK ρ hρ
  have hgen : Set.range (bwVec φ ρ) ⊆ ksp φ ρ := by
    rintro y ⟨p, rfl⟩
    rw [bwVec_apply]
    exact mul_mem_ksp φ η ρ hρ (phi_mem_ksp φ ρ (kbasis K p.1))
      (by simpa only [Bfun] using Bfun_mem_ksp φ ρ p.2)
  have hS_sub : ∀ x ∈ (Submodule.span ℚ (Set.range (bwVec φ ρ)) : Set ℂ),
      x ∈ ksp φ ρ := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ ksp φ ρ) (fun y hy => hgen hy)
      (zero_mem_ksp φ ρ) (fun y z _ _ hy hz => add_mem_ksp φ ρ hy hz) (fun a y _ hy => ?_) hx
    rw [Algebra.smul_def, algebraMap_ratCast_eq ℂ]
    exact mul_mem_ksp φ η ρ hρ (rat_mem_ksp φ ρ a) hy
  have hS_sub_EL : ∀ x ∈ (Submodule.span ℚ (Set.range (bwVec φ ρ)) : Set ℂ),
      x ∈ (EL φ ρ : Set ℂ) :=
    fun x hx => ksp_subset_EL φ ρ (hS_sub x hx)
  have hEL_sub_S : ∀ x ∈ (EL φ ρ : Set ℂ),
      x ∈ (Submodule.span ℚ (Set.range (bwVec φ ρ)) : Set ℂ) :=
    fun x hx => ksp_subset_span φ ρ (EL_subset_ksp φ η ρ hρ hx)
  have hS_eq : Submodule.span ℚ (Set.range (bwVec φ ρ)) = (EL φ ρ).toSubalgebra.toSubmodule := by
    ext x
    change x ∈ (Submodule.span ℚ (Set.range (bwVec φ ρ)) : Set ℂ) ↔ x ∈ ((EL φ ρ) : Set ℂ)
    exact ⟨fun hx => hS_sub_EL x hx, fun hx => hEL_sub_S x hx⟩
  calc Module.finrank ℚ (EL φ ρ)
      = Module.finrank ℚ ((EL φ ρ).toSubalgebra) :=
        (IntermediateField.finrank_eq_finrank_subalgebra _).symm
    _ = Module.finrank ℚ ((EL φ ρ).toSubalgebra.toSubmodule) :=
        (Subalgebra.finrank_toSubmodule _).symm
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (bwVec φ ρ))) := by rw [← hS_eq]
    _ = Fintype.card (Fin (Module.finrank ℚ K) × (Fin r → Fin 2)) := finrank_span_eq_card hli
    _ = Module.finrank ℚ K * 2 ^ r := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin]
    _ = 2 ^ r * Module.finrank ℚ K := by rw [mul_comm]

end Work.BW

end
