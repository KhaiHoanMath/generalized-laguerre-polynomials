/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic008
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.Qdesc_val_mem -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `Qdesc_val_mem`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

open MvPolynomial

/-- Rational form of `gam`: the same integer combination of the `λ`'s, evaluated in `ℚ`. -/
noncomputable def qvm_ratGam {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (j : Fin n) (lam : Fin r → ℕ) : ℚ :=
  ∑ i, (((derVec b k L j i : ℤ) : ℚ)) * ((lam i : ℕ) : ℚ)

lemma qvm_gam_eq_ratCast {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (j : Fin n) (lam : Fin r → ℕ) :
    gam b k L j lam = (((qvm_ratGam b k L j lam : ℚ)) : ℂ) := by
  rw [gam, qvm_ratGam]
  push_cast
  rfl

lemma qvm_Delta_ratCast (k : ℕ) (q : ℚ) :
    Delta (((q : ℚ)) : ℂ) k = ((Polynomial.aeval q (deltaPoly k) : ℚ) : ℂ) := by
  rw [Delta]
  exact Polynomial.aeval_algebraMap_apply ℂ q (deltaPoly k)

lemma qvm_aeval_ratCast (q : ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval (((q : ℚ)) : ℂ) p = ((Polynomial.aeval q p : ℚ) : ℂ) :=
  Polynomial.aeval_algebraMap_apply ℂ q p

/-- Evaluating, at the point `(z, e^{zℓ₁}, …)`, the polynomial obtained by substituting
`a·Y₀ + c` into a rational polynomial: the result is the same rational polynomial at `a z + c`. -/
lemma qvm_eval_aeval_lin {r : ℕ} (ℓ : Fin r → ℂ) (z a c : ℂ) (q : Polynomial ℚ) :
    MvPolynomial.eval (ptC ℓ z)
      (Polynomial.aeval (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) q)
      = Polynomial.aeval (a * z + c) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n b =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_add,
      MvPolynomial.algebraMap_apply, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ptC, Fin.cons_zero]

lemma qvm_eval_prod_X_succ {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (lam : Fin r → ℕ) :
    MvPolynomial.eval (ptC ℓ z) (∏ j : Fin r, MvPolynomial.X j.succ ^ (lam j))
      = ∏ j : Fin r, (Complex.exp (z * ℓ j)) ^ (lam j) := by
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]; rfl)

/-- The `K`-valued value of `Q^{(J)}` at the integer `s`, i.e. the element `x ∈ K` with
`φ x = g^{(J)}(s;t)`. Each term of `Qdesc` is `φ` of the corresponding term of this sum: the
rational constants `Δ(γ(λ);t_m)`, `u(h)^{t₀}` and the Hasse derivative at `2^{-J}s + λ₋₁` are
images of rationals, and `α'^{sλ}` is in `K` with `φ`-image `e^{sλ(ℓ)}`. -/
noncomputable def qvm_val {K : Type*} [Field K] {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ)
    (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ)
    (t : Fin (r - 1) → ℕ) (s : ℤ) : K :=
  ∑ lm : AuxIdx r h D0 Dj,
    if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
      p lm
        * (((∏ m, Polynomial.aeval (qvm_ratGam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (deltaPoly (t m)))
              * (ulcm h : ℚ) ^ t0 : ℚ) : K)
        * ((Polynomial.aeval ((((2 : ℚ) ^ J)⁻¹) * (s : ℚ) + ((lm.1 : ℕ) : ℚ))
              (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) : ℚ) : K)
        * ∏ j : Fin r, ((α' j) ^ s) ^ ((lm.2.2 j : ℕ) / 2 ^ J)
    else 0


/-- At an integer `s` the value `g^{(J)}(s;t)` lies in `φ(K)` (BW §15: `g(s) ∈ K`): `Δ` at integers and `Θ` at `2^{-J}s + λ₋₁` are rational, `α'^{sλ} ∈ K`. -/
theorem Qdesc_val_mem {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K)
    (hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j)) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ)
    (t : Fin (r - 1) → ℕ) (s : ℤ) :
    ∃ x : K, fAt (fun j => lamP φ α v L j) (Qdesc φ b k L ι h D0 Dj p J μ t0 t) (s : ℂ) = φ x := by
  classical
  refine ⟨qvm_val b k L α' ι h D0 Dj p J μ t0 t s, ?_⟩
  have hpt : ∀ (c : AuxIdx r h D0 Dj) (m : Fin (r - 1)),
      Delta (gam b k L (ι m) (fun i => (c.2.2 i : ℕ))) (t m)
        = (((Polynomial.aeval (qvm_ratGam b k L (ι m) (fun i => (c.2.2 i : ℕ))) (deltaPoly (t m)) : ℚ)) : ℂ) := by
    intro c m
    rw [qvm_gam_eq_ratCast]
    exact qvm_Delta_ratCast (t m) (qvm_ratGam b k L (ι m) (fun i => (c.2.2 i : ℕ)))
  have hzq : ∀ (c : AuxIdx r h D0 Dj),
      (((((2 : ℚ) ^ J)⁻¹ * (s : ℚ) + ((c.1 : ℕ) : ℚ) : ℚ)) : ℂ)
        = ((2 : ℂ) ^ J)⁻¹ * (s : ℂ) + ((c.1 : ℕ) : ℂ) := by
    intro c
    push_cast
    ring
  have hexpj : ∀ j : Fin r, Complex.exp ((s : ℂ) * lamP φ α v L j) = (φ (α' j)) ^ s := by
    intro j
    rw [Complex.exp_int_mul, hexp j]
  have key : ∀ c : AuxIdx r h D0 Dj,
      MvPolynomial.eval (ptC (fun j => lamP φ α v L j) (s : ℂ))
        (if (∀ j, (c.2.2 j : ℕ) % 2 ^ J = μ j) then
          MvPolynomial.C (φ (p c) * (∏ m, Delta (gam b k L (ι m) (fun i => (c.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0)
            * Polynomial.aeval (MvPolynomial.C (((2 : ℂ) ^ J)⁻¹) * MvPolynomial.X 0 + MvPolynomial.C ((c.1 : ℕ) : ℂ))
                (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((c.2.1 : ℕ) + 1)))
            * ∏ j : Fin r, MvPolynomial.X j.succ ^ ((c.2.2 j : ℕ) / 2 ^ J)
        else 0)
      = φ (if (∀ j, (c.2.2 j : ℕ) % 2 ^ J = μ j) then
          p c
            * (((∏ m, Polynomial.aeval (qvm_ratGam b k L (ι m) (fun i => (c.2.2 i : ℕ))) (deltaPoly (t m)))
                * (ulcm h : ℚ) ^ t0 : ℚ) : K)
            * ((Polynomial.aeval ((((2 : ℚ) ^ J)⁻¹) * (s : ℚ) + ((c.1 : ℕ) : ℚ))
                (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((c.2.1 : ℕ) + 1))) : ℚ) : K)
            * ∏ j : Fin r, ((α' j) ^ s) ^ ((c.2.2 j : ℕ) / 2 ^ J)
        else 0) := by
    intro c
    by_cases hc : (∀ j, (c.2.2 j : ℕ) % 2 ^ J = μ j)
    · rw [if_pos hc, if_pos hc]
      have hprod : (∏ j : Fin r, (Complex.exp ((s : ℂ) * lamP φ α v L j)) ^ ((c.2.2 j : ℕ) / 2 ^ J))
          = ∏ j : Fin r, ((φ (α' j)) ^ s) ^ ((c.2.2 j : ℕ) / 2 ^ J) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [hexpj j]
      have hmap : (∏ x : Fin r, φ (((α' x) ^ s) ^ ((c.2.2 x : ℕ) / 2 ^ J)))
          = ∏ j : Fin r, ((φ (α' j)) ^ s) ^ ((c.2.2 j : ℕ) / 2 ^ J) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [map_pow, map_zpow₀]
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, qvm_eval_aeval_lin,
        qvm_eval_prod_X_succ]
      rw [map_mul, map_mul, map_mul, map_ratCast, map_ratCast, map_prod]
      rw [hmap, hprod]
      simp only [hpt c]
      rw [Rat.cast_mul, Rat.cast_prod, Rat.cast_pow, Rat.cast_natCast, ← qvm_aeval_ratCast, hzq c]
      ring
    · rw [if_neg hc, if_neg hc]
      simp
  rw [fAt, Qdesc, qvm_val, MvPolynomial.eval_sum, map_sum]
  exact Finset.sum_congr rfl (fun c _ => key c)


end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_acg_mem -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-! ### The Kummer extension `L = ℚ(φ(K), ρ₁,…,ρ_r)`

`L = EL φ ρ` (`Submission.Work.BW.Est17Ext`) is the subfield of `ℂ` generated over `ℚ` by the
images `φ (kbasis K i)` of a `ℚ`-basis of `K` and by the `ρ_j`.  Here we collect the closure
facts used below, and the two half-integer facts: the value `Θ(2^{-J}(s/2) + m)` of the rational
polynomial `hasseDeriv t0 (deltaPoly h ^ l)` is a rational (so lies in `L`), and
`exp ((s/2) ℓ_j) = ρ_j ^ s` for `ρ_j = exp (ℓ_j / 2)`. -/

section ELmem

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ} {ρ : Fin r → ℂ}

/-- The image of `K` under `φ` lies in `L`. -/
theorem e17_mem_phi (x : K) : φ x ∈ (EL φ ρ : Set ℂ) := by
  simpa using (inclE φ ρ x).2

/-- The generators `ρ_j` lie in `L`. -/
theorem e17_mem_rho (j : Fin r) : ρ j ∈ (EL φ ρ : Set ℂ) := by
  simpa using (rhoE φ ρ j).2

/-- `L` contains `ℚ`. -/
theorem e17_mem_rat (q : ℚ) : (q : ℂ) ∈ (EL φ ρ : Set ℂ) :=
  SubfieldClass.ratCast_mem (EL φ ρ) q

/-- `L` is closed under natural powers. -/
theorem e17_mem_pow {x : ℂ} (hx : x ∈ (EL φ ρ : Set ℂ)) (m : ℕ) : x ^ m ∈ (EL φ ρ : Set ℂ) := by
  simpa [zpow_natCast] using IntermediateField.pow_mem (EL φ ρ) hx (m : ℤ)

/-- `L` is closed under integer powers. -/
theorem e17_mem_zpow {x : ℂ} (hx : x ∈ (EL φ ρ : Set ℂ)) (m : ℤ) : x ^ m ∈ (EL φ ρ : Set ℂ) :=
  IntermediateField.pow_mem (EL φ ρ) hx m

/-- `L` contains the values of rational polynomials at rational points. -/
theorem e17_mem_aeval_rat (q : ℚ) (P : Polynomial ℚ) :
    Polynomial.aeval (q : ℂ) P ∈ (EL φ ρ : Set ℂ) := by
  rw [qvm_aeval_ratCast]
  exact e17_mem_rat _

/-- The half-integer `Θ`-value `Θ(2^{-J}(s/2) + m; h, l, t₀)` lies in `L`: it is the image of
the rational `Polynomial.aeval (2^{-J}(s/2) + m) (hasseDeriv t0 (deltaPoly h ^ l))`. -/
theorem e17_mem_aeval_half (J t0 h l : ℕ) (s : ℤ) (m : ℕ) :
    Polynomial.aeval (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((m : ℕ) : ℂ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ l)) ∈ (EL φ ρ : Set ℂ) := by
  have harg : ((((2 : ℚ) ^ J)⁻¹ * ((s : ℚ) / 2) + ((m : ℕ) : ℚ) : ℚ) : ℂ)
      = ((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((m : ℕ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [← harg]
  exact e17_mem_aeval_rat _ _

end ELmem

/-- With `ρ_j = exp (ℓ_j / 2)`, one has `exp ((s/2) ℓ_j) = ρ_j ^ s`. -/
theorem e17_rhoC_zpow {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K) (v : ℕ)
    (Lm : Fin r → Fin n → ℤ) (j : Fin r) (s : ℤ) :
    Complex.exp (((s : ℂ) / 2) * lamP φ α v Lm j) = (rhoC φ α v Lm j) ^ s := by
  rw [rhoC, ← Complex.exp_int_mul (lamP φ α v Lm j / 2) s]
  congr 1
  ring

/-- The powers of the square roots `ρ_j = exp (ℓ_j / 2)`: `(exp ((s/2) ℓ_j))^n = ρ_j ^ (s n)`. -/
theorem e17_exp_half_pow {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K) (v : ℕ)
    (Lm : Fin r → Fin n → ℤ) (j : Fin r) (s : ℤ) (n0 : ℕ) :
    (Complex.exp (((s : ℂ) / 2) * lamP φ α v Lm j)) ^ n0
      = (rhoC φ α v Lm j) ^ (s * (n0 : ℤ)) := by
  rw [← Complex.exp_nat_mul (((s : ℂ) / 2) * lamP φ α v Lm j) n0]
  rw [rhoC, ← Complex.exp_int_mul (lamP φ α v Lm j / 2) (s * (n0 : ℤ))]
  congr 1
  push_cast
  ring

/-- The half-integer value `g(s/2) = acg … (s/2)` of the descended auxiliary function lies in
the Kummer extension `L = ℚ(φ(K), ρ₁,…,ρ_r)`, where `ρ_j = exp (lamP_j / 2)` is a square root
of `φ(α'_j)` (so that `exp ((s/2) lamP_j) = ρ_j ^ s`). -/
theorem est17_acg_mem {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ)
    (t : Fin (r - 1) → ℕ) (s : ℤ) :
    acg φ α b k Lm ι v σl p J μ t0 t ((s : ℂ) / 2) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ) := by
  rw [acg_eq_sum (z := (s : ℂ) / 2)]
  refine IntermediateField.sum_mem (EL φ (rhoC φ α v Lm)) (fun lm _ => ?_)
  by_cases hc : estCond J μ lm
  · rw [if_pos hc, estGT, estCoeff, estTorus]
    have hK : φ (p lm) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ) :=
      e17_mem_phi (φ := φ) (ρ := rhoC φ α v Lm) (p lm)
    have hPi : (∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
        ∈ (EL φ (rhoC φ α v Lm) : Set ℂ) := by
      rw [← pgk_phi_piRat φ b k Lm ι (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) t lm]
      exact e17_mem_phi (φ := φ) (ρ := rhoC φ α v Lm) _
    have hU : (ulcm (acH K b v) : ℂ) ^ t0 ∈ (EL φ (rhoC φ α v Lm) : Set ℂ) := by
      rw [← pgk_phi_ulcm φ (acH K b v)]
      exact e17_mem_pow (φ := φ) (ρ := rhoC φ α v Lm)
        (e17_mem_phi (φ := φ) (ρ := rhoC φ α v Lm) _) t0
    have hTh : Polynomial.aeval (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
        (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))
        ∈ (EL φ (rhoC φ α v Lm) : Set ℂ) :=
      e17_mem_aeval_half (φ := φ) (ρ := rhoC φ α v Lm)
        J t0 (acH K b v) ((lm.2.1 : ℕ) + 1) s (lm.1 : ℕ)
    have hExp : (∏ j : Fin r,
        (Complex.exp (((s : ℂ) / 2) * lamP φ α v Lm j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J))
        ∈ (EL φ (rhoC φ α v Lm) : Set ℂ) := by
      refine IntermediateField.prod_mem _ (fun j _ => ?_)
      rw [e17_exp_half_pow φ α v Lm j s ((lm.2.2 j : ℕ) / 2 ^ J)]
      exact e17_mem_zpow (φ := φ) (ρ := rhoC φ α v Lm)
        (e17_mem_rho (φ := φ) (ρ := rhoC φ α v Lm) j) _
    exact IntermediateField.mul_mem _ (IntermediateField.mul_mem _
      (IntermediateField.mul_mem _ (IntermediateField.mul_mem _ hK hPi) hU) hTh) hExp
  · rw [if_neg hc]
    exact IntermediateField.zero_mem _

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_gexp -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ### Coercion lemmas for the Kummer field `L = EL φ ρ`

All of these are the functoriality of the coercion `L ↪ ℂ` (`IntermediateField.val`), stated
with `IntermediateField.val` explicitly so that they do not clash with the analogous lemmas for
`algebraMap`. -/

lemma EL_coe_sum {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ} {ρ : Fin r → ℂ}
    {ι' : Type*} [Fintype ι'] (F : ι' → EL φ ρ) :
    ((∑ i, F i : EL φ ρ) : ℂ) = ∑ i, ((F i : EL φ ρ) : ℂ) :=
  map_sum (IntermediateField.val (EL φ ρ)) F Finset.univ

lemma EL_coe_mul {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ} {ρ : Fin r → ℂ}
    (a b : EL φ ρ) : ((a * b : EL φ ρ) : ℂ) = (a : ℂ) * (b : ℂ) :=
  map_mul (IntermediateField.val (EL φ ρ)) a b

lemma EL_coe_prod {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ} {ρ : Fin r → ℂ}
    {ι' : Type*} [Fintype ι'] (F : ι' → EL φ ρ) :
    ((∏ i, F i : EL φ ρ) : ℂ) = ∏ i, ((F i : EL φ ρ) : ℂ) :=
  map_prod (IntermediateField.val (EL φ ρ)) F Finset.univ

lemma EL_coe_zpow {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ} {ρ : Fin r → ℂ}
    (x : EL φ ρ) (n : ℤ) : ((x ^ n : EL φ ρ) : ℂ) = (x : ℂ) ^ n :=
  map_zpow₀ (IntermediateField.val (EL φ ρ)) x n

lemma EL_coe_rat {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ} {ρ : Fin r → ℂ}
    (q : ℚ) : ((algebraMap ℚ (EL φ ρ) q : EL φ ρ) : ℂ) = algebraMap ℚ ℂ q :=
  Subalgebra.coe_algebraMap (EL φ ρ).toSubalgebra q

/-- Integer division of a natural number by `2 ^ J` is the cast of the natural quotient
(used to identify the exponent `s⌊λ_j/2^J⌋` in its integer-division form). -/
lemma int_ediv_pow (n J : ℕ) : ((n : ℤ) / (2 : ℤ) ^ J) = ((n / 2 ^ J : ℕ) : ℤ) := by
  rw [Int.natCast_div, Nat.cast_pow]
  norm_num

/-- The rational factor `∏_m Δ(γ_m(λ);t_m)·u(h)^{t₀}·Θ(2^{-J}(s/2)+λ₋₁; …)` of the expansion,
viewed in `ℂ`: `algebraMap ℚ ℂ` of it is the product of the corresponding `Δ`-values, `u(h)^{t₀}`
and the `Θ`-value at the complex point `2^{-J}(s/2) + λ₋₁`. -/
lemma est17_rat_map {K : Type*} [Field K] [NumberField K] {n r : ℕ}
    {v : ℕ} {b : Fin n → ℤ} {k : Fin n} {Lm : Fin r → Fin n → ℤ}
    {ι : Fin (r - 1) → Fin n} {σl : Fin r → ℝ}
    (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) :
    (algebraMap ℚ ℂ
        ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
              (deltaPoly (t m)))
          * (ulcm (acH K b v) : ℚ) ^ t0
          * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
              (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))))
      = (∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
          * (ulcm (acH K b v) : ℂ) ^ t0
          * Polynomial.aeval (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
              (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))) := by
  rw [map_mul, map_mul, map_pow, map_prod]
  have hB : algebraMap ℚ ℂ (ulcm (acH K b v) : ℚ) = (ulcm (acH K b v) : ℂ) := by
    rw [map_natCast]
  have hA : (∏ m, algebraMap ℚ ℂ
        (Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
          (deltaPoly (t m))))
      = (∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) := by
    refine Finset.prod_congr rfl (fun m _ => ?_)
    have h1 : algebraMap ℚ ℂ (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
        = gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ)) := by
      rw [map_intCast]
      exact gamInt_cast b k Lm (ι m) _
    rw [← Polynomial.aeval_algebraMap_apply ℂ, Delta, h1]
  have hC : algebraMap ℚ ℂ
        (Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
          (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))
      = Polynomial.aeval (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))) := by
    have h2q : (s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)
        = ((2 : ℚ) ^ J)⁻¹ * ((s : ℚ) / 2) + (lm.1 : ℕ) := by
      simp only [div_eq_mul_inv]
      ring
    have h2 : algebraMap ℚ ℂ ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
        = ((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ) := by
      have h := congrArg (algebraMap ℚ ℂ) h2q
      simpa only [map_add, map_mul, map_inv₀, map_pow, map_div₀, map_natCast, map_intCast,
        map_ofNat] using h
    rw [← Polynomial.aeval_algebraMap_apply ℂ, h2]
  rw [hA, hB, hC]

/-- The value `g(s/2) = acg … (s/2)`, as an element of the Kummer extension
`L = ℚ(φ(K), ρ)`, is the sum over the auxiliary index set of `φ(p lm)` times the
rational factor `∏ Δ(γ;t)·ulcm^{t₀}·Θ((s/2^{J+1})+λ₋₁; h, λ₀+1, t₀)` times
`∏_j ρ_j^{s·⌊λ_j/2^J⌋}` (the parity condition selecting the residue `μ` mod `2^J`),
i.e. the explicit expansion of `Qdesc` at `X₀ = s/2` with `exp((s/2)λ_j) = ρ_j^s`. -/
theorem est17_gexp {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ)
    (t : Fin (r - 1) → ℕ) (s : ℤ)
    [inst : NumberField (EL φ (rhoC φ α v Lm))]
    (hmem : acg φ α b k Lm ι v σl p J μ t0 t ((s : ℂ) / 2) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ)) :
    gamE α v Lm φ b k p J μ t0 t s hmem =
      ∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl),
        if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          inclE φ (rhoC φ α v Lm) (p lm)
            * algebraMap ℚ (EL φ (rhoC φ α v Lm))
                ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
                    (deltaPoly (t m)))
                  * (ulcm (acH K b v) : ℚ) ^ t0
                  * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
                      (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))
            * ∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J))
        else 0 := by
  classical
  apply Subtype.ext
  rw [gamE_coe]
  rw [EL_coe_sum]
  rw [acg_eq_sum]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc, if_pos hc]
    rw [estGT, estCoeff, estTorus]
    rw [EL_coe_mul, EL_coe_mul, EL_coe_prod]
    rw [inclE_coe, EL_coe_rat]
    rw [Finset.prod_congr rfl (fun j _ =>
          EL_coe_zpow (rhoE φ (rhoC φ α v Lm) j) (s * ((lm.2.2 j : ℕ) / 2 ^ J)))]
    simp only [rhoE_coe]
    rw [est17_rat_map]
    have hprod : (∏ j : Fin r,
          Complex.exp (((s : ℂ) / 2) * lamP φ α v Lm j) ^ ((lm.2.2 j : ℕ) / 2 ^ J))
        = ∏ j : Fin r,
          rhoC φ α v Lm j ^ (s * (((lm.2.2 j : ℕ) : ℤ) / (2 : ℤ) ^ J)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [e17_exp_half_pow φ α v Lm j s ((lm.2.2 j : ℕ) / 2 ^ J),
          ← int_ediv_pow (lm.2.2 j) J]
    rw [hprod]
    ring
  · rw [if_neg hc, if_neg hc]
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.Kimg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The image of `K` inside the Kummer extension

For `L = EL φ ρ = ℚ(φ(K), ρ₁,…,ρ_r)`, the map `inclE φ ρ : K →+* L` has image a copy of
`φ(K)`.  We record that image as an intermediate field `Kimg φ ρ`, the induced
`ℚ`-algebra isomorphism `KimgEquiv : K ≃ₐ[ℚ] Kimg φ ρ`, and the fact that `Kimg φ ρ` is a
number field.

These are the ingredients for `Work.BW.est17_height_ext`, which computes the height of a tuple
of `K` in the Kummer extension `L`.
-/

namespace Work.BW

open Complex

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- The image of `K` in `L = EL φ ρ`, as an intermediate field `ℚ ⊆ Kimg ⊆ L`. -/
noncomputable def Kimg (φ : K →+* ℂ) (ρ : Fin r → ℂ) : IntermediateField ℚ (EL φ ρ) :=
  (inclE φ ρ).toRatAlgHom.fieldRange

theorem mem_Kimg {φ : K →+* ℂ} {ρ : Fin r → ℂ} {y : EL φ ρ} :
    y ∈ Kimg φ ρ ↔ ∃ x : K, inclE φ ρ x = y := by
  rw [Kimg, AlgHom.mem_fieldRange]
  simp

theorem inclE_mem_Kimg {φ : K →+* ℂ} {ρ : Fin r → ℂ} (x : K) :
    inclE φ ρ x ∈ Kimg φ ρ :=
  mem_Kimg.mpr ⟨x, rfl⟩

/-- The canonical `ℚ`-algebra isomorphism `K ≃ Kimg φ ρ`, induced by `inclE φ ρ`. -/
noncomputable def KimgEquiv (φ : K →+* ℂ) (ρ : Fin r → ℂ) : K ≃ₐ[ℚ] Kimg φ ρ :=
  AlgEquiv.ofInjective (inclE φ ρ).toRatAlgHom (inclE φ ρ).injective

@[simp]
theorem KimgEquiv_apply {φ : K →+* ℂ} {ρ : Fin r → ℂ} (x : K) :
    ((KimgEquiv φ ρ x : Kimg φ ρ) : EL φ ρ) = inclE φ ρ x :=
  AlgEquiv.ofInjective_apply _ _ x

/-- `Kimg φ ρ` is a number field (as a subfield of the number field `L`). -/
theorem Kimg_numberField (φ : K →+* ℂ) (ρ : Fin r → ℂ) [NumberField (EL φ ρ)] :
    NumberField (Kimg φ ρ) := by
  haveI : CharZero (Kimg φ ρ) := IntermediateField.charZero _
  exact NumberField.mk

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_Kimg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The degree of the Kummer extension over the image of `K`

`L = EL φ ρ = ℚ(φ(K), ρ₁,…,ρ_r)` is generated over the copy `Kimg φ ρ = φ(K)` of `K` by the
square roots `rhoE φ ρ j` of `φ(η j)`, and `rhoE φ ρ j ^ 2 = inclE φ ρ (η j)`.

We prove `[L : Kimg φ ρ] = 2 ^ r` in two steps.

* The `2 ^ r` products `∏ i, (rhoE φ ρ i) ^ (ε i : ℕ)` (`ε : Fin r → Fin 2`) are linearly
  independent over `Kimg φ ρ`: a dependence, transported to `ℂ`, contradicts `kummer_indep`.
* Their `Kimg φ ρ`-span `monoSpan φ ρ` is all of `L`: it is a `Kimg φ ρ`-subalgebra of the field
  `L` (closed under products by `mono_mul`) which is closed under inverses, because the minimal
  polynomial over `Kimg φ ρ` of a nonzero `y ∈ monoSpan φ ρ` has nonzero constant coefficient
  `c₀`, so that the identity `X * q + C c₀ = minpoly` evaluated at `y` exhibits `y⁻¹` as
  `-(c₀⁻¹ • q(y)) ∈ monoSpan φ ρ`.  So the image of `monoSpan φ ρ` in `ℂ` is a subfield of `ℂ`
  containing `ℚ`, the image of `φ(K)` and the `ρ j`, and therefore contains `EL φ ρ` by the
  inductive description of the `ℚ`-adjoin.
-/

namespace Work.BW

open Complex
open Polynomial
open scoped Pointwise

set_option synthInstance.maxHeartbeats 400000

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- The `2 ^ r` monomials `∏ i, ρᵢ ^ εᵢ` in `L = EL φ ρ` (`ε : Fin r → Fin 2`). -/
noncomputable def bwLocal430_mono (φ : K →+* ℂ) (ρ : Fin r → ℂ) (ε : Fin r → Fin 2) : EL φ ρ :=
  ∏ i, (rhoE φ ρ i) ^ (ε i : ℕ)

/-- The `Kimg φ ρ`-span of the `2 ^ r` monomials; it is a `Kimg φ ρ`-subalgebra of `L`. -/
noncomputable def monoSpan (φ : K →+* ℂ) (ρ : Fin r → ℂ) : Submodule ↥(Kimg φ ρ) (EL φ ρ) :=
  Submodule.span ↥(Kimg φ ρ) (Set.range (bwLocal430_mono φ ρ))

/-- The generators of `EL φ ρ` over `ℚ`, as a subset of `ℂ`. -/
noncomputable def ELgens (φ : K →+* ℂ) (ρ : Fin r → ℂ) : Set ℂ :=
  Set.range (fun i => φ (kbasis K i)) ∪ Set.range ρ

/-- The image in `ℂ` of `Kimg φ ρ` together with the `ρ j`. -/
noncomputable def KimgGens (φ : K →+* ℂ) (ρ : Fin r → ℂ) : Set ℂ :=
  Set.range (fun c : ↥(Kimg φ ρ) => ((c : EL φ ρ) : ℂ)) ∪ Set.range ρ

variable {φ : K →+* ℂ} {ρ : Fin r → ℂ}

theorem mono_zero : bwLocal430_mono φ ρ (0 : Fin r → Fin 2) = 1 := by
  simp [bwLocal430_mono]

theorem mono_single (j : Fin r) : bwLocal430_mono φ ρ (Pi.single j 1) = rhoE φ ρ j := by
  have h := Finset.prod_eq_single_of_mem (s := Finset.univ)
    (f := fun i : Fin r => (rhoE φ ρ i) ^ ((Pi.single j (1 : Fin 2) : Fin r → Fin 2) i : ℕ))
    j (Finset.mem_univ j) (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
  simpa [bwLocal430_mono] using h

private lemma bwLocal430_pow_mod (x : EL φ ρ) (m : ℕ) : x ^ m = (x ^ 2) ^ (m / 2) * x ^ (m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul]

private lemma bwLocal430_div2_mul (a b : Fin 2) : ((a : ℕ) + (b : ℕ)) / 2 = (a : ℕ) * (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Multiplication of monomials: the product of two monomials is an element of `Kimg φ ρ` times a
monomial. -/
theorem mono_mul {η : Fin r → K} (hρ : ∀ j, ρ j ^ 2 = φ (η j)) (ε δ : Fin r → Fin 2) :
    bwLocal430_mono φ ρ ε * bwLocal430_mono φ ρ δ =
      inclE φ ρ (∏ i, η i ^ ((ε i : ℕ) * (δ i : ℕ))) * bwLocal430_mono φ ρ (ε + δ) := by
  simp only [bwLocal430_mono]
  rw [map_prod (inclE φ ρ), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply, Fin.val_add]
  rw [← pow_add]
  rw [show (rhoE φ ρ i) ^ ((ε i : ℕ) + (δ i : ℕ)) =
        ((rhoE φ ρ i) ^ 2) ^ (((ε i : ℕ) + (δ i : ℕ)) / 2) *
          (rhoE φ ρ i) ^ (((ε i : ℕ) + (δ i : ℕ)) % 2)
      from bwLocal430_pow_mod (rhoE φ ρ i) ((ε i : ℕ) + (δ i : ℕ)), rhoE_sq hρ i, ← map_pow,
    bwLocal430_div2_mul (ε i) (δ i)]

theorem one_mem_monoSpan : (1 : EL φ ρ) ∈ monoSpan φ ρ := by
  rw [← mono_zero (φ := φ) (ρ := ρ)]
  exact Submodule.subset_span (Set.mem_range_self 0)

theorem coe_mem_monoSpan (c : ↥(Kimg φ ρ)) : (c : EL φ ρ) ∈ monoSpan φ ρ := by
  have h : c • (1 : EL φ ρ) ∈ monoSpan φ ρ := Submodule.smul_mem _ c one_mem_monoSpan
  simpa [Algebra.smul_def] using h

/-- `monoSpan φ ρ` is closed under multiplication. -/
theorem mul_mem_monoSpan {η : Fin r → K} (hρ : ∀ j, ρ j ^ 2 = φ (η j)) {x y : EL φ ρ}
    (hx : x ∈ monoSpan φ ρ) (hy : y ∈ monoSpan φ ρ) : x * y ∈ monoSpan φ ρ := by
  have hmul : (Set.range (bwLocal430_mono φ ρ)) * (Set.range (bwLocal430_mono φ ρ)) ⊆
      (monoSpan φ ρ : Set (EL φ ρ)) := by
    rintro z ⟨a, ⟨ε, rfl⟩, b, ⟨δ, rfl⟩, rfl⟩
    change bwLocal430_mono φ ρ ε * bwLocal430_mono φ ρ δ ∈ (monoSpan φ ρ : Set (EL φ ρ))
    rw [mono_mul hρ ε δ]
    exact Submodule.smul_mem _
      (⟨inclE φ ρ (∏ i, η i ^ ((ε i : ℕ) * (δ i : ℕ))), inclE_mem_Kimg _⟩ : ↥(Kimg φ ρ))
      (Submodule.subset_span (Set.mem_range_self (ε + δ)))
  have hSS : monoSpan φ ρ * monoSpan φ ρ ≤ monoSpan φ ρ := by
    simp only [monoSpan]
    rw [Submodule.span_mul_span]
    exact Submodule.span_le.mpr hmul
  exact hSS (Submodule.mul_mem_mul hx hy)

/-- `monoSpan φ ρ` is closed under inverses: if `y ∈ monoSpan φ ρ` is nonzero, its minimal
polynomial over `Kimg φ ρ` has nonzero constant coefficient `c₀`, and the relation
`X * q + C c₀ = minpoly` evaluated at `y` gives `y * (c₀⁻¹ • q(y)) = -1`, so that
`y⁻¹ = -(c₀⁻¹ • q(y)) ∈ monoSpan φ ρ`. -/
theorem inv_mem_monoSpan {η : Fin r → K} (hρ : ∀ j, ρ j ^ 2 = φ (η j)) [NumberField (EL φ ρ)]
    {y : EL φ ρ} (hy : y ∈ monoSpan φ ρ) : y⁻¹ ∈ monoSpan φ ρ := by
  by_cases hy0 : y = 0
  · rw [hy0, inv_zero]
    exact Submodule.zero_mem _
  · haveI hfin : Module.Finite ↥(Kimg φ ρ) (EL φ ρ) :=
      Module.Finite.of_restrictScalars_finite ℚ _ _
    have hpow : ∀ n : ℕ, y ^ n ∈ monoSpan φ ρ := by
      intro n
      induction n with
      | zero => simpa using one_mem_monoSpan
      | succ n ih => rw [pow_succ]; exact mul_mem_monoSpan hρ ih hy
    have haeval : ∀ q : Polynomial ↥(Kimg φ ρ), aeval y q ∈ monoSpan φ ρ := by
      intro q
      rw [Polynomial.aeval_eq_sum_range]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpow i)
    set p := minpoly ↥(Kimg φ ρ) y with hp
    have hp0 : p.coeff 0 ≠ 0 := by
      rw [hp]
      exact minpoly.coeff_zero_ne_zero (IsIntegral.of_finite ↥(Kimg φ ρ) y) hy0
    have hrel : y * aeval y (Polynomial.divX p) = -(algebraMap ↥(Kimg φ ρ) (EL φ ρ) (p.coeff 0)) := by
      have h := minpoly.aeval (A := ↥(Kimg φ ρ)) y
      rw [← hp, ← Polynomial.X_mul_divX_add p, map_add, Polynomial.aeval_mul,
        Polynomial.aeval_X, Polynomial.aeval_C] at h
      exact add_eq_zero_iff_eq_neg.mp h
    have hw : aeval y (Polynomial.divX p) ∈ monoSpan φ ρ := haeval _
    have hmem : -((p.coeff 0)⁻¹ • aeval y (Polynomial.divX p)) ∈ monoSpan φ ρ :=
      Submodule.neg_mem _ (Submodule.smul_mem _ _ hw)
    have hmul : y * (-((p.coeff 0)⁻¹ • aeval y (Polynomial.divX p))) = 1 := by
      have h1 : y * ((p.coeff 0)⁻¹ • aeval y (Polynomial.divX p)) =
          (p.coeff 0)⁻¹ • (y * aeval y (Polynomial.divX p)) := by
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
      rw [mul_neg, h1, hrel, smul_neg, neg_neg, Algebra.smul_def, ← map_mul,
        inv_mul_cancel₀ hp0, map_one]
    have hfin : y⁻¹ = -((p.coeff 0)⁻¹ • aeval y (Polynomial.divX p)) := by
      refine mul_left_cancel₀ hy0 ?_
      rw [mul_inv_cancel₀ hy0, hmul]
    rw [hfin]
    exact hmem

/-- `monoSpan φ ρ` is the whole of `L = EL φ ρ`: it is a finite dimensional `Kimg φ ρ`-subalgebra
of the field `L` closed under inverses, and its image in `ℂ` contains the `ℚ`-generators of `L`. -/
theorem monoSpan_eq_top {η : Fin r → K} (hρ : ∀ j, ρ j ^ 2 = φ (η j)) [NumberField (EL φ ρ)] :
    monoSpan φ ρ = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  have hgens : ELgens φ ρ ⊆ KimgGens φ ρ := by
    intro z hz
    rcases hz with ⟨i, rfl⟩ | hz
    · exact Or.inl ⟨⟨inclE φ ρ (kbasis K i), inclE_mem_Kimg _⟩, rfl⟩
    · exact Or.inr hz
  have hclos := Subfield.closure_mono (Set.union_subset_union (fun _ hz => hz : Set.range (algebraMap ℚ ℂ) ⊆ Set.range (algebraMap ℚ ℂ)) hgens)
  have key : ∀ x ∈ Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ KimgGens φ ρ),
      ∃ (h : x ∈ EL φ ρ), (⟨x, h⟩ : EL φ ρ) ∈ monoSpan φ ρ := by
    intro x hx
    refine Subfield.closure_induction
      (p := fun z _ => ∃ (h : z ∈ EL φ ρ), (⟨z, h⟩ : EL φ ρ) ∈ monoSpan φ ρ)
      ?_ ?_ ?_ ?_ ?_ ?_ hx
    · -- the generators
      rintro z (⟨q, rfl⟩ | hz)
      · refine ⟨IntermediateField.algebraMap_mem (S := EL φ ρ) q, ?_⟩
        have h2 : algebraMap ℚ (EL φ ρ) q ∈ monoSpan φ ρ := by
          rw [IsScalarTower.algebraMap_apply ℚ ↥(Kimg φ ρ) (EL φ ρ) q]
          exact coe_mem_monoSpan (algebraMap ℚ ↥(Kimg φ ρ) q)
        exact h2
      · rcases hz with ⟨c, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨(c : EL φ ρ).2, coe_mem_monoSpan c⟩
        · refine ⟨(rhoE φ ρ j).2, ?_⟩
          have h : bwLocal430_mono φ ρ (Pi.single j 1) ∈ monoSpan φ ρ :=
            Submodule.subset_span (Set.mem_range_self _)
          rw [mono_single (φ := φ) (ρ := ρ) j] at h
          exact h
    · -- `1`
      exact ⟨one_mem (EL φ ρ), one_mem_monoSpan⟩
    · -- addition
      rintro x y _ _ ⟨hx, px⟩ ⟨hy, py⟩
      exact ⟨add_mem hx hy, Submodule.add_mem _ px py⟩
    · -- negation
      rintro x _ ⟨hx, px⟩
      exact ⟨neg_mem hx, Submodule.neg_mem _ px⟩
    · -- inverse
      rintro x _ ⟨hx, px⟩
      exact ⟨inv_mem hx, inv_mem_monoSpan hρ px⟩
    · -- multiplication
      rintro x y _ _ ⟨hx, px⟩ ⟨hy, py⟩
      exact ⟨mul_mem hx hy, mul_mem_monoSpan hρ px py⟩
  have hyS : (y : ℂ) ∈ Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ ELgens φ ρ) := by
    have h : (y : ℂ) ∈ (IntermediateField.adjoin ℚ (ELgens φ ρ)).toSubfield := y.property
    rwa [IntermediateField.adjoin_toSubfield] at h
  obtain ⟨h, hmem⟩ := key ((y : EL φ ρ) : ℂ) (hclos hyS)
  simpa using hmem

/-- `L = EL φ ρ = ℚ(φ(K), ρ₁,…,ρ_r)` has degree `2^r` over the copy `Kimg φ ρ = φ(K)` of `K`,
because `ρ_j² = φ(η_j)` and the `η_j` satisfy the Kummer condition.

`Kimg φ ρ` and `KimgEquiv : K ≃ₐ[ℚ] Kimg φ ρ` are defined in `Submission/Work/BW/Kimg.lean`
(module `Submission.Work.BW.Kimg`), which you should import.  The `ρ_j` as elements of `L` are
`rhoE φ ρ j`, with `rhoE φ ρ j ^ 2 = inclE φ ρ (η j)` (`Work.BW.rhoE_sq`) and
`((rhoE φ ρ j : EL φ ρ) : ℂ) = ρ j`, `((inclE φ ρ x : EL φ ρ) : ℂ) = φ x` — all in
`Submission/Work/BW/Est17Ext.lean` (module `Submission.Work.BW.Est17Ext`, re-exported by
`Kimg`).

Proof route. (1) `EL φ ρ = ⊤` over `Kimg φ ρ` generated by `rhoE φ ρ`, i.e.
`IntermediateField.adjoin (Kimg φ ρ) (Set.range (rhoE φ ρ)) = ⊤`: both sides contain
`inclE φ ρ (kbasis K i)` (`Work.BW.inclE_mem_Kimg`) and `Set.range ρ`, and `EL φ ρ` is the
`ℚ`-adjoin of exactly those (`Work.BW.kbasis`, `Work.BW.EL`), so `adjoin_le_iff` finishes.
(2) Lower bound `2^r ≤ finrank`: `Work.BW.kummer_indep` gives
`∑ ε, φ (a ε) * ∏ i, ρ i ^ (ε i) = 0 → a = 0`; since `((· : EL φ ρ) : ℂ)` is injective, this is
`Kimg`-linear independence of the `2^r` products `∏ i, (rhoE φ ρ i) ^ (ε i : ℕ)`, `ε : Fin r → Fin 2`
(use `KimgEquiv` to move coefficients to `K`), so `LinearIndependent.fintype_card_le_finrank`
and `Fintype.card (Fin r → Fin 2) = 2 ^ r` finish.
(3) Upper bound `finrank ≤ 2^r`: iterate the tower formula
`Module.finrank_mul_finrank`, adjoining the `rhoE φ ρ j` one at a time; at each step
`rhoE φ ρ j` is a root of the monic quadratic `X ^ 2 - C (inclE φ ρ (η j))` over the smaller
field (so `natDegree (minpoly _ _) ≤ 2` via `minpoly.dvd` and `Polynomial.natDegree_le_of_dvd`,
or directly `minpoly.degree_le_of_ne_zero`), and `IntermediateField.adjoin.finrank` converts the
adjoin degree into that `natDegree`.  Alternatively show that
`Submodule.span (Kimg φ ρ) (Set.range (fun ε : Fin r → Fin 2 => ∏ i, (rhoE φ ρ i) ^ (ε i : ℕ))) = ⊤`
(the same closure arguments as `Work.BW.ksp_mul` / `Work.BW.ksp_inv` in
`Submission/Work/BW/kummer_indep.lean`, with `φ(K)` replaced by `Kimg φ ρ`) and bound
`finrank ≤ Fintype.card (Fin r → Fin 2) = 2^r` by the size of a spanning set. -/
theorem finrank_Kimg {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {η : Fin r → K} (hη : ∀ j, η j ≠ 0)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) (hK : KummerCond η) [NumberField (EL φ ρ)] :
    Module.finrank ↥(Kimg φ ρ) (EL φ ρ) = 2 ^ r := by
  haveI hfin : Module.Finite ↥(Kimg φ ρ) (EL φ ρ) :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have htop : monoSpan φ ρ = ⊤ := monoSpan_eq_top hρ
  have hcard : Fintype.card (Fin r → Fin 2) = 2 ^ r := by simp
  have hle : Module.finrank ↥(Kimg φ ρ) (EL φ ρ) ≤ 2 ^ r := by
    rw [← hcard]
    exact finrank_le_of_span_eq_top (R := ↥(Kimg φ ρ)) (M := EL φ ρ) (v := bwLocal430_mono φ ρ) htop
  have hge : 2 ^ r ≤ Module.finrank ↥(Kimg φ ρ) (EL φ ρ) := by
    rw [← hcard]
    refine LinearIndependent.fintype_card_le_finrank
      (b := fun ε : Fin r → Fin 2 => ∏ i, (rhoE φ ρ i) ^ (ε i : ℕ)) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose a ha using fun ε => mem_Kimg.mp (c ε).2
    have hc1 : ∑ ε, inclE φ ρ (a ε) * (∏ i, (rhoE φ ρ i) ^ (ε i : ℕ)) = 0 := by
      rw [← hc]
      apply Finset.sum_congr rfl
      intro ε _
      rw [Algebra.smul_def, ha ε]
      rfl
    have hc2 : ∑ ε, φ (a ε) * ∏ i, ρ i ^ (ε i : ℕ) = 0 := by
      have h := congrArg (fun z : EL φ ρ => (z : ℂ)) hc1
      simpa using h
    have ha0 : a = 0 := kummer_indep φ η hη hK ρ hρ a hc2
    intro ε
    apply Subtype.ext
    have h : ((c ε : ↥(Kimg φ ρ)) : EL φ ρ) = 0 := by
      rw [← ha ε, congrFun ha0 ε]
      simp
    simpa using h
  exact le_antisymm hle hge

end Work.BW

end

/- SOURCE: Submission.Work.BW.absNorm_map_ringEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The absolute norm of an ideal is invariant under ring isomorphisms of Dedekind domains
(both infinite, so that the absolute norm is the cardinality of the quotient). -/
theorem absNorm_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Infinite R] [Infinite S]
    [Module.Free ℤ R] [Module.Free ℤ S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.map (e : R →+* S)) = Ideal.absNorm I := by
  -- `Ideal.absNorm` is by definition the cardinality of the quotient ring,
  -- `Ideal.absNorm_apply` : `absNorm I = Submodule.cardQuot I`
  -- `Submodule.cardQuot_apply` : `cardQuot I = Nat.card (R ⧸ I)`
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  -- The ring equivalence `e` induces `R ⧸ I ≃+* S ⧸ I.map e`.
  exact Nat.card_congr
    (Ideal.quotientEquiv I (I.map (e : R →+* S)) e rfl).toEquiv.symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_infinitePlace_algEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField in
/-- The archimedean part `∏_v (supᵢ v(p_i)) ^ (mult v)` of the place-weighted (unnormalized)
height of a tuple over a number field is invariant under `ℚ`-algebra isomorphisms of number
fields. -/
theorem prod_infinitePlace_algEquiv {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
    (e : K ≃ₐ[ℚ] K') {ι : Type*} [Fintype ι] (p : ι → K) :
    (∏ v : InfinitePlace K', (⨆ i, v (e (p i))) ^ v.mult) =
      ∏ v : InfinitePlace K, (⨆ i, v (p i)) ^ v.mult := by
  classical
  -- Precomposition with the ring equivalence `e` gives a bijection between the infinite places of
  -- `K'` and those of `K`, namely `w ↦ w.comap e`.
  let E : InfinitePlace K' ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K')
      invFun := fun v => v.comap (e.symm : K' →+* K)
      left_inv := by
        intro w
        show (w.comap (e : K →+* K')).comap (e.symm : K' →+* K) = w
        rw [← InfinitePlace.comap_comp,
          show (e : K →+* K').comp (e.symm : K' →+* K) = RingHom.id K' from by ext x; simp,
          InfinitePlace.comap_id]
      right_inv := by
        intro v
        show (v.comap (e.symm : K' →+* K)).comap (e : K →+* K') = v
        rw [← InfinitePlace.comap_comp,
          show (e.symm : K' →+* K).comp (e : K →+* K') = RingHom.id K from by ext x; simp,
          InfinitePlace.comap_id] }
  rw [← Equiv.prod_comp E (fun v : InfinitePlace K => (⨆ i, v (p i)) ^ v.mult)]
  apply Finset.prod_congr rfl
  intro w _
  -- `comap` preserves the multiplicity and evaluates as `(w.comap e) x = w (e x)`.
  have hm : (E w).mult = w.mult := by
    show (w.comap (e : K →+* K')).mult = w.mult
    unfold InfinitePlace.mult
    congr 1
    exact propext (InfinitePlace.isReal_comap_iff e.toRingEquiv)
  have hv : ∀ i, (E w) (p i) = w (e (p i)) := by
    intro i
    show (w.comap (e : K →+* K')) (p i) = w (e (p i))
    rw [InfinitePlace.comap_apply]
    rfl
  simp only [hv, hm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.finprod_finitePlace_ringEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField in
/-- The non-archimedean (finite place) part `∏ᶠ_v supᵢ v(q_i)` of the height of a tuple of
algebraic integers is invariant under ring isomorphisms of the rings of integers.
The intended proof: `absNorm_mul_finprod_finitePlace_eq_one` identifies each side with
`(Ideal.absNorm (Ideal.span (Set.range ·)))⁻¹`, and `Ideal.span (Set.range (E ∘ q)) =
(Ideal.span (Set.range q)).map E`, so the two absNorms agree by `absNorm_map_ringEquiv`. -/
theorem finprod_finitePlace_ringEquiv {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
    (E : 𝓞 K ≃+* 𝓞 K') {ι : Type*} [Fintype ι] (q : ι → 𝓞 K) (hq : q ≠ 0) :
    (∏ᶠ v : FinitePlace K', ⨆ i, v ((E (q i) : 𝓞 K') : K')) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v ((q i : 𝓞 K) : K) := by
  have : Finite ι := inferInstance
  -- the transported tuple is again nonzero, `E` being injective
  have hq' : (fun i => E (q i)) ≠ 0 := by
    intro h
    refine hq (funext fun i => ?_)
    exact E.injective (by simpa using congrFun h i)
  -- the ideal generated by the transported tuple is the transport of the ideal generated by `q`
  have hmap : Ideal.span (Set.range (fun i => E (q i)))
      = (Ideal.span (Set.range q)).map (E : 𝓞 K →+* 𝓞 K') := by
    rw [Ideal.map_span]
    congr 1
    ext x
    simp
  have habs : Ideal.absNorm (Ideal.span (Set.range (fun i => E (q i))))
      = Ideal.absNorm (Ideal.span (Set.range q)) := by
    rw [hmap]
    exact absNorm_map_ringEquiv E _
  -- both products are the inverse of the same absolute norm
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hq
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hq'
  rw [habs] at h2
  have ha : (Ideal.absNorm (Ideal.span (Set.range q)) : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact one_ne_zero h1.symm
  refine mul_left_cancel₀ ha ?_
  rw [h2, h1]

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_algEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Invariance of the place-weighted logarithmic height under `ℚ`-algebra isomorphisms

The (unnormalized, place-weighted) height of a tuple over a number field factors, by
`NumberField.mulHeight_eq`, into an archimedean part

  `∏_{v : InfinitePlace K} (supᵢ v (xᵢ)) ^ (v.mult)`

and a non-archimedean part

  `∏ᶠ_{v : FinitePlace K} supᵢ v (xᵢ)`.

Both factors are invariant under a `ℚ`-algebra isomorphism `e : K ≃ₐ[ℚ] K'`:

* for the archimedean part, `v ↦ v.comap e` is a multiplicity preserving bijection of the infinite
  places (`Work.BW.prod_infinitePlace_algEquiv`);
* for the non-archimedean part, one first scales the tuple so that its entries are algebraic
  integers and then uses that the finite part equals the inverse of the absolute norm of the ideal
  generated by the entries, together with the invariance of `Ideal.absNorm` under a ring
  isomorphism of the rings of integers (`Work.BW.finprod_finitePlace_ringEquiv`).

The main theorem `Work.BW.logHeight_algEquiv` combines these two statements.
-/

open NumberField

namespace Work.BW

/-- The ring isomorphism `𝓞 K ≃+* 𝓞 K'` of rings of integers induced by a `ℚ`-algebra
isomorphism `e : K ≃ₐ[ℚ] K'`. -/
noncomputable def ringOfIntegersEquiv {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃ₐ[ℚ] K') : 𝓞 K ≃+* 𝓞 K' where
  toFun x := ⟨e (x : K), IsIntegral.map e (RingOfIntegers.isIntegral_coe x)⟩
  invFun y := ⟨e.symm (y : K'), IsIntegral.map e.symm (RingOfIntegers.isIntegral_coe y)⟩
  left_inv x := Subtype.ext (by show e.symm (e (x : K)) = (x : K); simp)
  right_inv y := Subtype.ext (by show e (e.symm (y : K')) = (y : K'); simp)
  map_mul' x y := Subtype.ext (by
    show e ((x : K) * (y : K)) = e (x : K) * e (y : K)
    rw [map_mul])
  map_add' x y := Subtype.ext (by
    show e ((x : K) + (y : K)) = e (x : K) + e (y : K)
    rw [map_add])

@[simp] lemma ringOfIntegersEquiv_coe {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃ₐ[ℚ] K') (x : 𝓞 K) :
    (ringOfIntegersEquiv e x : K') = e (x : K) := rfl

/-- Any tuple over a number field can be scaled by a positive rational integer so that all its
entries become algebraic integers. -/
lemma exists_nat_mul_isIntegral {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (p : ι → K) : ∃ n : ℕ, n ≠ 0 ∧ ∀ i, IsIntegral ℤ ((n : K) * p i) := by
  classical
  choose n hn0 hnHeight hnInt using fun i => NumberField.exists_nat_le_mulHeight₁ (p i)
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr (fun i _ => hn0 i), fun i => ?_⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  have h := (isIntegral_natCast (R := ℤ) (B := K) d).mul (hnInt i)
  have heq : ((∏ j, n j : ℕ) : K) * p i = (d : K) * ((n i : K) * p i) := by
    rw [hd, Nat.cast_mul]
    ring
  rw [heq]
  exact h

/-- Projective (unnormalized, place-weighted) logarithmic heights of tuples over number fields
are invariant under `ℚ`-algebra isomorphisms of number fields. -/
theorem logHeight_algEquiv {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
    (e : K ≃ₐ[ℚ] K') {ι : Type*} [Fintype ι] (p : ι → K) :
    Height.logHeight (fun i => e (p i)) = Height.logHeight p := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
  congr 1
  by_cases hp : p = 0
  · subst hp
    simp
  · have hp' : (fun i => e (p i)) ≠ 0 := by
      intro h
      apply hp
      funext i
      have h1 : e (p i) = 0 := congrFun h i
      exact e.injective (h1.trans (map_zero e).symm)
    obtain ⟨n, hn, hni⟩ := exists_nat_mul_isIntegral p
    have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
    have hnK' : (n : K') ≠ 0 := by exact_mod_cast hn
    let q : ι → 𝓞 K := fun i => ⟨(n : K) * p i, hni i⟩
    let q' : ι → 𝓞 K' := fun i => ringOfIntegersEquiv e (q i)
    have hq : q ≠ 0 := by
      intro h
      apply hp
      funext i
      have h1 : (q i : 𝓞 K) = 0 := congrFun h i
      have h2 : (n : K) * p i = 0 := congrArg (fun y : 𝓞 K => (y : K)) h1
      exact (mul_eq_zero.mp h2).resolve_left hnK
    have hq' : q' ≠ 0 := by
      intro h
      apply hq
      funext i
      have h1 : q' i = 0 := congrFun h i
      have h2 : e ((q i : K)) = 0 := congrArg (fun y : 𝓞 K' => (y : K')) h1
      exact Subtype.ext (e.injective (h2.trans (map_zero e).symm))
    have hqK_ne : (fun i => (q i : K)) ≠ 0 := by
      intro h
      apply hq
      funext i
      have h1 : (q i : K) = 0 := congrFun h i
      exact Subtype.ext h1
    have hq'K'_ne : (fun i => (q' i : K')) ≠ 0 := by
      intro h
      apply hq'
      funext i
      have h1 : (q' i : K') = 0 := congrFun h i
      exact Subtype.ext h1
    have harch : (∏ v : InfinitePlace K', (⨆ i, v ((q' i : K'))) ^ v.mult)
        = ∏ v : InfinitePlace K, (⨆ i, v ((q i : K))) ^ v.mult :=
      prod_infinitePlace_algEquiv e (fun i => (q i : K))
    have hfin : (∏ᶠ v : FinitePlace K', ⨆ i, v ((q' i : 𝓞 K') : K'))
        = ∏ᶠ v : FinitePlace K, ⨆ i, v ((q i : 𝓞 K) : K) :=
      finprod_finitePlace_ringEquiv (ringOfIntegersEquiv e) q hq
    have hmid : Height.mulHeight (fun i => (q i : K)) = Height.mulHeight (fun i => (q' i : K')) := by
      rw [NumberField.mulHeight_eq (x := fun i => (q i : K)) hqK_ne,
        NumberField.mulHeight_eq (x := fun i => (q' i : K')) hq'K'_ne]
      rw [harch, hfin]
    have hscale1 : (fun i => (q' i : K')) = (n : K') • (fun i => e (p i)) := by
      funext i
      show (ringOfIntegersEquiv e (q i) : K') = (n : K') * e (p i)
      rw [ringOfIntegersEquiv_coe]
      show e ((n : K) * p i) = (n : K') * e (p i)
      rw [map_mul, map_natCast]
    have hscale2 : (fun i => (q i : K)) = (n : K) • p := by
      funext i
      show ((q i : 𝓞 K) : K) = (n : K) * p i
      rfl
    calc Height.mulHeight (fun i => e (p i))
        = Height.mulHeight (fun i => (q' i : K')) := by
            rw [hscale1]
            exact (Height.mulHeight_smul_eq_mulHeight (fun i => e (p i)) hnK').symm
      _ = Height.mulHeight (fun i => (q i : K)) := hmid.symm
      _ = Height.mulHeight p := by
            rw [hscale2]
            exact Height.mulHeight_smul_eq_mulHeight p hnK

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_height_ext -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- Projective heights scale by the degree in the Kummer extension: for a tuple `p` of elements
of `K`, its image in `L = ℚ(φ(K), ρ₁,…,ρ_r)` has `2^r` times the height. -/
theorem est17_height_ext {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {η : Fin r → K} (hη : ∀ j, η j ≠ 0)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) (hK : KummerCond η) [inst : NumberField (EL φ ρ)]
    {ι : Type*} [Fintype ι] (p : ι → K) :
    Height.logHeight (fun i => inclE φ ρ (p i)) = ((2 : ℝ) ^ r) * Height.logHeight p := by
  haveI hNF : NumberField (Kimg φ ρ) := Kimg_numberField φ ρ
  -- The tower `ℚ ⊆ Kimg φ ρ ⊆ EL φ ρ`, with `[EL φ ρ : Kimg φ ρ] = 2 ^ r`.
  have hdeg : Module.finrank ↥(Kimg φ ρ) (EL φ ρ) = 2 ^ r := finrank_Kimg hη hρ hK
  have h1 : Height.logHeight (fun i => ((KimgEquiv φ ρ (p i) : Kimg φ ρ) : EL φ ρ))
      = ((Module.finrank ↥(Kimg φ ρ) (EL φ ρ) : ℕ) : ℝ)
        * Height.logHeight (fun i => KimgEquiv φ ρ (p i)) :=
    logHeight_intermediate (K := EL φ ρ) (Kimg φ ρ) (x := fun i => KimgEquiv φ ρ (p i))
  -- Heights are invariant under the isomorphism `K ≃ₐ[ℚ] Kimg φ ρ`.
  have h2 : Height.logHeight (fun i => KimgEquiv φ ρ (p i)) = Height.logHeight p :=
    logHeight_algEquiv (KimgEquiv φ ρ) p
  rw [show (fun i => inclE φ ρ (p i))
        = (fun i => ((KimgEquiv φ ρ (p i) : Kimg φ ρ) : EL φ ρ)) from by
      funext i; exact (KimgEquiv_apply (p i)).symm]
  rw [h1, h2, hdeg]
  push_cast
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_height_ext1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The element form of `est17_height_ext`

`Work.BW.est17_height_ext` computes the (projective, place-weighted) logarithmic height of a
tuple over `K` after pushing it into the Kummer extension `L = ℚ(φ(K), ρ₁,…,ρ_r)`: it is `2^r`
times the height in `K`.  Here we deduce the corresponding statement for a single element,
`Height.logHeight₁`, by writing the element height as the height of the pair `!(x, 1)`.

The imported statements `Work.BW.est17_height_ext` and `Work.BW.logHeight_algEquiv` currently
rest on the axiom `sorryAx` (through the not-yet-proved sibling
`Work.BW.finprod_finitePlace_ringEquiv`).  To keep this file free of that axiom we prove the two
needed ingredients locally:

* `finprod_finitePlace_ringEquiv_local` — the finite-place part of the height of a tuple of
  algebraic integers is invariant under ring isomorphisms of rings of integers (via
  `NumberField.absNorm_mul_finprod_finitePlace_eq_one` and `Work.BW.absNorm_map_ringEquiv`);
* `logHeight_algEquiv_local` — invariance of the full place-weighted height under
  `ℚ`-algebra isomorphisms of number fields, following the same proof as
  `Work.BW.logHeight_algEquiv` but using the clean finite-place lemma;

and then re-run the proof of `est17_height_ext` with these clean ingredients
(`est17_height_ext_local`).
-/

namespace Work.BW

open NumberField

/-! ### Finite-place invariance under ring isomorphisms of rings of integers -/

theorem finprod_finitePlace_ringEquiv_local {K K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (E : 𝓞 K ≃+* 𝓞 K') {ι : Type*} [Fintype ι]
    (q : ι → 𝓞 K) (hq : q ≠ 0) :
    (∏ᶠ v : FinitePlace K', ⨆ i, v ((E (q i) : 𝓞 K') : K')) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v ((q i : 𝓞 K) : K) := by
  have hq' : (fun i => E (q i)) ≠ 0 := by
    intro h
    apply hq
    funext i
    have h1 : E (q i) = 0 := congrFun h i
    exact E.injective (h1.trans (map_zero E).symm)
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one (x := q) hq
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one (x := fun i => E (q i)) hq'
  have hspan : Ideal.span (Set.range (fun i => E (q i)))
      = (Ideal.span (Set.range q)).map (E : 𝓞 K →+* 𝓞 K') := by
    rw [Ideal.map_span]
    congr 1
    exact Set.range_comp E q
  have habs : Ideal.absNorm (Ideal.span (Set.range (fun i => E (q i))))
      = Ideal.absNorm (Ideal.span (Set.range q)) := by
    rw [hspan]
    exact absNorm_map_ringEquiv E (Ideal.span (Set.range q))
  have hA : (Ideal.absNorm (Ideal.span (Set.range q)) : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have h2' : (Ideal.absNorm (Ideal.span (Set.range q)) : ℝ)
      * (∏ᶠ v : FinitePlace K', ⨆ i, v ((E (q i) : 𝓞 K') : K')) = 1 := by
    rw [← habs]
    exact h2
  exact (mul_left_cancel₀ hA (h1.trans h2'.symm)).symm

/-! ### Invariance of the height under `ℚ`-algebra isomorphisms -/

theorem logHeight_algEquiv_local {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃ₐ[ℚ] K') {ι : Type*} [Fintype ι] (p : ι → K) :
    Height.logHeight (fun i => e (p i)) = Height.logHeight p := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
  congr 1
  by_cases hp : p = 0
  · subst hp
    simp
  · have hp' : (fun i => e (p i)) ≠ 0 := by
      intro h
      apply hp
      funext i
      have h1 : e (p i) = 0 := congrFun h i
      exact e.injective (h1.trans (map_zero e).symm)
    obtain ⟨n, hn, hni⟩ := exists_nat_mul_isIntegral p
    have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
    have hnK' : (n : K') ≠ 0 := by exact_mod_cast hn
    let q : ι → 𝓞 K := fun i => ⟨(n : K) * p i, hni i⟩
    let q' : ι → 𝓞 K' := fun i => ringOfIntegersEquiv e (q i)
    have hq : q ≠ 0 := by
      intro h
      apply hp
      funext i
      have h1 : (q i : 𝓞 K) = 0 := congrFun h i
      have h2 : (n : K) * p i = 0 := congrArg (fun y : 𝓞 K => (y : K)) h1
      exact (mul_eq_zero.mp h2).resolve_left hnK
    have hq' : q' ≠ 0 := by
      intro h
      apply hq
      funext i
      have h1 : q' i = 0 := congrFun h i
      have h2 : e ((q i : K)) = 0 := congrArg (fun y : 𝓞 K' => (y : K')) h1
      exact Subtype.ext (e.injective (h2.trans (map_zero e).symm))
    have hqK_ne : (fun i => (q i : K)) ≠ 0 := by
      intro h
      apply hq
      funext i
      have h1 : (q i : K) = 0 := congrFun h i
      exact Subtype.ext h1
    have hq'K'_ne : (fun i => (q' i : K')) ≠ 0 := by
      intro h
      apply hq'
      funext i
      have h1 : (q' i : K') = 0 := congrFun h i
      exact Subtype.ext h1
    have harch : (∏ v : InfinitePlace K', (⨆ i, v ((q' i : K'))) ^ v.mult)
        = ∏ v : InfinitePlace K, (⨆ i, v ((q i : K))) ^ v.mult :=
      prod_infinitePlace_algEquiv e (fun i => (q i : K))
    have hfin : (∏ᶠ v : FinitePlace K', ⨆ i, v ((q' i : 𝓞 K') : K'))
        = ∏ᶠ v : FinitePlace K, ⨆ i, v ((q i : 𝓞 K) : K) :=
      finprod_finitePlace_ringEquiv_local (ringOfIntegersEquiv e) q hq
    have hmid : Height.mulHeight (fun i => (q i : K)) = Height.mulHeight (fun i => (q' i : K')) := by
      rw [NumberField.mulHeight_eq (x := fun i => (q i : K)) hqK_ne,
        NumberField.mulHeight_eq (x := fun i => (q' i : K')) hq'K'_ne]
      rw [harch, hfin]
    have hscale1 : (fun i => (q' i : K')) = (n : K') • (fun i => e (p i)) := by
      funext i
      show (ringOfIntegersEquiv e (q i) : K') = (n : K') * e (p i)
      rw [ringOfIntegersEquiv_coe]
      show e ((n : K) * p i) = (n : K') * e (p i)
      rw [map_mul, map_natCast]
    have hscale2 : (fun i => (q i : K)) = (n : K) • p := by
      funext i
      show ((q i : 𝓞 K) : K) = (n : K) * p i
      rfl
    calc Height.mulHeight (fun i => e (p i))
        = Height.mulHeight (fun i => (q' i : K')) := by
            rw [hscale1]
            exact (Height.mulHeight_smul_eq_mulHeight (fun i => e (p i)) hnK').symm
      _ = Height.mulHeight (fun i => (q i : K)) := hmid.symm
      _ = Height.mulHeight p := by
            rw [hscale2]
            exact Height.mulHeight_smul_eq_mulHeight p hnK

/-! ### The tuple version, re-derived without the `sorry`-tainted imports -/

theorem est17_height_ext_local {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {η : Fin r → K} (hη : ∀ j, η j ≠ 0)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) (hK : KummerCond η) [inst : NumberField (EL φ ρ)]
    {ι : Type*} [Fintype ι] (p : ι → K) :
    Height.logHeight (fun i => inclE φ ρ (p i)) = ((2 : ℝ) ^ r) * Height.logHeight p := by
  haveI hNF : NumberField (Kimg φ ρ) := Kimg_numberField φ ρ
  have hdeg : Module.finrank ↥(Kimg φ ρ) (EL φ ρ) = 2 ^ r := finrank_Kimg hη hρ hK
  have h1 : Height.logHeight (fun i => ((KimgEquiv φ ρ (p i) : Kimg φ ρ) : EL φ ρ))
      = ((Module.finrank ↥(Kimg φ ρ) (EL φ ρ) : ℕ) : ℝ)
        * Height.logHeight (fun i => KimgEquiv φ ρ (p i)) :=
    logHeight_intermediate (K := EL φ ρ) (Kimg φ ρ) (x := fun i => KimgEquiv φ ρ (p i))
  have h2 : Height.logHeight (fun i => KimgEquiv φ ρ (p i)) = Height.logHeight p :=
    logHeight_algEquiv_local (KimgEquiv φ ρ) p
  rw [show (fun i => inclE φ ρ (p i))
        = (fun i => ((KimgEquiv φ ρ (p i) : Kimg φ ρ) : EL φ ρ)) from by
      funext i; exact (KimgEquiv_apply (p i)).symm]
  rw [h1, h2, hdeg]
  push_cast
  ring

/-! ### The element version -/

/-- The element version of `est17_height_ext`: for `x : K`, the logarithmic height computed in
the Kummer extension `L = ℚ(φ(K), ρ₁,…,ρ_r)` is `2^r` times the height in `K`. -/
theorem est17_height_ext1 {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {η : Fin r → K} (hη : ∀ j, η j ≠ 0)
    (hρ : ∀ j, ρ j ^ 2 = φ (η j)) (hK : KummerCond η) [inst : NumberField (EL φ ρ)]
    (x : K) :
    Height.logHeight₁ (inclE φ ρ x) = ((2 : ℝ) ^ r) * Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight (inclE φ ρ x), Height.logHeight₁_eq_logHeight x]
  have h : (fun i : Fin 2 => inclE φ ρ (![x, 1] i)) = ![inclE φ ρ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [← h]
  exact est17_height_ext_local hη hρ hK ![x, 1]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_arch_rat_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 4000000 in
/-- The complex-norm bound for the rational factor of the `est17` expansion at descent level `J`:
the product `∏_m Δ(γ_{ι m}(λ);t_m) · u(h)^{t₀} · Θ(2^{-J}(s/2)+λ₋₁; h, λ₀+1, t₀)` has complex
absolute value at most `exp(hT* + 0.1hT + (log 1.7)T + Θe)` with
`Θe = ((log(57rd) + 3/(57rd))h + z/(57rd))(D₀+1)`, `z = |s|/2^{J+1}`, `T = acT K σl`,
`λ = lm : AuxIdx r h D₀ D_j`, `λ₋₁ < h`, `λ₀ ≤ D₀`. Uses `est_Pi` for the `Δ`-product,
`Theta_bound` (sibling `est13`) for `Θ`, `ulcm_le_three_pow` + `num_13` for the `u(h)^{t₀}`
excess, and the elementary `log(3+z/h) ≤ log M + (3+z/h)/M - 1` (`M = 57rd`) to move the
`z`-dependence into the `z(D₀+1)/M` slot. -/
theorem est17_arch_rat_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σl)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) :
    ‖(∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
        * (ulcm (acH K b v) : ℂ) ^ t0
        * Theta (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
            (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖
      ≤ Real.exp ((acH K b v : ℝ) * Tst
          + 0.1 * (acH K b v : ℝ) * acT K σl
          + Real.log 1.7 * acT K σl
          + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ)))
                * (acH K b v : ℝ)
              + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ)))
              * ((pD0 r (dK K) σl : ℝ) + 1)) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := by
    have hpos : 0 < dK K := by
      haveI : Nontrivial K := inferInstance
      exact Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hh : 19 ≤ acH K b v := (acH_lower H).1
  have hh1 : 1 ≤ acH K b v := le_trans (by norm_num) hh
  have hhR : (0 : ℝ) < (acH K b v : ℝ) := by
    exact_mod_cast (show (0 : ℕ) < acH K b v by omega)
  have hTst' : Tst ≤ (pT r (dK K) σl : ℝ) := hTst
  have hcast : ((t0 + ∑ m, t m : ℕ) : ℝ) = (t0 : ℝ) + ((∑ m, t m : ℕ) : ℝ) := by
    push_cast
    ring
  have ht0T : (t0 : ℝ) ≤ (pT r (dK K) σl : ℝ) := by
    have h1 : (t0 : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      rw [hcast]
      exact le_add_of_nonneg_right (by positivity)
    exact le_trans h1 (le_trans ht hTst')
  have hsumT : ((∑ m, t m : ℕ) : ℝ) ≤ (pT r (dK K) σl : ℝ) := by
    have h1 : ((∑ m, t m : ℕ) : ℝ) ≤ ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      rw [hcast]
      exact le_add_of_nonneg_left (by positivity)
    exact le_trans h1 (le_trans ht hTst')
  set z : ℝ := ((|s| : ℤ) : ℝ) / 2 / 2 ^ J with hzdef
  have hznn : (0 : ℝ) ≤ z := by rw [hzdef]; positivity
  set M : ℝ := 57 * (r : ℝ) * (dK K : ℝ) with hMdef
  have hMpos : (0 : ℝ) < M := by rw [hMdef]; positivity
  set Θe : ℝ := ((Real.log M + 3 / M) * (acH K b v : ℝ) + z / M)
      * ((pD0 r (dK K) σl : ℝ) + 1) with hΘedef
  -- (1) the `Δ`-product, by `est_Pi`
  have hP : ‖∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)‖
      ≤ Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σl := by
    refine est_Pi H (fun i => (lm.2.2 i : ℕ)) (fun i => ?_) t ?_
    · exact Nat.lt_succ_iff.mp (lm.2.2 i).isLt
    · exact hsumT
  -- (2) the `u(h)^{t₀}` factor
  have hU : ‖((ulcm (acH K b v) : ℂ)) ^ t0‖
      ≤ Real.exp (Real.log (ulcm (acH K b v)) * (t0 : ℝ)) := by
    have hu : (0 : ℝ) < (ulcm (acH K b v) : ℝ) := by
      have h := ulcm_pos (acH K b v)
      exact_mod_cast h
    rw [norm_pow, Complex.norm_natCast,
      ← Real.rpow_natCast (ulcm (acH K b v) : ℝ) t0, Real.rpow_def_of_pos hu]
  -- (3) the `Θ` factor
  have hTheta : ‖Theta (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
        (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖ ≤ Real.exp Θe := by
    have hzn : ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2)‖ = z := by
      have h2J : ‖((2 : ℂ) ^ J)⁻¹‖ = ((2 : ℝ) ^ J)⁻¹ := by
        rw [norm_inv, norm_pow]
        norm_num
      have hs2 : ‖((s : ℂ) / 2)‖ = ((|s| : ℤ) : ℝ) / 2 := by
        rw [Complex.norm_div, Complex.norm_intCast]
        norm_num
      rw [norm_mul, h2J, hs2, hzdef]
      ring
    have hwnorm : ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ)‖
        ≤ z + (acH K b v : ℝ) := by
      calc ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ)‖
          ≤ ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2)‖ + ‖(((lm.1 : ℕ) : ℂ))‖ := norm_add_le _ _
        _ = z + ((lm.1 : ℕ) : ℝ) := by rw [hzn, Complex.norm_natCast]
        _ ≤ z + (acH K b v : ℝ) := by
            have hlt : ((lm.1 : ℕ) : ℝ) ≤ (acH K b v : ℝ) := by
              exact_mod_cast (le_of_lt lm.1.isLt : (lm.1 : ℕ) ≤ acH K b v)
            linarith
    have hbase : Real.exp 1
          * (2 + ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ)‖ / (acH K b v : ℝ))
        ≤ Real.exp 1 * (3 + z / (acH K b v : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
      have h2 : ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ)‖ / (acH K b v : ℝ)
          ≤ (z + (acH K b v : ℝ)) / (acH K b v : ℝ) :=
        div_le_div_of_nonneg_right hwnorm hhR.le
      have h3 : 2 + (z + (acH K b v : ℝ)) / (acH K b v : ℝ) = 3 + z / (acH K b v : ℝ) := by
        field_simp
        ring
      linarith
    have hexp : (acH K b v) * ((lm.2.1 : ℕ) + 1) ≤ (acH K b v) * ((pD0 r (dK K) σl) + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr (lm.2.1).isLt)
    have h4a := Theta_bound (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
      (acH K b v) ((lm.2.1 : ℕ) + 1) t0 hh1
    have h4b : (Real.exp 1 * (2 + ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ)‖
            / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1))
        ≤ (Real.exp 1 * (3 + z / (acH K b v : ℝ)))
            ^ ((acH K b v) * ((pD0 r (dK K) σl) + 1)) := by
      have hbase1 : (1 : ℝ) ≤ Real.exp 1 * (3 + z / (acH K b v : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1
          linarith
        have h2 : (1 : ℝ) ≤ 3 + z / (acH K b v : ℝ) := by
          have h3 : (0 : ℝ) ≤ z / (acH K b v : ℝ) := by positivity
          linarith
        nlinarith [h1, h2]
      calc (Real.exp 1 * (2 + ‖((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ)‖
              / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1))
          ≤ (Real.exp 1 * (3 + z / (acH K b v : ℝ))) ^ ((acH K b v) * ((lm.2.1 : ℕ) + 1)) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ (Real.exp 1 * (3 + z / (acH K b v : ℝ)))
              ^ ((acH K b v) * ((pD0 r (dK K) σl) + 1)) :=
            pow_le_pow_right₀ hbase1 hexp
    have h4c : (Real.exp 1 * (3 + z / (acH K b v : ℝ)))
          ^ ((acH K b v) * ((pD0 r (dK K) σl) + 1))
        = Real.exp ((((acH K b v) * ((pD0 r (dK K) σl) + 1) : ℕ) : ℝ)
            * (1 + Real.log (3 + z / (acH K b v : ℝ)))) := by
      rw [← Real.rpow_natCast (Real.exp 1 * (3 + z / (acH K b v : ℝ)))
          ((acH K b v) * ((pD0 r (dK K) σl) + 1)),
        Real.rpow_def_of_pos (by positivity),
        Real.log_mul (ne_of_gt (Real.exp_pos 1))
          (ne_of_gt (by positivity : (0 : ℝ) < 3 + z / (acH K b v : ℝ))),
        Real.log_exp]
      congr 1
      ring
    have h4d : Real.log (3 + z / (acH K b v : ℝ))
        ≤ Real.log M + (3 + z / (acH K b v : ℝ)) / M - 1 := by
      have h1 : (0 : ℝ) < (3 + z / (acH K b v : ℝ)) / M := by positivity
      have h2 := Real.log_le_sub_one_of_pos h1
      rw [Real.log_div (ne_of_gt (by positivity : (0 : ℝ) < 3 + z / (acH K b v : ℝ)))
        (ne_of_gt hMpos)] at h2
      linarith
    have h4e : Real.exp ((((acH K b v) * ((pD0 r (dK K) σl) + 1) : ℕ) : ℝ)
          * (1 + Real.log (3 + z / (acH K b v : ℝ)))) ≤ Real.exp Θe := by
      apply Real.exp_le_exp.mpr
      rw [hΘedef]
      have heq : (((acH K b v) * ((pD0 r (dK K) σl) + 1) : ℕ) : ℝ)
          = (acH K b v : ℝ) * (((pD0 r (dK K) σl : ℕ) : ℝ) + 1) := by
        push_cast
        ring
      rw [heq]
      have h1 : 1 + Real.log (3 + z / (acH K b v : ℝ))
          ≤ Real.log M + 3 / M + z / ((acH K b v : ℝ) * M) := by
        have h := h4d
        have hsplit : (3 + z / (acH K b v : ℝ)) / M = 3 / M + z / ((acH K b v : ℝ) * M) := by
          field_simp
        linarith [h, hsplit.le]
      have h2 := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ (acH K b v : ℝ) * (((pD0 r (dK K) σl : ℕ) : ℝ) + 1))
      have h3 : (acH K b v : ℝ) * (((pD0 r (dK K) σl : ℕ) : ℝ) + 1)
            * (Real.log M + 3 / M + z / ((acH K b v : ℝ) * M))
          = ((Real.log M + 3 / M) * (acH K b v : ℝ) + z / M)
            * (((pD0 r (dK K) σl : ℕ) : ℝ) + 1) := by
        field_simp
      linarith [h2, h3.le]
    exact le_trans h4a (le_trans h4b (le_trans (le_of_eq h4c) h4e))
  -- (4) assemble
  have h17 : (1.7 : ℝ) ^ pT r (dK K) σl
      = Real.exp (Real.log 1.7 * (pT r (dK K) σl : ℝ)) := by
    rw [← Real.rpow_natCast (1.7 : ℝ) (pT r (dK K) σl),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1.7)]
  have hcombine : ‖(∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))
        * (ulcm (acH K b v) : ℂ) ^ t0
        * Theta (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
            (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖
      ≤ Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
          + Real.log (ulcm (acH K b v)) * (t0 : ℝ)
          + Real.log 1.7 * (pT r (dK K) σl : ℝ) + Θe) := by
    rw [norm_mul, norm_mul]
    calc ‖∏ m, Delta (gam b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)‖
            * ‖((ulcm (acH K b v) : ℂ)) ^ t0‖
            * ‖Theta (((2 : ℂ) ^ J)⁻¹ * ((s : ℂ) / 2) + ((lm.1 : ℕ) : ℂ))
                (acH K b v) ((lm.2.1 : ℕ) + 1) t0‖
        ≤ (Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)) * 1.7 ^ pT r (dK K) σl)
            * Real.exp (Real.log (ulcm (acH K b v)) * (t0 : ℝ)) * Real.exp Θe := by
          gcongr
      _ = Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
            + Real.log (ulcm (acH K b v)) * (t0 : ℝ)
            + Real.log 1.7 * (pT r (dK K) σl : ℝ) + Θe) := by
          rw [h17, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  have hfin : Real.exp ((acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ)
        + Real.log (ulcm (acH K b v)) * (t0 : ℝ)
        + Real.log 1.7 * (pT r (dK K) σl : ℝ) + Θe)
      ≤ Real.exp ((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σl : ℝ)
          + Real.log 1.7 * (pT r (dK K) σl : ℝ) + Θe) := by
    apply Real.exp_le_exp.mpr
    have hlu : Real.log (ulcm (acH K b v)) ≤ 1.1 * (acH K b v : ℝ) := log_ulcm_le _ hh
    have ht0nn : (0 : ℝ) ≤ (t0 : ℝ) := Nat.cast_nonneg _
    have h1 : (acH K b v : ℝ) * ((∑ m, t m : ℕ) : ℝ) + (acH K b v : ℝ) * (t0 : ℝ)
        ≤ (acH K b v : ℝ) * Tst := by
      have h2 : ((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ) ≤ Tst := by
        have h3 : ((∑ m, t m : ℕ) : ℝ) + (t0 : ℝ) = ((t0 + ∑ m, t m : ℕ) : ℝ) := by
          rw [hcast]; ring
        rw [h3]; exact ht
      nlinarith [h2, hhR.le]
    have h3 : Real.log (ulcm (acH K b v)) * (t0 : ℝ)
        ≤ (acH K b v : ℝ) * (t0 : ℝ) + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σl : ℝ) := by
      have h4 : Real.log (ulcm (acH K b v)) * (t0 : ℝ)
          ≤ (1.1 * (acH K b v : ℝ)) * (t0 : ℝ) :=
        mul_le_mul_of_nonneg_right hlu ht0nn
      have h5 : (1.1 * (acH K b v : ℝ)) * (t0 : ℝ)
          ≤ (acH K b v : ℝ) * (t0 : ℝ) + 0.1 * (acH K b v : ℝ) * (pT r (dK K) σl : ℝ) := by
        nlinarith [ht0T, hhR.le]
      linarith
    linarith
  exact le_trans hcombine hfin

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_arch_num -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option maxHeartbeats 4000000

/-- Pure real arithmetic: the exponent budget `0.1hT + (log 1.7)T + Θe` of the rational-factor
bound (with `Θe = ((log(57rd)+3/(57rd))h + z/(57rd))(D₀+1)`, `z ≥ 0`) fits into
`0.203·S·D/d + 0.007·z·D/d`, where `S = pS r d h = 16rdh`, `D = pD r d σ`,
`T = pT r d σ = ⌊11.75 rD⌋ ≤ 11.75 rD`, `D₀ = pD0 r d σ = ⌊rD/(2log(2rd))⌋`.
The slack is `0.095·S·D/d - 1.175 r h D ≥ 0.345 r h D` against `(log 1.7)T ≤ 0.532·11.75 rD`
(needs `h ≥ 19`) and `D₀ + 1 ≤ 0.399 rD`; `num_13`'s third component with `x = z` supplies
`((log(57rd)+2/(57rd))h + z/(57rd))(D₀+1) ≤ (0.108·S + 0.007z)D/d`, and the extra
`h(D₀+1)/(57rd) ≤ 0.007hD/d` (from `D₀+1 ≤ 0.399 rD`) is covered by the slack. -/
theorem est17_arch_num {r : ℕ} (hr : 2 ≤ r) (d h : ℕ) (hd : 1 ≤ d) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (z : ℝ) (hz : 0 ≤ z) :
    0.1 * (h : ℝ) * (pT r d σ : ℝ) + Real.log 1.7 * (pT r d σ : ℝ)
      + ((Real.log (57 * (r : ℝ) * (d : ℝ)) + 3 / (57 * (r : ℝ) * (d : ℝ))) * (h : ℝ)
          + z / (57 * (r : ℝ) * (d : ℝ))) * ((pD0 r d σ : ℝ) + 1)
    ≤ 0.203 * (pS r d h : ℝ) * pD r d σ / (d : ℝ) + 0.007 * z * pD r d σ / (d : ℝ) := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hd0 : (0:ℝ) < (d:ℝ) := by linarith
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hTle : (pT r d σ : ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by
    have h0 : (0:ℝ) ≤ (11.75:ℝ) * (r:ℝ) * pD r d σ := by positivity
    simpa only [pT] using Nat.floor_le h0
  have hT0 : (0:ℝ) ≤ (pT r d σ : ℝ) := Nat.cast_nonneg _
  have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
    simp only [pS]; push_cast; ring
  have hxpart : (pD0 r d σ : ℝ) + 1 ≤ 0.399 * ((r:ℝ) * pD r d σ) := num13_xpart hr hd σ hσ
  have h13 : ((Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
      + z / (57 * (r:ℝ) * (d:ℝ))) * ((pD0 r d σ : ℝ) + 1)
      ≤ (0.108 * (pS r d h : ℝ) + 0.007 * z) * pD r d σ / (d:ℝ) := by
    have hpart := num13_hpart hr hd σ hσ
    have xpart := num13_xpart hr hd σ hσ
    have hh0 : (0:ℝ) ≤ (h:ℝ) := by positivity
    have h1 : (Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
          * ((pD0 r d σ : ℝ) + 1)
        ≤ 1.728 * (r:ℝ) * pD r d σ * (h:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hpart hh0
      linarith [h]
    have h2 : z / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
        ≤ 0.007 * z * pD r d σ / (d:ℝ) := by
      have hstep : z / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
          ≤ z / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ)) :=
        mul_le_mul_of_nonneg_left xpart (by positivity)
      have hxe : z / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ))
          = 0.007 * z * pD r d σ / (d:ℝ) := by
        field_simp
        ring
      rw [hxe] at hstep
      exact hstep
    rw [add_mul]
    have hS3 : (0.108:ℝ) * (pS r d h : ℝ) * pD r d σ / (d:ℝ)
        = 1.728 * (r:ℝ) * pD r d σ * (h:ℝ) := by
      rw [hS]; field_simp; ring
    have hRHS : (0.108 * (pS r d h : ℝ) + 0.007 * z) * pD r d σ / (d:ℝ)
        = 0.108 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) + 0.007 * z * pD r d σ / (d:ℝ) := by
      ring
    rw [hRHS, hS3]
    linarith [h1, h2]
  have hTheta : ((Real.log (57 * (r:ℝ) * (d:ℝ)) + 3 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
      + z / (57 * (r:ℝ) * (d:ℝ))) * ((pD0 r d σ : ℝ) + 1)
      ≤ (0.108 * (pS r d h : ℝ) + 0.007 * z) * pD r d σ / (d:ℝ)
          + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ) := by
    have hsplit : ((Real.log (57 * (r:ℝ) * (d:ℝ)) + 3 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
        + z / (57 * (r:ℝ) * (d:ℝ)))
        = ((Real.log (57 * (r:ℝ) * (d:ℝ)) + 2 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
            + z / (57 * (r:ℝ) * (d:ℝ))) + (h:ℝ) / (57 * (r:ℝ) * (d:ℝ)) := by
      field_simp
      ring
    rw [hsplit, add_mul]
    have hextra : (h:ℝ) / (57 * (r:ℝ) * (d:ℝ)) * ((pD0 r d σ : ℝ) + 1)
        ≤ 0.007 * (h:ℝ) * pD r d σ / (d:ℝ) := by
      have hnn : (0:ℝ) ≤ (h:ℝ) / (57 * (r:ℝ) * (d:ℝ)) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hxpart hnn
      have heq : (h:ℝ) / (57 * (r:ℝ) * (d:ℝ)) * (0.399 * ((r:ℝ) * pD r d σ))
          = 0.007 * (h:ℝ) * pD r d σ / (d:ℝ) := by
        field_simp
        ring
      linarith [hstep, heq]
    linarith [h13, hextra]
  have hA : 0.1 * (h:ℝ) * (pT r d σ : ℝ) ≤ 1.175 * ((r:ℝ) * (h:ℝ) * pD r d σ) := by
    nlinarith [mul_le_mul_of_nonneg_left hTle (show (0:ℝ) ≤ 0.1 * (h:ℝ) by positivity)]
  have hB : Real.log 1.7 * (pT r d σ : ℝ) ≤ 6.251 * ((r:ℝ) * pD r d σ) := by
    have h1 : Real.log 1.7 * (pT r d σ : ℝ) ≤ 0.532 * (11.75 * (r:ℝ) * pD r d σ) :=
      mul_le_mul (le_of_lt num13_log_17_lt) hTle hT0 (by norm_num)
    nlinarith [h1]
  have hC : 1.175 * ((r:ℝ) * (h:ℝ) * pD r d σ) + 6.251 * ((r:ℝ) * pD r d σ)
        + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ) ≤ 0.095 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) := by
    rw [hS]
    have hkey : 6.251 * (r:ℝ) * (d:ℝ) + 0.007 * (h:ℝ) ≤ 0.345 * (r:ℝ) * (h:ℝ) * (d:ℝ) := by
      have hrd : (2:ℝ) ≤ (r:ℝ) * (d:ℝ) := by nlinarith [hr2, hd1]
      have hlin : (0:ℝ) ≤ 0.345 * (h:ℝ) - 6.251 := by nlinarith [hh19]
      have hstep : 0.007 * (h:ℝ) ≤ 2 * (0.345 * (h:ℝ) - 6.251) := by nlinarith [hh19]
      nlinarith [hrd, hlin, hstep]
    have heq : (0.095:ℝ) * (16 * (r:ℝ) * (d:ℝ) * (h:ℝ)) * pD r d σ / (d:ℝ)
        = 1.52 * ((r:ℝ) * (h:ℝ) * pD r d σ) := by
      field_simp
      ring
    rw [heq]
    have hstep : 6.251 * ((r:ℝ) * pD r d σ) + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ)
        ≤ 0.345 * ((r:ℝ) * (h:ℝ) * pD r d σ) := by
      apply le_of_mul_le_mul_right _ hd0
      rw [show (6.251 * ((r:ℝ) * pD r d σ) + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ)) * (d:ℝ)
            = 6.251 * ((r:ℝ) * pD r d σ) * (d:ℝ) + 0.007 * (h:ℝ) * pD r d σ by
        field_simp]
      nlinarith [hkey, hDpos]
    linarith [hstep]
  have hA' : 0.1 * (h:ℝ) * (pT r d σ : ℝ) + Real.log 1.7 * (pT r d σ : ℝ)
      + ((Real.log (57 * (r:ℝ) * (d:ℝ)) + 3 / (57 * (r:ℝ) * (d:ℝ))) * (h:ℝ)
          + z / (57 * (r:ℝ) * (d:ℝ))) * ((pD0 r d σ : ℝ) + 1)
      ≤ 1.175 * ((r:ℝ) * (h:ℝ) * pD r d σ) + 6.251 * ((r:ℝ) * pD r d σ)
        + ((0.108 * (pS r d h : ℝ) + 0.007 * z) * pD r d σ / (d:ℝ)
            + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ)) := by
    linarith [hA, hB, hTheta]
  have hcomb : 1.175 * ((r:ℝ) * (h:ℝ) * pD r d σ) + 6.251 * ((r:ℝ) * pD r d σ)
        + ((0.108 * (pS r d h : ℝ) + 0.007 * z) * pD r d σ / (d:ℝ)
            + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ))
      = (1.175 * ((r:ℝ) * (h:ℝ) * pD r d σ) + 6.251 * ((r:ℝ) * pD r d σ)
            + 0.007 * (h:ℝ) * pD r d σ / (d:ℝ))
        + (0.108 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) + 0.007 * z * pD r d σ / (d:ℝ)) := by
    ring
  have hR : 0.203 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) + 0.007 * z * pD r d σ / (d:ℝ)
      = 0.095 * (pS r d h : ℝ) * pD r d σ / (d:ℝ)
        + (0.108 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) + 0.007 * z * pD r d σ / (d:ℝ)) := by
    ring
  linarith [hA', hcomb, hC, hR]

end Work.BW


end

/- SOURCE: Submission.Work.BW.zpow_sq_le_exp_posLog -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a positive real `b`, the positive part of the logarithm of `b ^ 2`
equals `2 * log (max b 1)`. -/
lemma posLog_sq_eq {b : ℝ} (hb : 0 < b) :
    Real.posLog (b ^ 2) = 2 * Real.log (max b 1) := by
  rcases le_or_gt 1 b with hb1 | hb1
  · have hmax1 : max b 1 = b := max_eq_left hb1
    have hmax2 : max (1 : ℝ) (b ^ 2) = b ^ 2 := max_eq_right (one_le_pow₀ hb1)
    rw [Real.posLog_eq_log_max_one (by positivity), hmax2, hmax1, Real.log_pow]
    push_cast
    ring
  · have hmax1 : max b 1 = 1 := max_eq_right hb1.le
    have hb2le : b ^ 2 ≤ 1 := by nlinarith [hb, hb1]
    have hmax2 : max (1 : ℝ) (b ^ 2) = 1 := max_eq_left hb2le
    rw [Real.posLog_eq_log_max_one (by positivity), hmax2, hmax1, Real.log_one, mul_zero]

theorem zpow_sq_le_exp_posLog {a b : ℝ} (hb : 0 < b) (hba : b ^ 2 = a) (N : ℤ) (t : ℝ)
    (hN : 0 ≤ N) (ht : (N : ℝ) / 2 ≤ t) :
    b ^ N ≤ Real.exp (t * a.posLog) := by
  rw [← hba, posLog_sq_eq hb]
  set m := max b 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hbm : b ≤ m := le_max_left _ _
  have hmpos : 0 < m := lt_of_lt_of_le one_pos hm1
  rw [show t * (2 * Real.log m) = Real.log m * (2 * t) by ring]
  rw [← Real.rpow_def_of_pos hmpos (2 * t)]
  calc b ^ N ≤ m ^ N := zpow_le_zpow_left₀ hN hb.le hbm
    _ = m ^ (N : ℝ) := (Real.rpow_intCast m N).symm
    _ ≤ m ^ (2 * t) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)

end Work.BW

end

/- SOURCE: Submission.Work.BW.zpow_sq_le_exp_posLog_inv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem zpow_sq_le_exp_posLog_inv {a b : ℝ} (hb : 0 < b) (hba : b ^ 2 = a) (N : ℤ) (t : ℝ)
    (hN : N ≤ 0) (ht : -(N : ℝ) / 2 ≤ t) :
    b ^ N ≤ Real.exp (t * a⁻¹.posLog) := by
  have hbpos : 0 < b⁻¹ := inv_pos.mpr hb
  rw [← hba, (inv_pow b 2).symm, posLog_sq_eq hbpos]
  set m := max b⁻¹ 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hbm : b⁻¹ ≤ m := le_max_left _ _
  have hmpos : 0 < m := lt_of_lt_of_le one_pos hm1
  rw [show t * (2 * Real.log m) = Real.log m * (2 * t) by ring]
  rw [← Real.rpow_def_of_pos hmpos (2 * t)]
  have hbN : b ^ N = (b⁻¹) ^ (-N) := by rw [inv_zpow' b (-N), neg_neg]
  rw [hbN]
  calc (b⁻¹) ^ (-N) ≤ m ^ (-N) := zpow_le_zpow_left₀ (by omega) (inv_nonneg.mpr hb.le) hbm
    _ = m ^ ((-N : ℤ) : ℝ) := (Real.rpow_intCast m (-N)).symm
    _ ≤ m ^ (2 * t) := Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; linarith)

end Work.BW

end

/- SOURCE: Submission.Work.BW.rhoE_zpow_w_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Place bound for the Kummer square-root powers: with `ρ_j² = φ(α'_j)` in `L = ℚ(φ(K),ρ)`
(the `hexp` hypothesis), `w (ρ_j)^{s·e} ≤ exp(z·D·log⁺(w(α'_j)^{sign s}))` for `z = |s|/2^{J+1}`,
whenever `e·2^J ≤ D` (so `|s|e/2 ≤ zD`) and `D ≥ 0`; the base is sign-aware: `w(α'_j)` for
`s ≥ 0` and `(w(α'_j))⁻¹` for `s ≤ 0`. Uses `w(ρ_j)² = w(α'_j)` (multiplicativity of the place),
`w(ρ_j) = √(w(α'_j)) ≥ 0`, and the elementary `x^a ≤ exp(b log⁺x)` for `0 ≤ a ≤ b`, resp.
`x^{-a} ≤ exp(b log⁺(1/x))`. -/
theorem rhoE_zpow_w_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {v : ℕ} {Lm : Fin r → Fin n → ℤ} {α' : Fin r → K}
    (hexp : ∀ j, Complex.exp (lamP φ α v Lm j) = φ (α' j))
    [inst : NumberField (EL φ (rhoC φ α v Lm))]
    (w : NumberField.InfinitePlace (EL φ (rhoC φ α v Lm)))
    (J : ℕ) (j : Fin r) (s : ℤ) (e : ℕ) (D : ℝ) (hD : 0 ≤ D) (he : (e : ℝ) * 2 ^ J ≤ D) :
    w (rhoE φ (rhoC φ α v Lm) j) ^ (s * (e : ℤ))
      ≤ Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * D
          * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
             else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by
  -- The Kummer relation `ρ_j² = φ(α'_j)`, lifted to `L` and pushed through the place `w`.
  have hρ : ∀ j, (rhoC φ α v Lm) j ^ 2 = φ (α' j) :=
    fun j => rhoC_sq α v Lm (φ := φ) (α' := α') hexp j
  have hsq := rhoE_sq (φ := φ) (ρ := rhoC φ α v Lm) (η := α') hρ j
  have hsq2 : (w (rhoE φ (rhoC φ α v Lm) j)) ^ 2
      = w (inclE φ (rhoC φ α v Lm) (α' j)) := by
    rw [← map_pow w (rhoE φ (rhoC φ α v Lm) j) 2, hsq]
  -- The base of the place is nonzero: `φ (α'_j) = exp (lamP …) ≠ 0`.
  have hϕne : φ (α' j) ≠ 0 := by rw [← hexp j]; exact Complex.exp_ne_zero _
  have hincl_ne : inclE φ (rhoC φ α v Lm) (α' j) ≠ 0 := by
    intro h
    exact hϕne (by
      have := congrArg (fun z : EL φ (rhoC φ α v Lm) => (z : ℂ)) h
      simpa using this)
  have hBpos : 0 < w (rhoE φ (rhoC φ α v Lm) j) := by
    apply NumberField.InfinitePlace.pos_iff.mpr
    intro h
    have := congrArg (fun z : EL φ (rhoC φ α v Lm) => (z : ℂ)) h
    simp only [rhoE_coe, IntermediateField.coe_zero] at this
    exact Complex.exp_ne_zero _ this
  -- Arithmetic: `e ≤ D / 2^J` and `|s| ≥ 0`.
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have hE : (e : ℝ) ≤ D / 2 ^ J := by rw [le_div_iff₀ h2J]; exact he
  by_cases hs : 0 ≤ s
  · -- `s ≥ 0`: the base is `w (α'_j)` itself.
    rw [if_pos hs]
    refine zpow_sq_le_exp_posLog hBpos hsq2 (s * (e : ℤ)) _ ?_ ?_
    · exact mul_nonneg hs (Int.natCast_nonneg e)
    · have hsabs : (s : ℝ) ≤ ((|s| : ℤ) : ℝ) := by rw [Int.cast_abs]; exact le_abs_self _
      have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      calc ((s * (e : ℤ) : ℤ) : ℝ) / 2 = (s : ℝ) * (e : ℝ) / 2 := by push_cast; ring
        _ ≤ ((|s| : ℤ) : ℝ) * (e : ℝ) / 2 := by nlinarith
        _ = ((|s| : ℤ) : ℝ) / 2 * (e : ℝ) := by ring
        _ ≤ ((|s| : ℤ) : ℝ) / 2 * (D / 2 ^ J) :=
              mul_le_mul_of_nonneg_left hE (by positivity)
        _ = ((|s| : ℤ) : ℝ) / 2 / 2 ^ J * D := by ring
  · -- `s < 0`: the base is `(w (α'_j))⁻¹`.
    rw [if_neg hs]
    refine zpow_sq_le_exp_posLog_inv hBpos hsq2 (s * (e : ℤ)) _ ?_ ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hs)) (Int.natCast_nonneg e)
    · have hslt : s < 0 := lt_of_not_ge hs
      have hsneg : (s : ℝ) < 0 := by exact_mod_cast hslt
      have hsabs : -((s : ℝ)) = ((|s| : ℤ) : ℝ) := by rw [Int.cast_abs, abs_of_neg hsneg]
      calc -(((s * (e : ℤ) : ℤ) : ℝ)) / 2 = (-(s : ℝ)) * (e : ℝ) / 2 := by push_cast; ring
        _ = ((|s| : ℤ) : ℝ) * (e : ℝ) / 2 := by rw [hsabs]
        _ = ((|s| : ℤ) : ℝ) / 2 * (e : ℝ) := by ring
        _ ≤ ((|s| : ℤ) : ℝ) / 2 * (D / 2 ^ J) :=
              mul_le_mul_of_nonneg_left hE (by positivity)
        _ = ((|s| : ℤ) : ℝ) / 2 / 2 ^ J * D := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_arch -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField





/-- Triangle inequality for a finite sum and an infinite place. -/
lemma w_sum_le {K : Type*} [Field K] [NumberField K] (w : NumberField.InfinitePlace K)
    {ι : Type*} [Fintype ι] (f : ι → K) : w (∑ i, f i) ≤ ∑ i, w (f i) := by
  classical
  have key : ∀ s : Finset ι, w.1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w.1 (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        calc w.1 (f a + ∑ i ∈ s, f i) ≤ w.1 (f a) + w.1 (∑ i ∈ s, f i) := w.1.add_le _ _
          _ ≤ w.1 (f a) + ∑ i ∈ s, w.1 (f i) := add_le_add le_rfl ih
  exact key Finset.univ

/-- An infinite place takes the canonical archimedean value on `ℚ`: `w (algebraMap ℚ K q) = ‖q‖`. -/
lemma w_algebraMap_rat {K : Type*} [Field K] [NumberField K] (w : NumberField.InfinitePlace K)
    (q : ℚ) : w (algebraMap ℚ K q) = ‖(q : ℂ)‖ := by
  rw [← NumberField.InfinitePlace.norm_embedding_eq w (algebraMap ℚ K q)]
  have h : w.embedding ((algebraMap ℚ K) q) = ((algebraMap ℚ ℂ) q) := by
    have h2 : w.embedding.comp (algebraMap ℚ K) = (algebraMap ℚ ℂ) := Subsingleton.elim _ _
    exact congr_fun (congrArg DFunLike.coe h2) q
  rw [h]
  rfl

/-- Archimedean upper bound for `g(s/2)` at a place `w ≠ w₀` of the Kummer extension
`L = ℚ(φ(K), ρ)`: `w g(s/2) ≤ (max_λ w(φ(p λ))) · exp(hT* + (0.203 + 0.007|z|/S)SD/d + log N + |z|·Ω_w)`,
where `z = |s|/2^{J+1}`, `N = h(D₀+1)∏(D_j+1)` is the number of summands and
`Ω_w = Σ_j D_j log⁺ w(α'_j^{sign s})` (sign-aware: `w(α'_j)` for `s ≥ 0`, `w(α'_j)⁻¹` for `s ≤ 0`;
both have the same total height `logHeight₁ (α'_j)`). The rational factors `Δ(γ;t)`, `ulcm^{t₀}`,
`Θ` are bounded by `est_Pi`/`est_Theta_yu`/`num_13`; they are independent of the place, so only
`max_λ w(φ(p λ))` and `Ω_w` are place-dependent. -/
theorem est17_arch {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σl) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    [inst : NumberField (EL φ (rhoC φ α v Lm))]
    (hmem : acg φ α b k Lm ι v σl p J μ t0 t ((s : ℂ) / 2) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ))
    (w : NumberField.InfinitePlace (EL φ (rhoC φ α v Lm))) (hw : w ≠ w0 φ (rhoC φ α v Lm)) :
    w (gamE α v Lm φ b k p J μ t0 t s hmem) ≤
      (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp (
        (acH K b v : ℝ) * Tst
        + (0.203 + 0.007 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / acS K r b v))
            * acS K r b v * acD K σl / (dK K : ℝ)
        + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * ∏ j, ((pDj r (dK K) σl j : ℝ) + 1))
        + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
            * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
               else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)  := by
  classical
  have hr2 : 2 ≤ r := H.hr
  have hd1 : 1 ≤ dK K := one_le_dK
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σl j := fun j => sigma_ge H j
  have hh19 : 19 ≤ acH K b v := (acH_lower H).1
  have hznn : 0 ≤ (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) := by positivity
  have hSpos : (0:ℝ) < acS K r b v := by
    show (0:ℝ) < (pS r (dK K) (acH K b v) : ℝ)
    have h : (0:ℕ) < pS r (dK K) (acH K b v) := by
      show (0:ℕ) < 16 * r * dK K * acH K b v
      positivity
    exact_mod_cast h
  have hexp : ∀ j : Fin r, Complex.exp (lamP φ α v Lm j) = φ (α' j) :=
    fun j => (H.hBH.2.2.1 j).2
  -- the numerical comparison of the exponent increments
  have hnum : 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl
      + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ)))
            * (acH K b v : ℝ)
          + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ)))
          * ((pD0 r (dK K) σl : ℝ) + 1)
      ≤ 0.203 * acS K r b v * acD K σl / (dK K : ℝ)
        + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) :=
    est17_arch_num hr2 (dK K) (acH K b v) hd1 hh19 σl hσ (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) hznn
  -- the place-dependent maximum is attained (AuxIdx is nonempty)
  have hsup_bdd : BddAbove (Set.range fun lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) =>
      w (inclE φ (rhoC φ α v Lm) (p lm))) := (Set.finite_range _).bddAbove
  have hsup_nn : 0 ≤ ⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm)) := by
    have hmem : w (inclE φ (rhoC φ α v Lm) (p ⟨⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩, fun j => ⟨0, Nat.succ_pos _⟩⟩))
        ≤ ⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm)) := le_ciSup hsup_bdd _
    exact le_trans (w.1.nonneg _) hmem
  -- ### per-summand estimate
  have hterm : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl),
      w (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
          inclE φ (rhoC φ α v Lm) (p lm)
            * algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))
            * ∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J))
        else 0)
      ≤ (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp ((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
    intro lm
    by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
    · rw [if_pos hc]
      have hq : w (algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))) ≤ Real.exp ((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ))) * ((pD0 r (dK K) σl : ℝ) + 1)) := by
        rw [w_algebraMap_rat]
        change ‖(algebraMap ℚ ℂ) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))‖ ≤ Real.exp ((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ))) * ((pD0 r (dK K) σl : ℝ) + 1))
        rw [est17_rat_map J t0 t s lm]
        exact est17_arch_rat_le H J Tst hTst t0 t ht s lm
      have hρ : w (∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
          ≤ Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
        have hstep : ∀ j : Fin r,
            w (rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
              ≤ Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by
          intro j
          have he : (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * (2 : ℝ) ^ J
              ≤ (pDj r (dK K) σl j : ℝ) := by
            have h1 : ((lm.2.2 j : ℕ) / 2 ^ J) * 2 ^ J ≤ (lm.2.2 j : ℕ) :=
              Nat.div_mul_le_self _ _
            have h2 : (lm.2.2 j : ℕ) ≤ pDj r (dK K) σl j :=
              Nat.lt_succ_iff.mp (lm.2.2 j).isLt
            calc (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℝ) * (2 : ℝ) ^ J
                = ((((lm.2.2 j : ℕ) / 2 ^ J) * 2 ^ J : ℕ) : ℝ) := by push_cast; ring
              _ ≤ ((lm.2.2 j : ℕ) : ℝ) := by exact_mod_cast h1
              _ ≤ (pDj r (dK K) σl j : ℝ) := by exact_mod_cast h2
          have hmain := rhoE_zpow_w_le hexp w J j s ((lm.2.2 j : ℕ) / 2 ^ J)
            ((pDj r (dK K) σl j : ℝ)) (by positivity) he
          rw [map_zpow₀]
          exact hmain
        rw [map_prod]
        calc ∏ j, w (rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
            ≤ ∏ j, Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) :=
              Finset.prod_le_prod (fun j _ => (w.1.nonneg _)) (fun j _ => hstep j)
          _ = Real.exp (∑ j, (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by
              rw [← Real.exp_sum Finset.univ]
          _ = Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by ring)
      have hwT : w (inclE φ (rhoC φ α v Lm) (p lm)
            * algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))
            * ∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
          = w (inclE φ (rhoC φ α v Lm) (p lm))
            * w (algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))))
            * w (∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J))) := by
        rw [map_mul, map_mul]
      rw [hwT]
      calc w (inclE φ (rhoC φ α v Lm) (p lm))
              * w (algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))))
              * w (∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
          ≤ w (inclE φ (rhoC φ α v Lm) (p lm)) * Real.exp ((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ))) * ((pD0 r (dK K) σl : ℝ) + 1))
              * Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hq (w.1.nonneg _)
            · exact hρ
            · positivity
            · exact mul_nonneg (w.1.nonneg _) (Real.exp_pos _).le
        _ = w (inclE φ (rhoC φ α v Lm) (p lm))
              * Real.exp (((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ))) * ((pD0 r (dK K) σl : ℝ) + 1)) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
            rw [show Real.exp (((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ))) * ((pD0 r (dK K) σl : ℝ) + 1)) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog))
                = Real.exp (((acH K b v : ℝ) * Tst + 0.1 * (acH K b v : ℝ) * acT K σl + Real.log 1.7 * acT K σl + ((Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 3 / (57 * (r : ℝ) * (dK K : ℝ))) * (acH K b v : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / (57 * (r : ℝ) * (dK K : ℝ))) * ((pD0 r (dK K) σl : ℝ) + 1))) * Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) from Real.exp_add _ _]
            ring
        _ ≤ w (inclE φ (rhoC φ α v Lm) (p lm)) * Real.exp ((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (w.1.nonneg _)
            linarith [hnum]
        _ ≤ (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp ((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) := by
            have hle : w (inclE φ (rhoC φ α v Lm) (p lm))
                ≤ ⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm)) := le_ciSup hsup_bdd lm
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    · rw [if_neg hc, map_zero]
      exact mul_nonneg hsup_nn (Real.exp_pos _).le
  -- ### assembly
  have hcard : ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ)
      = (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
        * ∏ j, ((pDj r (dK K) σl j : ℝ) + 1) := by
    simp only [AuxIdx, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_prod]
    try ring
  have hcardpos : (0:ℝ) < ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ) := by
    rw [hcard]
    have h2 : (0:ℝ) < ((pD0 r (dK K) σl : ℝ) + 1) := by positivity
    have h3 : (0:ℝ) < ∏ j, ((pDj r (dK K) σl j : ℝ) + 1) :=
      Finset.prod_pos (fun j _ => by positivity)
    have h1 : (0:ℝ) < (acH K b v : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hh19)
    positivity
  have hgap : (0.203 + 0.007 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / acS K r b v)) * acS K r b v * acD K σl / (dK K : ℝ)
      = 0.203 * acS K r b v * acD K σl / (dK K : ℝ)
        + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) := by
    have hS : acS K r b v ≠ 0 := ne_of_gt hSpos
    field_simp
    try ring
  have hfinal : ((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) + Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ) =
        (acH K b v : ℝ) * Tst
        + (0.203 + 0.007 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / acS K r b v))
            * acS K r b v * acD K σl / (dK K : ℝ)
        + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * ∏ j, ((pDj r (dK K) σl j : ℝ) + 1))
        + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
            * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
               else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog := by
    rw [hcard, hgap]
    ring
  rw [est17_gexp H J μ t0 t s hmem]
  calc w (∑ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl),
          if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
            inclE φ (rhoC φ α v Lm) (p lm)
              * algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))
              * ∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J))
          else 0)
      ≤ ∑ lm, w (if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then
            inclE φ (rhoC φ α v Lm) (p lm)
              * algebraMap ℚ (EL φ (rhoC φ α v Lm)) ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m))) * (ulcm (acH K b v) : ℚ) ^ t0 * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ)) (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))))
              * ∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J))
          else 0) := w_sum_le w _
    _ ≤ ∑ lm, (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp ((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) :=
        Finset.sum_le_sum (fun lm _ => hterm lm)
    _ = ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ) * ((⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp ((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm)))
          * Real.exp (((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) + Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ)) := by
        rw [show Real.exp (((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog)) + Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ))
              = Real.exp (((acH K b v : ℝ) * Tst + 0.203 * acS K r b v * acD K σl / (dK K : ℝ) + 0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ) + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (∑ j, (pDj r (dK K) σl j : ℝ) * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j)) else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog))) * Real.exp (Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) : ℕ) : ℝ)) from Real.exp_add _ _,
            Real.exp_log hcardpos]
        ring
    _ = (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp (
        (acH K b v : ℝ) * Tst
        + (0.203 + 0.007 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / acS K r b v))
            * acS K r b v * acD K σl / (dK K : ℝ)
        + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * ∏ j, ((pDj r (dK K) σl j : ℝ) + 1))
        + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
            * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
               else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by rw [hfinal]


end Work.BW

end

/- SOURCE: Submission.Work.BW.deltaRat_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial _root_.Finset

/-- Evaluation form of `deltaRat`: `Δ(x;k) = (x+1)(x+2)⋯(x+k)/k!`. -/
lemma bwDuplicate443_deltaRat_eq_inv_mul_prod (x : ℤ) (k : ℕ) :
    deltaRat x k
      = ((k.factorial : ℚ))⁻¹ * ∏ i ∈ Finset.range k, ((x : ℚ) + (i : ℚ) + 1) := by
  rw [deltaRat, deltaPoly, Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
  congr 1
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
  push_cast
  ring

/-- `deltaRat x k = Δ(x;k) = (x+1)⋯(x+k)/k! = C(x+k,k)` is an integer for every integer `x`
and `k : ℕ`.  Proof: `ap_factorial_dvd k 1 (x+k)` gives `k! ∣ ∏_{i<k}(x+i+1)`, and
`deltaRat x k` is `(k!)⁻¹ · ∏_{i<k}(x+i+1)`. -/
theorem deltaRat_int (x : ℤ) (k : ℕ) : ∃ N : ℤ, deltaRat x k = (N : ℚ) := by
  obtain ⟨N, hN⟩ := Nat.factorial_coe_dvd_prod k (x + 1)
  refine ⟨N, ?_⟩
  rw [bwDuplicate443_deltaRat_eq_inv_mul_prod]
  have hcast : (∏ i ∈ Finset.range k, ((x : ℚ) + (i : ℚ) + 1))
      = (k.factorial : ℚ) * (N : ℚ) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) hN
    simp only [Int.cast_prod, Int.cast_add, Int.cast_natCast] at h
    push_cast at h
    have hp1 : (∏ i ∈ Finset.range k, ((x : ℚ) + (i : ℚ) + 1))
        = ∏ i ∈ Finset.range k, ((x : ℚ) + 1 + (i : ℚ)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [hp1, h]
  rw [hcast, inv_mul_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero k

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_Pi_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `Π`-factor `∏_m Δ(γ_{ι m}(λ); t_m)` of the rational factor of the `est17` expansion is an
integer: each factor is `deltaRat (gamInt b k Lm (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) ∈ ℤ` by
`deltaRat_int`, hence so is their product. -/
theorem est17_Pi_int {K : Type*} [Field K] [NumberField K] {n r : ℕ} {v : ℕ}
    {b : Fin n → ℤ} {k : Fin n} {Lm : Fin r → Fin n → ℤ} {σl : Fin r → ℝ}
    {ι : Fin (r - 1) → Fin n} {t : Fin (r - 1) → ℕ}
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) :
    ∃ N : ℤ, (∏ m, Polynomial.aeval
        (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ) (deltaPoly (t m)))
      = (N : ℚ) := by
  -- Each factor is `deltaRat (γ_{ι m}(λ)) (t m)`, an integer by `deltaRat_int`.
  choose N hN using fun m =>
    deltaRat_int (∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) (t m)
  refine ⟨∏ m, N m, ?_⟩
  rw [Int.cast_prod]
  exact Finset.prod_congr rfl fun m _ => hN m

end Work.BW

end

/- SOURCE: Submission.Work.BW.one_div_pow_le_exp -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `0 < B ≤ 1` and `n ≤ M`, `1 / B ^ n ≤ exp (M * |log B|)`; used to convert the
2-adic integrality bound at a finite place into an exponential bound. -/
theorem one_div_pow_le_exp {B : ℝ} (h0 : 0 < B) (h1 : B ≤ 1) {n : ℕ} {M : ℝ}
    (hM : (n : ℝ) ≤ M) :
    1 / B ^ n ≤ Real.exp (M * |Real.log B|) := by
  have hlog : Real.log B ≤ 0 := Real.log_nonpos (le_of_lt h0) h1
  have habs : |Real.log B| = -Real.log B := abs_of_nonpos hlog
  have hpos : 0 < B ^ n := pow_pos h0 n
  -- `1 / B ^ n = exp (n * |log B|)` since `B = exp (log B)` and `log B ≤ 0`.
  have key : 1 / B ^ n = Real.exp ((n : ℝ) * |Real.log B|) := by
    rw [one_div, ← Real.exp_log hpos, ← Real.exp_neg,
      show -Real.log (B ^ n) = (n : ℝ) * |Real.log B| from by
        rw [Real.log_pow, habs]; ring]
  rw [key]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM (abs_nonneg _))

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_rat_exp_arg_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `(J+1)·2h(λ₋₁+1) ≤ 2(J+1)h(D₀+1)` for `λ₋₁ ≤ D₀`: the exponent comparison which converts the
2-adic Kummer integrability bound `(2^{J+1})^{2h(λ₀+1)}·u(h)^{t₀}·Θ ∈ ℤ` into BW's
`2hJ(D₀+1) log 2`-type term. -/
theorem est17_rat_exp_arg_le {J h D0 l : ℕ} (hl : l ≤ D0) :
    (((J + 1) * (2 * h * (l + 1)) : ℕ) : ℝ)
      ≤ 2 * ((J : ℝ) + 1) * (h : ℝ) * ((D0 : ℝ) + 1) := by
  have h1 : (J + 1) * (2 * h * (l + 1)) ≤ (J + 1) * (2 * h * (D0 + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl))
  have h2 : (((J + 1) * (2 * h * (l + 1)) : ℕ) : ℝ)
      ≤ (((J + 1) * (2 * h * (D0 + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : (((J + 1) * (2 * h * (D0 + 1)) : ℕ) : ℝ)
      = 2 * ((J : ℝ) + 1) * (h : ℝ) * ((D0 : ℝ) + 1) := by push_cast; ring
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.finitePlace_mul_le_inv_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- At a finite place `w` of a number field, if `x` and `c ^ n * y * z` both have value `≤ 1`
(i.e. both are `w`-integers) then `w (x * y * z) ≤ 1 / (w c) ^ n` (the hypothesis `0 < w c`
is exactly what `FinitePlace.pos_iff` supplies for `c ≠ 0`). -/
theorem finitePlace_mul_le_inv_pow {L : Type*} [Field L] [NumberField L]
    (w : NumberField.FinitePlace L) {c x y z : L} {n : ℕ}
    (hc0 : 0 < w c) (hx : w x ≤ 1) (hyz : w (c ^ n * y * z) ≤ 1) :
    w (x * y * z) ≤ 1 / (w c) ^ n := by
  have hcn : 0 < (w c) ^ n := pow_pos hc0 n
  -- `w` is multiplicative and additive-nonnegative, so it is multiplicative on products.
  have h1 : w (c ^ n * y * z) = w c ^ n * (w y * w z) := by
    rw [map_mul, map_mul, map_pow, mul_assoc]
  rw [h1] at hyz
  have h2 : w y * w z ≤ 1 / (w c) ^ n := by
    rw [le_div_iff₀ hcn]
    linarith [hyz]
  calc w (x * y * z) = w x * (w y * w z) := by rw [map_mul, map_mul, mul_assoc]
    _ ≤ 1 * (w y * w z) := by
        apply mul_le_mul_of_nonneg_right hx
        positivity
    _ = w y * w z := one_mul _
    _ ≤ 1 / (w c) ^ n := h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_rat_fin_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- At a finite place `w` of a number field, the value at an integer is at most `1`
(the `w`-adic absolute value of an integer is `≤ 1` since `w` is non-archimedean). -/
lemma finitePlace_intCast_le_one {L : Type*} [Field L] [NumberField L]
    (w : NumberField.FinitePlace L) (N : ℤ) : w (N : L) ≤ 1 := by
  have hv : IsNonarchimedean (w ·) := NumberField.FinitePlace.add_le w
  exact hv.apply_intCast_le_one

/-- The rational factor of the `est17_gexp` expansion of `g(s/2)` is bounded at a finite place
`w` of the Kummer extension by the Kummer/2-adic term.  Writing `Q` for the rational factor, the
`Π`-factor `∏_m Δ(γ_m(λ);t_m)` is an integer (`deltaRat_int`), `ulcm h` is a natural number, and
`tijdeman_rat (2^{J+1})` applied at `x = s + λ₋₁·2^{J+1}` gives
`(2^{J+1})^{2h(λ₀+1)}·u(h)^{t₀}·Θ((s/2^{J+1})+λ₋₁) ∈ ℤ`, whence
`w(u(h)^{t₀}Θ) ≤ w(2)^{-(J+1)·2h(λ₀+1)}`; since `w(2:L) ≤ 1` this is
`exp((J+1)·2h(λ₀+1)·|log w(2)|) ≤ exp(2(J+1)h(D₀+1)|log w(2)|)` as `λ₀+1 ≤ D₀+1`. -/
theorem est17_rat_fin_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    [inst : NumberField (EL φ (rhoC φ α v Lm))]
    (w : NumberField.FinitePlace (EL φ (rhoC φ α v Lm)))
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) :
    w (algebraMap ℚ (EL φ (rhoC φ α v Lm))
        ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
              (deltaPoly (t m)))
          * (ulcm (acH K b v) : ℚ) ^ t0
          * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
              (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))))
      ≤ Real.exp (2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
          * |Real.log (w (inclE φ (rhoC φ α v Lm) (2 : K)))|) := by
  classical
  -- the hypothesis bundle `H` is not needed for this place-by-place bound
  have _hH := H
  -- the `Π`-factor is an integer
  obtain ⟨N1, hN1⟩ := est17_Pi_int (K := K) (n := n) (r := r) (v := v) (b := b) (k := k)
      (Lm := Lm) (σl := σl) (ι := ι) (t := t) lm
  -- the 2-adic/Tijdeman contribution is an integer after multiplying by `(2^{J+1})^{2h(λ₀+1)}`
  obtain ⟨N2, hN2⟩ := tijdeman_rat (2 ^ (J + 1)) (Nat.one_le_pow (J + 1) 2 (by norm_num))
      (s + (lm.1 : ℤ) * (2 : ℤ) ^ (J + 1)) (acH K b v) ((lm.2.1 : ℕ) + 1) t0
  set Pi : ℚ := ∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
      (deltaPoly (t m)) with hPidef
  set U : ℚ := (ulcm (acH K b v) : ℚ) ^ t0 with hUdef
  set Th : ℚ := Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
      (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1))) with hThdef
  have hxq : (((s + (lm.1 : ℤ) * (2 : ℤ) ^ (J + 1) : ℤ)) : ℚ) / ((2 ^ (J + 1) : ℕ) : ℚ)
      = (s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ) := by
    push_cast
    field_simp
    ring
  rw [hxq, ← hThdef] at hN2
  have hW2 : inclE φ (rhoC φ α v Lm) (2 : K) = (2 : EL φ (rhoC φ α v Lm)) := by
    rw [map_ofNat]
  -- push `hN2` through `algebraMap ℚ L`
  have hN2A : algebraMap ℚ (EL φ (rhoC φ α v Lm))
          (((2 ^ (J + 1) : ℕ) : ℚ) ^ (2 * acH K b v * ((lm.2.1 : ℕ) + 1)))
        * algebraMap ℚ (EL φ (rhoC φ α v Lm)) U
        * algebraMap ℚ (EL φ (rhoC φ α v Lm)) Th
      = (N2 : EL φ (rhoC φ α v Lm)) := by
    have h := congrArg (algebraMap ℚ (EL φ (rhoC φ α v Lm))) hN2
    simpa only [map_mul, map_intCast] using h
  have hQ0 : algebraMap ℚ (EL φ (rhoC φ α v Lm))
        (((2 ^ (J + 1) : ℕ) : ℚ) ^ (2 * acH K b v * ((lm.2.1 : ℕ) + 1)))
      = (inclE φ (rhoC φ α v Lm) (2 : K))
          ^ ((J + 1) * (2 * acH K b v * ((lm.2.1 : ℕ) + 1))) := by
    rw [map_pow]
    have hm : algebraMap ℚ (EL φ (rhoC φ α v Lm)) (((2 ^ (J + 1) : ℕ) : ℚ))
        = inclE φ (rhoC φ α v Lm) (2 : K) ^ (J + 1) := by
      rw [map_natCast]
      push_cast
      rw [← hW2]
    rw [hm]
    exact (pow_mul _ (J + 1) (2 * acH K b v * ((lm.2.1 : ℕ) + 1))).symm
  have hPi_le : w (algebraMap ℚ (EL φ (rhoC φ α v Lm)) Pi) ≤ 1 := by
    have hN1' : Pi = (N1 : ℚ) := by rw [hPidef]; exact hN1
    rw [hN1', map_intCast]
    exact finitePlace_intCast_le_one w N1
  have hWpos : 0 < w (inclE φ (rhoC φ α v Lm) (2 : K)) := by
    refine NumberField.FinitePlace.pos_iff.mpr ?_
    rw [hW2]
    norm_num
  have hWle : w (inclE φ (rhoC φ α v Lm) (2 : K)) ≤ 1 := by
    have h2 : inclE φ (rhoC φ α v Lm) (2 : K) = ((2 : ℤ) : EL φ (rhoC φ α v Lm)) := by
      rw [hW2]; norm_num
    rw [h2]; exact finitePlace_intCast_le_one w 2
  have hyz : w ((inclE φ (rhoC φ α v Lm) (2 : K))
          ^ ((J + 1) * (2 * acH K b v * ((lm.2.1 : ℕ) + 1)))
        * algebraMap ℚ (EL φ (rhoC φ α v Lm)) U
        * algebraMap ℚ (EL φ (rhoC φ α v Lm)) Th) ≤ 1 := by
    rw [← hQ0, hN2A]
    exact finitePlace_intCast_le_one w N2
  have hl : (lm.2.1 : ℕ) ≤ pD0 r (dK K) σl := Nat.lt_succ_iff.mp lm.2.1.isLt
  have hMn : ((((J + 1) * (2 * acH K b v * ((lm.2.1 : ℕ) + 1)) : ℕ) : ℝ))
      ≤ 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1) :=
    est17_rat_exp_arg_le (h := acH K b v) (l := (lm.2.1 : ℕ)) hl
  have hkey := finitePlace_mul_le_inv_pow w hWpos hPi_le hyz
  calc w (algebraMap ℚ (EL φ (rhoC φ α v Lm)) (Pi * U * Th))
      = w (algebraMap ℚ (EL φ (rhoC φ α v Lm)) Pi
            * algebraMap ℚ (EL φ (rhoC φ α v Lm)) U
            * algebraMap ℚ (EL φ (rhoC φ α v Lm)) Th) := by simp only [map_mul]
    _ ≤ 1 / (w (inclE φ (rhoC φ α v Lm) (2 : K)))
            ^ ((J + 1) * (2 * acH K b v * ((lm.2.1 : ℕ) + 1))) := hkey
    _ ≤ Real.exp (((((J + 1) * (2 * acH K b v * ((lm.2.1 : ℕ) + 1)) : ℕ) : ℝ))
            * |Real.log (w (inclE φ (rhoC φ α v Lm) (2 : K)))|) :=
        one_div_pow_le_exp hWpos hWle le_rfl
    _ ≤ Real.exp (2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * |Real.log (w (inclE φ (rhoC φ α v Lm) (2 : K)))|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hMn (abs_nonneg _))

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_mon_fin_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ### Auxiliary real-analytic facts

For `y > 0`, `b ≥ 0` and an integer exponent `n`, the power `(√y)^n` is controlled by
`exp (b · log⁺ y)` (resp. `exp (b · log⁺ y⁻¹)`) as soon as the half-exponent `|n|/2` is at most
`b`.  These are the elementary inequalities behind the finite-place bound for the `ρ_j`-monomial
factor, the non-archimedean analogue of `rhoE_zpow_w_le`. -/

/-- `(√y)^n ≤ exp (b · log⁺ y)` for `y > 0`, `b ≥ 0`, `0 ≤ n` and `n ≤ 2b`. -/
lemma sqrt_zpow_le_exp_posLog {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (n : ℤ) (hn : 0 ≤ n)
    (h2 : (n : ℝ) ≤ 2 * b) :
    Real.sqrt y ^ n ≤ Real.exp (b * Real.posLog y) := by
  have hspos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hcast : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (n : ℝ) * (Real.log y / 2) ≤ b * Real.posLog y := by
    rw [Real.posLog]
    rcases lt_or_ge (Real.log y) 0 with h | h
    · rw [max_eq_left h.le]; nlinarith
    · rw [max_eq_right h]; nlinarith
  calc Real.sqrt y ^ n = Real.sqrt y ^ ((n : ℝ)) := (Real.rpow_intCast _ n).symm
    _ = Real.exp ((n : ℝ) * (Real.log y / 2)) := by
          rw [Real.rpow_def_of_pos hspos, Real.log_sqrt hy.le]; ring_nf
    _ ≤ Real.exp (b * Real.posLog y) := Real.exp_le_exp.mpr hlog

/-- `(√y)^n ≤ exp (b · log⁺ y⁻¹)` for `y > 0`, `b ≥ 0`, `n ≤ 0` and `-2b ≤ n`. -/
lemma sqrt_zpow_le_exp_posLog_inv {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (n : ℤ) (hn : n ≤ 0)
    (h2 : -(2 * b) ≤ (n : ℝ)) :
    Real.sqrt y ^ n ≤ Real.exp (b * Real.posLog y⁻¹) := by
  have hspos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hcast : (0 : ℝ) ≤ -(n : ℝ) := by
    have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    linarith
  have h2' : -(n : ℝ) ≤ 2 * b := by linarith
  have hlog : (-(n : ℝ)) * (Real.log y⁻¹ / 2) ≤ b * Real.posLog y⁻¹ := by
    rw [Real.posLog]
    rcases lt_or_ge (Real.log y⁻¹) 0 with h | h
    · rw [max_eq_left h.le]; nlinarith
    · rw [max_eq_right h]; nlinarith
  calc Real.sqrt y ^ n = Real.sqrt y ^ ((n : ℝ)) := (Real.rpow_intCast _ n).symm
    _ = Real.exp ((-(n : ℝ)) * (Real.log y⁻¹ / 2)) := by
          rw [Real.rpow_def_of_pos hspos, Real.log_sqrt hy.le, Real.log_inv]; ring_nf
    _ ≤ Real.exp (b * Real.posLog y⁻¹) := Real.exp_le_exp.mpr hlog

/-- Single-`j` finite-place bound for the `ρ_j`-monomial factor: with `ρ_j² = φ(α'_j)` in
`L = ℚ(φ(K),ρ)` and `ρ_j ≠ 0`, one has
`w (ρ_j)^{s·⌊λ/2^J⌋} ≤ exp((|s|/2^{J+1})·D·log⁺ w(α'_j)^{±1})` for every real `D ≥ λ`,
the sign chosen by the sign of `s` and the base `w(α'_j)^{±1}` accordingly.  Uses
`w(ρ_j)² = w(α'_j)`, `w(ρ_j) = √(w(α'_j)) ≥ 0`, `⌊λ/2^J⌋ ≤ λ/2^J ≤ D/<2^J>` and the
elementary `(√y)^n ≤ exp(b·log⁺ y^{±1})` above. -/
theorem rhoE_mon_fin_le {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {α' : Fin r → K} (hρ : ∀ j, ρ j ^ 2 = φ (α' j))
    {j : Fin r} (hρj0 : ρ j ≠ 0)
    [inst : NumberField (EL φ ρ)] (w : NumberField.FinitePlace (EL φ ρ))
    (s : ℤ) (J : ℕ) {L0 : ℕ} {D : ℝ} (hD : 0 ≤ D) (hk : (L0 : ℝ) ≤ D) :
    w (rhoE φ ρ j ^ (s * ((L0 / 2 ^ J : ℕ) : ℤ))) ≤
      Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * D
        * (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog) := by
  have hsq : rhoE φ ρ j ^ 2 = inclE φ ρ (α' j) := rhoE_sq hρ j
  have hw2 : w (inclE φ ρ (α' j)) = w (rhoE φ ρ j) ^ 2 := by rw [← hsq, map_pow]
  have hrj : rhoE φ ρ j ≠ 0 := by
    intro h
    apply hρj0
    have hc : (rhoE φ ρ j : ℂ) = 0 := by rw [h]; simp
    rwa [rhoE_coe] at hc
  have ht : 0 < w (rhoE φ ρ j) := NumberField.FinitePlace.pos_iff.mpr hrj
  have hy : 0 < w (inclE φ ρ (α' j)) := by rw [hw2]; exact pow_pos ht 2
  have hsqt : w (rhoE φ ρ j) = Real.sqrt (w (inclE φ ρ (α' j))) :=
    ((Real.sqrt_eq_iff_eq_sq (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)).mpr hw2).symm
  have hkf : (((L0 / 2 ^ J : ℕ)) : ℝ) ≤ D / 2 ^ J := by
    have h1 : (((L0 / 2 ^ J : ℕ)) : ℝ) ≤ (L0 : ℝ) / (2 : ℝ) ^ J := by
      simpa using Nat.cast_div_le (m := L0) (n := 2 ^ J)
    exact le_trans h1 (div_le_div_of_nonneg_right hk (by positivity))
  have hS : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) := by positivity
  have hmain : ((|s| : ℤ) : ℝ) * (((L0 / 2 ^ J : ℕ)) : ℝ)
      ≤ ((|s| : ℤ) : ℝ) * (D / 2 ^ J) := mul_le_mul_of_nonneg_left hkf hS
  have e2 : 2 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * D) = ((|s| : ℤ) : ℝ) * (D / 2 ^ J) := by
    have h2J : (2 : ℝ) ^ J ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rcases lt_or_ge s 0 with hsneg | hspos
  · have hSneg : ((|s| : ℤ) : ℝ) = -(s : ℝ) := by
      rw [Int.cast_abs, abs_of_neg (by exact_mod_cast hsneg)]
    have hn : s * ((L0 / 2 ^ J : ℕ) : ℤ) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact_mod_cast hsneg.le
      · exact_mod_cast Nat.zero_le _
    have hcast : (((s * ((L0 / 2 ^ J : ℕ) : ℤ) : ℤ)) : ℝ)
        = -((( |s| : ℤ) : ℝ) * (((L0 / 2 ^ J : ℕ)) : ℝ)) := by
      rw [Int.cast_mul, Int.cast_natCast, hSneg]; ring
    have h2 : -(2 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * D))
        ≤ (((s * ((L0 / 2 ^ J : ℕ) : ℤ) : ℤ)) : ℝ) := by
      rw [e2, hcast]; linarith [hmain]
    have hb : 0 ≤ ((|s| : ℤ) : ℝ) / 2 / 2 ^ J * D := by positivity
    have key := sqrt_zpow_le_exp_posLog_inv hy hb (s * ((L0 / 2 ^ J : ℕ) : ℤ)) hn h2
    rw [if_neg (not_le.mpr hsneg)]
    rw [map_zpow₀, hsqt]; exact key
  · have hSpos : ((|s| : ℤ) : ℝ) = (s : ℝ) := by
      rw [Int.cast_abs, abs_of_nonneg (by exact_mod_cast hspos)]
    have hn : 0 ≤ s * ((L0 / 2 ^ J : ℕ) : ℤ) := by
      apply mul_nonneg
      · exact_mod_cast hspos
      · exact_mod_cast Nat.zero_le _
    have hcast : (((s * ((L0 / 2 ^ J : ℕ) : ℤ) : ℤ)) : ℝ)
        = ((|s| : ℤ) : ℝ) * (((L0 / 2 ^ J : ℕ)) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, hSpos]
    have h2 : (((s * ((L0 / 2 ^ J : ℕ) : ℤ) : ℤ)) : ℝ)
        ≤ 2 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * D) := by
      rw [e2, hcast]; linarith [hmain]
    have hb : 0 ≤ ((|s| : ℤ) : ℝ) / 2 / 2 ^ J * D := by positivity
    have key := sqrt_zpow_le_exp_posLog hy hb (s * ((L0 / 2 ^ J : ℕ) : ℤ)) hn h2
    rw [if_pos hspos]
    rw [map_zpow₀, hsqt]; exact key

/-- The `α'`-monomial factor of the expansion of `g(s/2)` at a finite place `w` of the Kummer
extension.  Since `rhoE j ^ 2 = inclE (α' j)` (from `H.hBH`), one has
`w (rhoE j)^{s·k_j} = w(α'_j)^{s·k_j/2}`; and since `k_j = ⌊λ_j/2^J⌋ ≤ D_j/2^J` (because
`λ_j ≤ D_j`), the ceiling is `exp((|s|/2^{J+1})·Σ_j D_j·log⁺ w(α'_j)^{±1})`, the sign chosen
by the sign of `s` (`H` supplies `α'_j ≠ 0` and `exp(lamP j) = φ(α'_j)`). -/
theorem est17_mon_fin_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (s : ℤ)
    [inst : NumberField (EL φ (rhoC φ α v Lm))]
    (w : NumberField.FinitePlace (EL φ (rhoC φ α v Lm)))
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl)) :
    w (∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
      ≤ Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
          * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
             else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by
  classical
  have hexp : ∀ j, Complex.exp (lamP φ α v Lm j) = φ (α' j) :=
    fun j => (H.hBH.2.2.1 j).2
  have hρ : ∀ j, (rhoC φ α v Lm j) ^ 2 = φ (α' j) := fun j => rhoC_sq α v Lm hexp j
  have hfac : ∀ j, w (rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
      ≤ Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (pDj r (dK K) σl j : ℝ)
          * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
             else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by
    intro j
    refine rhoE_mon_fin_le hρ ?_ w s J (by positivity) ?_
    · intro hc
      have hcz : Complex.exp (lamP φ α v Lm j / 2) = 0 := by simpa [rhoC] using hc
      exact Complex.exp_ne_zero _ hcz
    · have hlt : (lm.2.2 j : ℕ) ≤ pDj r (dK K) σl j := Nat.lt_succ_iff.mp (lm.2.2 j).isLt
      exact_mod_cast hlt
  calc w (∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)))
      = ∏ j, w (rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J))) := by
        rw [map_prod]
    _ ≤ ∏ j, Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * (pDj r (dK K) σl j : ℝ)
          * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
             else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) :=
        Finset.prod_le_prod (fun j _ => AbsoluteValue.nonneg _ _) (fun j _ => hfac j)
    _ = Real.exp ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
          * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
             else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_fin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex NumberField

/-! ### Generic non-archimedean tools at a finite place -/

/-- At a finite place `w` of a number field, a finite sum is bounded by any upper bound of the
summands: `w (∑_{i∈s} f i) ≤ B` whenever `0 ≤ B` and `w (f i) ≤ B` for `i ∈ s`.  This is the
ultrametric (`max`) inequality iterated over the finset. -/
theorem finplace_sum_le {L : Type*} [Field L] [NumberField L] (w : NumberField.FinitePlace L)
    {ι : Type*} (s : Finset ι) (f : ι → L) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (FinitePlace.add_le w _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- A finite place of a number field is `≤ 1` on the integers. -/
theorem finplace_intCast_le_one {L : Type*} [Field L] [NumberField L]
    (w : NumberField.FinitePlace L) (z : ℤ) : w (z : L) ≤ 1 := by
  have hv : IsNonarchimedean (fun x : L => w x) := FinitePlace.add_le w
  exact IsNonarchimedean.apply_intCast_le_one hv

/-- A finite place of a number field is `≤ 1` on the naturals. -/
theorem finplace_natCast_le_one {L : Type*} [Field L] [NumberField L]
    (w : NumberField.FinitePlace L) (n : ℕ) : w (n : L) ≤ 1 := by
  have hv : IsNonarchimedean (fun x : L => w x) := FinitePlace.add_le w
  exact IsNonarchimedean.apply_natCast_le_one hv

/-- Non-archimedean upper bound for `g(s/2)` at a place `w` of the Kummer extension:
`w g(s/2) ≤ (max_λ w(φ(p λ))) · exp(|z|·Ω_w + 2(J+1)h(D₀+1)|log w(2)|)`, `z = |s|/2^{J+1}`,
with the sign-aware `Ω_w = Σ_j D_j log⁺ w(α'_j^{sign s})` (as in `est17_arch`).
Uses non-archimedean maximality (`|Σ|_w ≤ max_lm |·|_w`), the integrality of the `Δ`-factors
and `ulcm`, and `tijdeman_rat` for `2^{(J+1)2h(λ₋₁+1)}Θ ∈ ℤ`, so that the only place-dependent
factors besides `w(φ(pλ))` and `Ω_w` are `|log w(2)|`. -/
theorem est17_fin {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {Lm : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v Lm α' σl ι p) (J : ℕ) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σl) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    [inst : NumberField (EL φ (rhoC φ α v Lm))]
    (hmem : acg φ α b k Lm ι v σl p J μ t0 t ((s : ℂ) / 2) ∈ (EL φ (rhoC φ α v Lm) : Set ℂ))
    (w : NumberField.FinitePlace (EL φ (rhoC φ α v Lm))) :
    w (gamE α v Lm φ b k p J μ t0 t s hmem) ≤
      (⨆ lm, w (inclE φ (rhoC φ α v Lm) (p lm))) * Real.exp (
        (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
            * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
               else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog
        + 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * |Real.log (w (inclE φ (rhoC φ α v Lm) (2 : K)))|) := by
  classical
  set SUP : ℝ := ⨆ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl),
      w (inclE φ (rhoC φ α v Lm) (p lm)) with hSUPdef
  set MON : ℝ := (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σl j : ℝ)
            * (if 0 ≤ s then w (inclE φ (rhoC φ α v Lm) (α' j))
               else (w (inclE φ (rhoC φ α v Lm) (α' j)))⁻¹).posLog with hMONdef
  set CF : ℝ := 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * |Real.log (w (inclE φ (rhoC φ α v Lm) (2 : K)))| with hCFdef
  have hBdd : BddAbove (Set.range (fun lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl)
      (pDj r (dK K) σl) => w (inclE φ (rhoC φ α v Lm) (p lm)))) :=
    (Set.finite_range _).bddAbove
  have hSUPnn : 0 ≤ SUP := by
    have hh : 0 < acH K b v := by have := (acH_lower H).1; omega
    let lm0 : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) :=
      ⟨⟨0, hh⟩, ⟨0, Nat.succ_pos _⟩, fun _ => ⟨0, Nat.succ_pos _⟩⟩
    rw [hSUPdef]
    exact (apply_nonneg w _).trans (le_ciSup hBdd lm0)
  rw [est17_gexp H J μ t0 t s hmem]
  refine finplace_sum_le w Finset.univ _ (mul_nonneg hSUPnn (Real.exp_pos _).le)
    (fun lm _ => ?_)
  by_cases hc : (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j)
  · rw [if_pos hc]
    set A : EL φ (rhoC φ α v Lm) := inclE φ (rhoC φ α v Lm) (p lm) with hAdef
    set Bq : EL φ (rhoC φ α v Lm) := algebraMap ℚ (EL φ (rhoC φ α v Lm))
        ((∏ m, Polynomial.aeval (((∑ i, derVec b k Lm (ι m) i * (lm.2.2 i : ℤ)) : ℤ) : ℚ)
              (deltaPoly (t m)))
          * (ulcm (acH K b v) : ℚ) ^ t0
          * Polynomial.aeval ((s : ℚ) / 2 / 2 ^ J + (lm.1 : ℕ))
              (Polynomial.hasseDeriv t0 (deltaPoly (acH K b v) ^ ((lm.2.1 : ℕ) + 1)))) with hBqdef
    set Crho : EL φ (rhoC φ α v Lm) :=
      ∏ j, rhoE φ (rhoC φ α v Lm) j ^ (s * ((lm.2.2 j : ℕ) / 2 ^ J)) with hCrhodef
    have hA : w A ≤ SUP := by rw [hAdef, hSUPdef]; exact le_ciSup hBdd lm
    have hBq : w Bq ≤ Real.exp CF := by
      rw [hBqdef, hCFdef]; exact est17_rat_fin_le H J t0 t s w lm
    have hCrho : w Crho ≤ Real.exp MON := by
      rw [hCrhodef, hMONdef]; exact est17_mon_fin_le H J s w lm
    have hBqnn : 0 ≤ w Bq := apply_nonneg w _
    have hCrhonn : 0 ≤ w Crho := apply_nonneg w _
    have hAnnn : 0 ≤ w A := apply_nonneg w _
    calc w (A * Bq * Crho)
        = w (A * Bq) * w Crho := by rw [map_mul]
      _ = w A * w Bq * w Crho := by rw [map_mul]
      _ ≤ (SUP * Real.exp CF) * Real.exp MON := by
            apply mul_le_mul
            · exact mul_le_mul hA hBq hBqnn hSUPnn
            · exact hCrho
            · exact hCrhonn
            · exact mul_nonneg hSUPnn (Real.exp_pos CF).le
      _ = SUP * Real.exp (MON + CF) := by rw [mul_assoc, ← Real.exp_add, add_comm]
  · rw [if_neg hc, map_zero]
    exact mul_nonneg hSUPnn (Real.exp_pos _).le

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_num2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Pure real arithmetic kernel behind `est17_num2`: the two `z`-terms are matched by the extra
`0.007·P·z·D` in the `1.007` constant; the log-term is absorbed by the `0.001` slack between
`0.203` and `0.204` (using `P = 2^r ≥ 4`); the `2(J+1)`-term splits into the `0.032 S D` slot and
the `kumJ` slot. -/
private lemma bwLocal451_est17_num2_arith {P d h S D D0 Tst z N kumJ J T : ℝ}
    (hP : 4 ≤ P) (hd : 1 ≤ d) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hlogN : 0 ≤ Real.log N)
    (h1 : Real.log N ≤ 0.001 * h * T)
    (h2 : d * h * T ≤ 0.735 * S * D)
    (h3 : 2 * d * h * (D0 + 1) * Real.log 2 ≤ 0.032 * S * D)
    (h4 : 2 * d * J * h * (D0 + 1) * Real.log 2 ≤ kumJ) :
    (P * d - 1) * (h * Tst + 0.203 * S * D / d + Real.log N)
      + (P * d - 1) * (0.007 * z * D / d)
      + P * z * D
      + P * (2 * (J + 1) * d * h * (D0 + 1) * Real.log 2)
    ≤ P * ((1 - 1 / (P * d)) * (d * h * Tst + 0.204 * S * D)
        + 1.007 * z * D + 0.032 * S * D + kumJ) := by
  have hd0 : (0:ℝ) < d := by linarith
  have hP0 : (0:ℝ) < P := by linarith
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hPne : P ≠ 0 := ne_of_gt hP0
  have hPd0 : (0:ℝ) < P * d := mul_pos hP0 hd0
  have hA : (P * d - 1) * (h * Tst) = P * (1 - 1 / (P * d)) * (d * h * Tst) := by
    field_simp
  have hB : (P * d - 1) * (0.203 * S * D / d) = (P - 1 / d) * (0.203 * S * D) := by
    field_simp
  have hC : P * (1 - 1 / (P * d)) * (0.204 * S * D) = (P - 1 / d) * (0.204 * S * D) := by
    field_simp
  have hT4 : (P * d - 1) * (0.007 * z * D / d) = (P - 1 / d) * (0.007 * z * D) := by
    field_simp
  have hT3 : (P * d - 1) * Real.log N ≤ P * (0.000735 * S * D) := by
    have h1' : (P*d - 1) * Real.log N ≤ (P*d) * Real.log N :=
      mul_le_mul_of_nonneg_right (by linarith) hlogN
    have h2' : (P*d) * Real.log N ≤ (P*d) * (0.001 * h * T) :=
      mul_le_mul_of_nonneg_left h1 hPd0.le
    have h3' : (P*d) * (0.001 * h * T) ≤ P * (0.000735 * S * D) := by
      have h := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ P * 0.001)
      nlinarith [h]
    linarith
  have hSD : 0 ≤ S * D := mul_nonneg hS hD
  have hF6 : P * (0.000735 * S * D) ≤ 0.001 * (P - 1 / d) * S * D := by
    have h1d : 1 / d ≤ 1 := by rw [div_le_one hd0]; linarith
    have hle1 : 0.001 * (1/d) ≤ 0.001 := by
      have := mul_le_mul_of_nonneg_left h1d (by norm_num : (0:ℝ) ≤ 0.001)
      linarith
    have hle2 : (0.001:ℝ) ≤ 0.000265 * P := by nlinarith [hP]
    have hkey : 0.000735 * P ≤ 0.001 * (P - 1 / d) := by nlinarith [hle1, hle2]
    nlinarith [mul_le_mul_of_nonneg_right hkey hSD]
  have hT45 : (P * d - 1) * (0.007 * z * D / d) + P * z * D ≤ P * (1.007 * z * D) := by
    rw [hT4]
    have hzD : 0 ≤ z * D := mul_nonneg hz hD
    have hz7 : 0 ≤ 0.007 * z * D := by nlinarith [hzD]
    have hBle : P - 1 / d ≤ P := by
      have : 0 ≤ 1/d := by positivity
      linarith
    have hstep := mul_le_mul_of_nonneg_right hBle hz7
    nlinarith [hstep]
  have hT6 : P * (2 * (J + 1) * d * h * (D0 + 1) * Real.log 2)
      ≤ P * (0.032 * S * D) + P * kumJ := by
    rw [show 2 * (J + 1) * d * h * (D0 + 1) * Real.log 2
        = 2 * d * h * (D0 + 1) * Real.log 2
          + 2 * J * d * h * (D0 + 1) * Real.log 2 from by ring]
    rw [mul_add]
    have h3' := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ P by linarith)
    have h4' := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ P by linarith)
    linarith
  have hexp : (P * d - 1) * (h * Tst + 0.203 * S * D / d + Real.log N)
      = (P*d-1)*(h*Tst) + (P*d-1)*(0.203*S*D/d) + (P*d-1)*Real.log N := by ring
  have hexpR : P * ((1 - 1 / (P * d)) * (d * h * Tst + 0.204 * S * D)
        + 1.007 * z * D + 0.032 * S * D + kumJ)
      = P*(1 - 1/(P*d))*(d*h*Tst) + P*(1 - 1/(P*d))*(0.204*S*D)
        + P*(1.007*z*D) + P*(0.032*S*D) + P*kumJ := by ring
  rw [hexp, hexpR]
  linarith [hA, hB, hC, hT3, hF6, hT45, hT6]

/-- `[K:ℚ] ≥ 1`. -/
private lemma bwLocal451_est17_num2_one_le_dK (K : Type*) [Field K] [NumberField K] : 1 ≤ dK K := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos (R := ℚ) (M := K)
  show 1 ≤ Module.finrank ℚ K
  omega

/-- **Numerical bookkeeping for `est17`.** With `h = acH K b v`, `d = dK K`, `S = acS K r b v`,
`D = acD K σl`, `D₀ = pD0 r d σl`, `D_j = pDj r d σl j`, `z = |s|/2/2^J` and
`N = h(D₀+1)∏_j(D_j+1)`, the total correction
`(2^r d − 1)(h·T* + 0.203·S·D/d + log N) + (2^r d − 1)·0.007·z·D/d + 2^r·z·D
 + 2^r·2(J+1)·d·h·(D₀+1)·log 2`
(with `T* = Tst`) is at most the budget
`2^r((1 − 1/(2^r d))(dhT* + 0.204·S·D) + 1.007·z·D + 0.032·S·D + kumJ)` of BW (17).
Pure real arithmetic.  The `h·T*` terms agree exactly on both sides;
`(2^r d − 1)·log N ≤ 2^r d · log N ≤ 2^r·0.001·(d·h·pT) ≤ 2^r·0.001·0.735·S·D` by `num_13`
clause 4 and `num_T` clause 3, absorbed by the `0.032·S·D` slot together with
`2·d·h·(D₀+1)·log 2 ≤ 0.032·S·D` (`num_kum`); `2·J·d·h·(D₀+1)·log 2 ≤ kumJ` (`num_kum`) covers
the `J`-dependent part; `0.203·(2^r d − 1)/d ≤ 0.204·(2^r d − 1)/d` is strict; and the two `z`-terms
satisfy `(2^r d − 1)·0.007/d ≤ 0.007·2^r`, matching the extra `0.007·2^r·z·D` in the `1.007`
constant. -/
theorem est17_num2 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    (H : ACHyp φ α b k c v L α' σl ι p) (J : ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σl) (s : ℤ) :
    (2 ^ r * (dK K : ℝ) - 1) * ((acH K b v : ℝ) * Tst
        + 0.203 * acS K r b v * acD K σl / (dK K : ℝ)
        + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * ∏ j, ((pDj r (dK K) σl j : ℝ) + 1)))
      + (2 ^ r * (dK K : ℝ) - 1) * (0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl / (dK K : ℝ))
      + (2 : ℝ) ^ r * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl
      + (2 : ℝ) ^ r * (2 * ((J : ℝ) + 1) * (dK K : ℝ) * (acH K b v : ℝ)
          * ((pD0 r (dK K) σl : ℝ) + 1) * Real.log 2)
      ≤ (2 : ℝ) ^ r * ((1 - 1 / (2 ^ r * (dK K : ℝ)))
            * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σl)
          + 1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σl
          + 0.032 * acS K r b v * acD K σl + kumJ K b v σl J) := by
  have hhr : 2 ≤ r := H.hr
  have hdK1 : 1 ≤ dK K := bwLocal451_est17_num2_one_le_dK K
  have hh19 : 19 ≤ acH K b v := (acH_lower H).1
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σl j := fun j => sigma_ge H j
  have hP : (4:ℝ) ≤ (2:ℝ)^r := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hhr
  have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hdK1
  have hd0 : (0:ℝ) < (dK K : ℝ) := by linarith
  have hS : 0 ≤ acS K r b v := by
    simp only [acS]
    positivity
  have hD : 0 ≤ acD K σl := by
    simp only [acD]
    exact le_of_lt (pD_pos hhr hdK1 σl hσ)
  have hz : 0 ≤ ((|s| : ℤ) : ℝ) / 2 / 2 ^ J := by positivity
  have hN1 : (1:ℝ) ≤ (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
      * ∏ j : Fin r, ((pDj r (dK K) σl j : ℝ) + 1) := by
    have ha : (1:ℝ) ≤ (acH K b v : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 19) hh19)
    have hb : (1:ℝ) ≤ (pD0 r (dK K) σl : ℝ) + 1 := by
      have h : (0:ℝ) ≤ (pD0 r (dK K) σl : ℝ) := Nat.cast_nonneg _
      linarith
    have hc : (1:ℝ) ≤ ∏ j : Fin r, ((pDj r (dK K) σl j : ℝ) + 1) :=
      Finset.one_le_prod (fun j _ => by
        have h : (0:ℝ) ≤ (pDj r (dK K) σl j : ℝ) := Nat.cast_nonneg _
        linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
  have hlogN : 0 ≤ Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
      * ∏ j : Fin r, ((pDj r (dK K) σl j : ℝ) + 1)) := Real.log_nonneg hN1
  have h13 := (num_13 hhr hdK1 hh19 σl hσ 0 (by
      have h : (0:ℝ) ≤ (pT r (dK K) σl : ℝ) := Nat.cast_nonneg _
      push_cast
      exact h) 0 (le_refl 0)).2.2.2
  have hT3' := (num_T hhr hdK1 hh19 σl hσ).2.2.1
  have hk := num_kum hhr hdK1 hh19 σl hσ J
  have h3 : 2 * (dK K : ℝ) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1) * Real.log 2
      ≤ 0.032 * acS K r b v * acD K σl := by
    simp only [acS, acD]
    calc 2 * (dK K : ℝ) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1) * Real.log 2
        = (dK K : ℝ) * (2 * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * Real.log 2) := by ring
      _ ≤ (dK K : ℝ) * (0.032 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σl
            / (dK K : ℝ)) := mul_le_mul_of_nonneg_left hk.1 hd0.le
      _ = 0.032 * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σl := by field_simp
  have h4 : 2 * (dK K : ℝ) * (J : ℝ) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
      * Real.log 2 ≤ kumJ K b v σl J := by
    simp only [kumJ, acS, acD]
    exact hk.2.1
  exact bwLocal451_est17_num2_arith (P := (2:ℝ)^r) (d := (dK K : ℝ)) (h := (acH K b v : ℝ))
    (S := acS K r b v) (D := acD K σl) (D0 := (pD0 r (dK K) σl : ℝ)) (Tst := Tst)
    (z := ((|s| : ℤ) : ℝ) / 2 / 2 ^ J) (kumJ := kumJ K b v σl J) (J := (J : ℝ))
    (T := (pT r (dK K) σl : ℝ))
    hP hd1 hS hD hz hlogN h13 hT3' h3 h4

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_Omega_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex NumberField

/-- **Place accounting for the `α'`-moderator `Ω`, sign-aware.**
`L = EL φ ρ`, `w₀ = w0 φ ρ`, `inclE φ ρ : K →+* L`.  For `s : ℤ`, the per-place moderator
`Ω_w = Σ_j D_j log⁺ w(α'_j^{sign s})`, with `log⁺ w(α'_j)` when `0 ≤ s` and `log⁺ w(α'_j)⁻¹`
when `s < 0` (both have the same total height since `logHeight₁ x⁻¹ = logHeight₁ x`).
Dropping the nonnegative `w₀`-term from the full sum
`Height.logHeight₁ (inclE φ ρ (α' j)) = Σ_{all w} w.mult · log⁺(w ·) + Σᶠ_{fin w} log⁺(w ·)`
(`NumberField.logHeight₁_eq`) and using `D_j ≥ 0` gives the stated upper bound. -/
theorem est17_Omega_sum {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {α' : Fin r → K} {σl : Fin r → ℝ}
    (hα' : ∀ j, α' j ≠ 0) [inst : NumberField (EL φ ρ)]
    [DecidableEq (NumberField.InfinitePlace (EL φ ρ))] (s : ℤ) :
    (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) *
        (∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
          (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog))
      + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
          ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
            (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog)
      ≤ ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * Height.logHeight₁ (inclE φ ρ (α' j)) := by
  classical
  have hxj : ∀ j : Fin r, inclE φ ρ (α' j) ≠ 0 :=
    fun j => (map_ne_zero (inclE φ ρ)).mpr (hα' j)
  -- The two signs of `s` share the same per-place argument, so we isolate it once: for any
  -- family `y` of nonzero elements of `L = EL φ ρ`, the sum of the (non-`w₀`) archimedean
  -- contributions plus all finite-place contributions is bounded by `∑_j D_j · logHeight₁ (y j)`.
  have key : ∀ (y : Fin r → EL φ ρ), (∀ j, y j ≠ 0) →
      (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) *
          (∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog))
        + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
            ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog)
        ≤ ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * Height.logHeight₁ (y j) := by
    intro y hy
    have hD : ∀ j : Fin r, (0 : ℝ) ≤ ((pDj r (dK K) σl j : ℕ) : ℝ) :=
      fun j => Nat.cast_nonneg _
    -- finite support of the finite-place summands (needed to interchange `∑ᶠ` and `∑`)
    have hfs : ∀ j : Fin r, Function.HasFiniteSupport
        (fun w : NumberField.FinitePlace (EL φ ρ) =>
          ((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog) := by
      intro j
      refine (LiouvilleAux.posLog_hasFiniteSupport (y j) (hy j)).subset ?_
      intro w hw
      simp only [Function.mem_support] at hw ⊢
      exact fun h => hw (by rw [h, mul_zero])
    -- distribute the outer weight `w.mult` and interchange the two finite sums
    have hL1 : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) *
          (∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog))
        = ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
            (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * (w (y j)).posLog) := by
      rw [show (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) *
            (∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog))
          = ∑ w ∈ Finset.univ.erase (w0 φ ρ), ∑ j, (w.mult : ℝ) *
              (((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog)
          from Finset.sum_congr rfl (fun w _ => Finset.mul_sum _ _ _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun w _ => by ring)
    -- interchange the `∑ᶠ` over finite places with the finite sum over `j`
    have hL2 : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
            ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) * (w (y j)).posLog)
        = ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
            (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), (w (y j)).posLog) := by
      rw [finsum_sum_univ hfs]
      exact Finset.sum_congr rfl (fun j _ => (mul_finsum _ _).symm)
    rw [hL1, hL2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (est15_mon1 (w0 φ ρ) (y j)) (hD j)
  by_cases hs : (0 : ℤ) ≤ s
  · simp only [if_pos hs]
    exact key (fun j => inclE φ ρ (α' j)) hxj
  · have hkey := key (fun j => (inclE φ ρ (α' j))⁻¹) (fun j => inv_ne_zero (hxj j))
    simp only [if_neg hs]
    simpa only [map_inv₀, Height.logHeight₁_inv] using hkey

end Work.BW

end

/- SOURCE: Submission.Work.BW.finplace_log_abs_support -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a non-zero `x` in a number field `L`, the function sending a finite place `w` to
`log (w x)` has finite support: `w x = 1` for all but finitely many `w`, and `log 1 = 0`.
The absolute value has the same support since `|a| = 0 ↔ a = 0`. -/
theorem finplace_log_abs_support {L : Type*} [Field L] [NumberField L] {x : L} (hx : x ≠ 0) :
    Function.HasFiniteSupport (fun w : NumberField.FinitePlace L => Real.log (w x)) ∧
    Function.HasFiniteSupport (fun w : NumberField.FinitePlace L => |Real.log (w x)|) := by
  have hmul : (Function.mulSupport fun w : NumberField.FinitePlace L => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have hlog : (Function.support fun w : NumberField.FinitePlace L => Real.log (w x)).Finite :=
    hmul.subset (by
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h1
      exact hw (by rw [h1, Real.log_one]))
  refine ⟨hlog, ?_⟩
  have habs : (Function.support fun w : NumberField.FinitePlace L => |Real.log (w x)|)
      = (Function.support fun w : NumberField.FinitePlace L => Real.log (w x)) := by
    ext w
    simp only [Function.mem_support, ne_eq, abs_eq_zero]
  rw [Function.HasFiniteSupport, habs]
  exact hlog

end Work.BW

end

/- SOURCE: Submission.Work.BW.finplace_posLog_sgn_support -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Finite support of a signed positive logarithm over the finite places

Let `L` be a number field and `x ∈ L`, `x ≠ 0`.  A finite place `w` of `L` is an
absolute value `L → ℝ`, and for all but finitely many `w` one has `w x = 1`
(`NumberField.FinitePlace.hasFiniteMulSupport`).  Consequently the function

`w ↦ log⁺ (w x)`  (and likewise `w ↦ log⁺ ((w x)⁻¹)`)

vanishes outside that finite set, because `log⁺ 1 = 0`.  Multiplying by an
arbitrary real constant `D` and replacing `w x` by its inverse according to the
sign of an integer `s` therefore still has finite support; this is the content of
`finplace_posLog_sgn_support`.

This is used in the proof of the Baker–Wüstholz theorem to take the logarithm of
a product over the finite places, only finitely many of whose factors differ
from `1`.
-/

namespace Work.BW

/-- For `x ≠ 0` in a number field `L`, the function sending a finite place `w` to
`D * log⁺ (w x)` when `0 ≤ s` and to `D * log⁺ ((w x)⁻¹)` when `s < 0` has finite
support. -/
theorem finplace_posLog_sgn_support {L : Type*} [Field L] [NumberField L] {x : L} (hx : x ≠ 0)
    (s : ℤ) (D : ℝ) :
    Function.HasFiniteSupport (fun w : NumberField.FinitePlace L =>
      D * (if 0 ≤ s then w x else (w x)⁻¹).posLog) := by
  -- All but finitely many finite places satisfy `w x = 1`.
  have hms : (fun w : NumberField.FinitePlace L => w x).HasFiniteMulSupport :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  -- The support of the signed positive logarithm is contained in that finite set.
  have h1 : (Function.support fun w : NumberField.FinitePlace L =>
      (if 0 ≤ s then w x else (w x)⁻¹).posLog) ⊆
      Function.mulSupport (fun w : NumberField.FinitePlace L => w x) := by
    intro w hw
    rw [Function.support, Set.mem_ofPred_eq] at hw
    rw [Function.mulSupport, Set.mem_ofPred_eq]
    by_cases hs : 0 ≤ s
    · rw [if_pos hs] at hw
      intro hwx
      exact hw (by rw [hwx]; simp)
    · rw [if_neg hs] at hw
      intro hwx
      exact hw (by rw [hwx]; simp)
  have hfin : (fun w : NumberField.FinitePlace L =>
      (if 0 ≤ s then w x else (w x)⁻¹).posLog).HasFiniteSupport := hms.subset h1
  -- Multiplying by the constant `D` does not increase the support.
  exact hfin.smul_right (fun _ : NumberField.FinitePlace L => D)

end Work.BW

end

/- SOURCE: Submission.Work.BW.finplace_ciSup_log_support -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

set_option linter.style.haveILetI false

theorem finplace_ciSup_log_support {L : Type*} [Field L] [NumberField L] {ι : Type*} [Finite ι]
    (x : ι → L) (hne : ∃ i, x i ≠ 0) :
    Function.HasFiniteSupport (fun w : NumberField.FinitePlace L => Real.log (⨆ i, w (x i))) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  haveI : Nonempty ι := ⟨i₀⟩
  -- The (finite) union of the multiplicative supports of `w ↦ w (x i)`, over the indices `i`
  -- with `x i ≠ 0`.
  have hBfin : (⋃ i ∈ {i : ι | x i ≠ 0},
      Function.mulSupport (fun w : NumberField.FinitePlace L => w (x i))).Finite := by
    refine Set.Finite.biUnion (Set.toFinite _) ?_
    intro i hi
    exact NumberField.FinitePlace.hasFiniteMulSupport (by simpa using hi)
  refine hBfin.subset ?_
  intro w hw
  by_contra hmem
  simp only [Function.mem_support] at hw
  -- Off the union, every nonzero `x i` has `w (x i) = 1`.
  have hoff : ∀ i, x i ≠ 0 → w (x i) = 1 := by
    intro i hi
    by_contra hne1
    exact hmem (by
      rw [Set.mem_iUnion₂]
      exact ⟨i, hi, Function.mem_mulSupport.mpr hne1⟩)
  -- Hence the supremum over `i` is exactly `1`.
  have hle1 : ∀ i, w (x i) ≤ 1 := by
    intro i
    by_cases hi : x i = 0
    · rw [hi, map_zero]; norm_num
    · rw [hoff i hi]
  have hbdd : BddAbove (Set.range (fun i : ι => w (x i))) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact hle1 i⟩
  have hsup : (⨆ i, w (x i)) = 1 := by
    refine le_antisymm (ciSup_le hle1) ?_
    have h1 := le_ciSup (f := fun i : ι => w (x i)) hbdd i₀
    rwa [hoff i₀ hi₀] at h1
  exact hw (by rw [hsup, Real.log_one])

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_fin_supports -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- **Finite support of the finite-place integrand of `est17`.** `L = EL φ ρ` with
`ρ = rhoC φ α v L`, `inclE φ ρ : K →+* L`.  Needed so that `∑ᶠ` over the finite places of `L` can
be split (`finsum_add_distrib`) and compared (`finsum_le_finsum'`).  All four functions have finite
support:
* `w ↦ log (⨆_λ w (inclE (p λ)))`: for all but finitely many `w`, `w (inclE (p λ)) = 1` for every
  `λ` (finitely many `λ`, `NumberField.FinitePlace.hasFiniteMulSupport`), hence the sup is `1`;
* `w ↦ ∑_j D_j · log⁺ w(α'_j)^{±1}`: for all but finitely many `w`, `w (inclE (α'_j)) = 1` for
  every `j`, hence each `log⁺ = 0`; if `inclE (α'_j) = 0` the summand is `log⁺ 0 = 0`;
* `w ↦ |log (w (inclE (2 : K)))|`: `inclE (2 : K) = (2 : L) ≠ 0`, and `w (2) = 1` for all but the
  finitely many `w` above `2`;
* any real linear combination of the three (with constants `z = |s|/2/2^J` and
  `2(J+1)·h·(D₀+1)`), which is what `est17_arch`/`est17_fin` produce. -/
theorem est17_fin_supports {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σl : Fin r → ℝ}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl) → K}
    [inst : NumberField (EL φ (rhoC φ α v L))]
    (hp : p ≠ 0) (s : ℤ) (J : ℕ) :
    Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
        Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm))))
      ∧ Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
          ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
            (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
               else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog)
      ∧ Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
          |Real.log (w (inclE φ (rhoC φ α v L) (2 : K)))|)
      ∧ Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
          Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)))
            + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) *
                (∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
                  (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
                     else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog)
            + 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
                * |Real.log (w (inclE φ (rhoC φ α v L) (2 : K)))|) := by
  classical
  -- `p ≠ 0` gives an index `lm` with `inclE (p lm) ≠ 0`; the injectivity of `inclE` is used
  -- throughout to move between `K` and `L`.
  have hinj : Function.Injective (inclE φ (rhoC φ α v L)) := RingHom.injective _
  have hne : ∃ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σl) (pDj r (dK K) σl),
      inclE φ (rhoC φ α v L) (p lm) ≠ 0 := by
    obtain ⟨lm, hlm⟩ := Function.ne_iff.mp hp
    exact ⟨lm, fun h => hlm (hinj (by simpa using h))⟩
  -- (1) The `⨆`-term: off the finite union `⋃_{p lm ≠ 0} {w | w (p lm) ≠ 1}` the sup is `1`.
  have h1 : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
      Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)))) :=
    finplace_ciSup_log_support (x := fun lm => inclE φ (rhoC φ α v L) (p lm)) hne
  -- (3) The `2`-term: `inclE (2 : K) = (2 : L) ≠ 0`.
  have h2K : inclE φ (rhoC φ α v L) (2 : K) ≠ 0 := fun h =>
    two_ne_zero (hinj (by simpa using h))
  have h3 : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
      |Real.log (w (inclE φ (rhoC φ α v L) (2 : K)))|) :=
    (finplace_log_abs_support h2K).2
  -- (2) The `∑_j`-term: summand by summand, using `log⁺ 1 = log⁺ 1⁻¹ = 0` (and `log⁺ 0 = 0`
  -- when `α' j = 0`, in which case the summand vanishes identically).
  have hterm : ∀ j : Fin r, Function.HasFiniteSupport
      (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
        ((pDj r (dK K) σl j : ℕ) : ℝ) *
          (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
             else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog) := by
    intro j
    by_cases hαj : α' j = 0
    · have hzero : (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
          (((pDj r (dK K) σl j : ℕ) : ℝ) *
            (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
               else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog)) =
          fun _ => (0 : ℝ) := by
        funext w
        rw [hαj, map_zero, map_zero]
        by_cases hs : 0 ≤ s <;> simp [hs]
      rw [hzero]
      exact Set.finite_empty.subset fun w hw => by simpa using hw
    · exact finplace_posLog_sgn_support
        (x := inclE φ (rhoC φ α v L) (α' j)) (fun h => hαj (hinj (by simpa using h))) s _
  have h2 : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
      ∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
        (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
           else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog) :=
    Function.HasFiniteSupport.sum hterm Finset.univ
  -- (4) The linear combination, using closure of `HasFiniteSupport` under addition and
  -- multiplication by constants.
  have h4 : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
      Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)))
        + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) *
            (∑ j, ((pDj r (dK K) σl j : ℕ) : ℝ) *
              (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
                 else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog)
        + 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)
            * |Real.log (w (inclE φ (rhoC φ α v L) (2 : K)))|) := by
    refine (h1.add ?_).add ?_
    · exact Function.HasFiniteSupport.mul_right
        (fun _ : NumberField.FinitePlace (EL φ (rhoC φ α v L)) => (((|s| : ℤ) : ℝ) / 2 / 2 ^ J))
        h2
    · exact Function.HasFiniteSupport.mul_right
        (fun _ : NumberField.FinitePlace (EL φ (rhoC φ α v L)) =>
          2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σl : ℝ) + 1)) h3
  exact ⟨h1, h2, h3, h4⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17_finsum_log_two -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- **The `2`-adic (finite-place) sum.** With the Kummer hypotheses
(`η_j ≠ 0`, `ρ_j ^ 2 = φ (η_j)`, `KummerCond η`) the field `L = EL φ ρ` has
`[L : ℚ] = 2^r · [K : ℚ]` (`est17_finrank`), and `inclE φ ρ (2 : K) = (2 : L)`.  For every infinite
place `v` of a number field, `v (2 : L) = 2` (`NumberField.InfinitePlace.map_natCast`), so the
product formula `prod_formula_log` for `2 ≠ 0` gives
`(Σ_v v.mult · log 2) + Σᶠ_w log (w 2) = 0`; for a finite place `w`, `w (2) ≤ 1` because `2` is
integral (`FinitePlace.mk_apply` with `FinitePlace.norm_le_one`), so every logarithm is `≤ 0` and
`Σᶠ_w |log (w 2)| = (Σ_v v.mult) · log 2 = [L:ℚ] · log 2 = 2^r · [K:ℚ] · log 2`
(`NumberField.InfinitePlace.sum_mult_eq`).  (Closely parallel to the already-proved
`Work.BW.est15_kummer_sum`, which is the `r = 0` / no-Kummer case for an arbitrary number field.) -/
theorem est17_finsum_log_two {K : Type*} [Field K] [NumberField K] {r : ℕ} {φ : K →+* ℂ}
    {ρ : Fin r → ℂ} {η : Fin r → K} (hη : ∀ j, η j ≠ 0) (hρ : ∀ j, ρ j ^ 2 = φ (η j))
    (hK : KummerCond η) [inst : NumberField (EL φ ρ)] :
    (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), |Real.log (w (inclE φ ρ (2 : K)))|)
      = (2 : ℝ) ^ r * (dK K : ℝ) * Real.log 2 := by
  -- `inclE φ ρ (2 : K)` is the natural number `2` of `L = EL φ ρ`.
  have hx2 : inclE φ ρ (2 : K) = (2 : EL φ ρ) := by
    ext
    simp only [inclE_coe]
    exact map_ofNat φ 2
  have hxne : inclE φ ρ (2 : K) ≠ 0 := by rw [hx2]; norm_num
  -- The logarithmic product formula for `2 ∈ L`.
  have hpf := prod_formula_log (K := EL φ ρ) (x := inclE φ ρ (2 : K)) hxne
  -- At an infinite place of `L`, the element `2` has absolute value `2`.
  have h2c : (2 : EL φ ρ) = ((2 : ℕ) : EL φ ρ) := by norm_num
  have hinf : ∀ v : NumberField.InfinitePlace (EL φ ρ),
      v (inclE φ ρ (2 : K)) = (2 : ℝ) := by
    intro v
    rw [hx2, h2c, NumberField.InfinitePlace.map_natCast]
    norm_num
  -- The archimedean part is `[L : ℚ] · log 2`.
  have hsum_inf : (∑ v : NumberField.InfinitePlace (EL φ ρ),
        ((v.mult : ℕ) : ℝ) * Real.log (v (inclE φ ρ (2 : K))))
      = (Module.finrank ℚ (EL φ ρ) : ℝ) * Real.log 2 := by
    simp only [hinf]
    rw [← Finset.sum_mul]
    congr 1
    have hsum := NumberField.InfinitePlace.sum_mult_eq (K := EL φ ρ)
    rw [← hsum]
    push_cast
    rfl
  rw [hsum_inf] at hpf
  -- Hence the finite-place sum of the logarithms is `-[L : ℚ] · log 2`.
  have hfin : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
        Real.log (w (inclE φ ρ (2 : K)))) = -((Module.finrank ℚ (EL φ ρ) : ℝ) * Real.log 2) := by
    linarith
  -- Every finite-place logarithm is `≤ 0`, since `2` is integral.
  have hle : ∀ w : NumberField.FinitePlace (EL φ ρ),
      Real.log (w (inclE φ ρ (2 : K))) ≤ 0 := by
    intro w
    refine Real.log_nonpos (apply_nonneg w _) ?_
    rw [hx2]
    have hv : IsNonarchimedean (fun x : EL φ ρ => w x) := FinitePlace.add_le w
    exact hv.apply_natCast_le_one
  -- So the absolute values may be replaced by `-log`.
  have hcongr : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
        |Real.log (w (inclE φ ρ (2 : K)))|)
      = ∑ᶠ w : NumberField.FinitePlace (EL φ ρ), -Real.log (w (inclE φ ρ (2 : K))) := by
    refine finsum_congr (fun w => ?_)
    rw [abs_of_nonpos (hle w)]
  rw [hcongr, finsum_neg_distrib, hfin]
  -- Finally `[L : ℚ] = 2^r · [K : ℚ]`.
  have hfr : (Module.finrank ℚ (EL φ ρ) : ℝ) = (2 : ℝ) ^ r * (dK K : ℝ) := by
    rw [est17_finrank hη hρ hK]
    push_cast
    ring
  rw [hfr]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.est17 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

set_option maxHeartbeats 1600000

theorem est17_core {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    {ρ : Fin r → ℂ} [hNF : NumberField (EL φ ρ)]
    [hDE : DecidableEq (NumberField.InfinitePlace (EL φ ρ))]
    (H : ACHyp φ α b k c v L α' σ ι p)
    (J : ℕ) (μ : Fin r → ℕ) (Tst : ℝ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (γ : EL φ ρ) (hγ : (γ : ℂ) = acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2))
    (hg : γ ≠ 0)
    (hfinrank : (Module.finrank ℚ (EL φ ρ) : ℝ) = (2 : ℝ) ^ r * (dK K : ℝ))
    (hheightid : (∑ w : NumberField.InfinitePlace (EL φ ρ), (w.mult : ℝ) *
          Real.log (⨆ lm, w (inclE φ ρ (p lm))))
        + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (⨆ lm, w (inclE φ ρ (p lm))))
        = Height.logHeight (fun lm => inclE φ ρ (p lm)))
    (hheight : Height.logHeight (fun lm => inclE φ ρ (p lm)) = (2 : ℝ) ^ r * Height.logHeight p)
    (hOmega : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) *
          (∑ j, (pDj r (dK K) σ j : ℝ) *
            (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog))
        + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
          ∑ j, (pDj r (dK K) σ j : ℝ) *
            (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog)
        ≤ (2 : ℝ) ^ r * acD K σ)
    (h2sum : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), |Real.log (w (inclE φ ρ (2 : K)))|)
        = (2 : ℝ) ^ r * (dK K : ℝ) * Real.log 2)
    (hsuppO : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) =>
        ∑ j, (pDj r (dK K) σ j : ℝ) *
          (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog))
    (hsuppA : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) =>
        Real.log (⨆ lm, w (inclE φ ρ (p lm)))))
    (hsupp2 : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) =>
        |Real.log (w (inclE φ ρ (2 : K)))|))
    (hnum : (2 ^ r * (dK K : ℝ) - 1) * ((acH K b v : ℝ) * Tst
          + 0.203 * acS K r b v * acD K σ / (dK K : ℝ)
          + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
              * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1)))
        + (2 ^ r * (dK K : ℝ) - 1) * (0.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ / (dK K : ℝ))
        + (2 : ℝ) ^ r * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ
        + (2 : ℝ) ^ r * (2 * ((J : ℝ) + 1) * (dK K : ℝ) * (acH K b v : ℝ)
            * ((pD0 r (dK K) σ : ℝ) + 1) * Real.log 2)
        ≤ (2 : ℝ) ^ r * ((1 - 1 / (2 ^ r * (dK K : ℝ)))
              * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
            + 1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ
            + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J))
    (harch : ∀ w (hw : w ≠ w0 φ ρ), Real.log (w γ) ≤
          Real.log (⨆ lm, w (inclE φ ρ (p lm)))
          + ((acH K b v : ℝ) * Tst
            + (0.203 + 0.007 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / acS K r b v))
                * acS K r b v * acD K σ / (dK K : ℝ)
            + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
                * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1))
            + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σ j : ℝ) *
                (if 0 ≤ s then w (inclE φ ρ (α' j))
                   else (w (inclE φ ρ (α' j)))⁻¹).posLog))
    (hfin : ∀ w : NumberField.FinitePlace (EL φ ρ), Real.log (w γ) ≤
          Real.log (⨆ lm, w (inclE φ ρ (p lm)))
          + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σ j : ℝ) *
              (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog
          + 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
              * |Real.log (w (inclE φ ρ (2 : K)))|) :
    Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ
        + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J)) ≤
      ‖acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by
  classical
  -- ## abbreviations
  let zz : ℝ := ((|s| : ℤ) : ℝ) / 2 / 2 ^ J
  let dd : ℝ := (dK K : ℝ)
  let hh : ℝ := (acH K b v : ℝ)
  let SS : ℝ := acS K r b v
  let DD : ℝ := acD K σ
  let NN : ℝ := hh * ((pD0 r (dK K) σ : ℝ) + 1) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1)
  let Cst : ℝ := hh * Tst + (0.203 + 0.007 * (zz / SS)) * SS * DD / dd + Real.log NN
  let OMg : (EL φ ρ → ℝ) → ℝ := fun w => ∑ j, (pDj r (dK K) σ j : ℝ) *
      (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog
  let SUPg : (EL φ ρ → ℝ) → ℝ := fun w => ⨆ lm, w (inclE φ ρ (p lm))
  let Cc : ℝ := 2 * ((J : ℝ) + 1) * hh * ((pD0 r (dK K) σ : ℝ) + 1)
  -- ## positivity
  have hSpos : 0 < SS := by
    have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) H.hr
    have hd : 0 < dK K := Module.finrank_pos
    have hh19 : 0 < acH K b v := lt_of_lt_of_le (by norm_num : (0:ℕ) < 19) (acH_lower H).1
    simp only [SS, acS, pS]
    positivity
  have hDpos : 0 < DD := by
    have hr : 2 ≤ r := H.hr
    have hd : 1 ≤ dK K := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := ℚ) (M := K)))
    have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
    simp only [DD, acD]
    exact pD_pos hr hd σ hσ
  have hzz : 0 ≤ zz := by simp only [zz]; positivity
  have hdd : 0 < dd := by
    have := Module.finrank_pos (R := ℚ) (M := K); simp only [dd]; exact_mod_cast this
  have hdd1 : (1:ℝ) ≤ dd := by
    have h : 1 ≤ dK K := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := ℚ) (M := K)))
    simp only [dd]; exact_mod_cast h
  have hh1 : 1 ≤ hh := by
    simp only [hh]
    exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 19) (acH_lower H).1)
  have hhh : 0 < hh := lt_of_lt_of_le one_pos hh1
  have hTst0 : 0 ≤ Tst := le_trans (Nat.cast_nonneg _) ht
  have hNN1 : 1 ≤ NN := by
    simp only [NN]
    have h2 : (1:ℝ) ≤ (pD0 r (dK K) σ : ℝ) + 1 := by
      have := Nat.cast_nonneg (pD0 r (dK K) σ) (α := ℝ); linarith
    have h3 : (1:ℝ) ≤ ∏ j : Fin r, ((pDj r (dK K) σ j : ℝ) + 1) := by
      have hnat : 1 ≤ ∏ j : Fin r, (pDj r (dK K) σ j + 1) :=
        Finset.one_le_prod (fun j _ => Nat.succ_le_succ (Nat.zero_le _))
      calc (1:ℝ) = ((1:ℕ) : ℝ) := by norm_num
        _ ≤ ((∏ j : Fin r, (pDj r (dK K) σ j + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = ∏ j : Fin r, ((pDj r (dK K) σ j : ℝ) + 1) := by push_cast; rfl
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ hh * ((pD0 r (dK K) σ : ℝ) + 1) * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1) := by gcongr
  have hCst0 : 0 ≤ Cst := by
    simp only [Cst]
    have h1 : 0 ≤ hh * Tst := mul_nonneg (le_of_lt hhh) hTst0
    have h2 : 0 ≤ (0.203 + 0.007 * (zz / SS)) * SS * DD / dd := by
      apply div_nonneg _ (le_of_lt hdd)
      refine mul_nonneg (mul_nonneg ?_ (le_of_lt hSpos)) (le_of_lt hDpos)
      have : 0 ≤ zz / SS := div_nonneg hzz (le_of_lt hSpos)
      linarith
    have h3 : 0 ≤ Real.log NN := Real.log_nonneg hNN1
    linarith
  -- ## Liouville
  have hw0v : (w0 φ ρ) γ = ‖(γ : ℂ)‖ := w0_apply γ
  have hliou := LiouvilleAux.product_formula_isolate (K := EL φ ρ) (w0 φ ρ) hg
  rw [hw0v] at hliou
  -- ## the archimedean place `w0` and `lnp`
  have hw0sup : Real.log (⨆ lm, (w0 φ ρ) (inclE φ ρ (p lm))) = lnp φ p := by
    simp only [lnp, w0_apply, inclE_coe]
  -- ## splitting the erasure
  have herase : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (⨆ lm, w (inclE φ ρ (p lm))))
      = (∑ w : NumberField.InfinitePlace (EL φ ρ), (w.mult : ℝ) * Real.log (⨆ lm, w (inclE φ ρ (p lm))))
        - ((w0 φ ρ).mult : ℝ) * Real.log (⨆ lm, (w0 φ ρ) (inclE φ ρ (p lm))) := by
    have h := Finset.sum_erase_add Finset.univ
      (fun w : NumberField.InfinitePlace (EL φ ρ) => (w.mult : ℝ) * Real.log (⨆ lm, w (inclE φ ρ (p lm))))
      (Finset.mem_univ (w0 φ ρ))
    linarith
  have hsupfull : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (⨆ lm, w (inclE φ ρ (p lm))))
      + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (⨆ lm, w (inclE φ ρ (p lm))))
      = 2 ^ r * Height.logHeight p - ((w0 φ ρ).mult : ℝ) * lnp φ p := by
    have h2 : (∑ w : NumberField.InfinitePlace (EL φ ρ),
          (w.mult : ℝ) * Real.log (⨆ lm, w (inclE φ ρ (p lm))))
        + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (⨆ lm, w (inclE φ ρ (p lm))))
        = 2 ^ r * Height.logHeight p := by rw [hheightid, hheight]
    rw [herase, hw0sup]
    linarith

  -- ## more abbreviations
  let SA : ℝ := ∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ)
  let OMarch : ℝ := ∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * OMg (fun y => w y)
  let OMfin : ℝ := ∑ᶠ w : NumberField.FinitePlace (EL φ ρ), OMg (fun y => w y)
  let S2 : ℝ := ∑ᶠ w : NumberField.FinitePlace (EL φ ρ), |Real.log (w (inclE φ ρ (2 : K)))|
  let ArchS : ℝ := ∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (SUPg (fun y => w y))
  let SupFin : ℝ := ∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (SUPg (fun y => w y))
  let E : ℝ := (1 - 1 / (2 ^ r * dd)) * (dd * hh * Tst + 0.204 * SS * DD) + 1.007 * zz * DD
      + 0.032 * SS * DD + kumJ K b v σ J
  -- ## sizes
  have hSAlt : SA ≤ 2 ^ r * dd - 1 := by
    have h1 := LiouvilleAux.sum_mult_erase (K := EL φ ρ) (w0 φ ρ)
    have hm1 : (1:ℝ) ≤ ((w0 φ ρ).mult : ℝ) := by
      exact_mod_cast (NumberField.InfinitePlace.mult_pos (w := w0 φ ρ))
    simp only [SA, hfinrank] at h1 ⊢
    rw [h1]
    linarith
  have hOmega' : OMarch + OMfin ≤ 2 ^ r * DD := hOmega
  have h2sum' : S2 = (2:ℝ) ^ r * dd * Real.log 2 := h2sum
  have hE0 : 0 ≤ E := by
    simp only [E]
    have h1 : 0 ≤ (1 - 1 / (2 ^ r * dd)) * (dd * hh * Tst + 0.204 * SS * DD) := by
      apply mul_nonneg
      · rw [sub_nonneg, div_le_one (by positivity)]
        calc (1:ℝ) = 1 * 1 := by ring
          _ ≤ 2 ^ r * dd := mul_le_mul (one_le_pow₀ (by norm_num)) hdd1 zero_le_one (by positivity)
      · have hA : 0 ≤ dd * hh * Tst := mul_nonneg (mul_nonneg (le_of_lt hdd) (le_of_lt hhh)) hTst0
        have hB : 0 ≤ 0.204 * SS * DD := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hSpos)) (le_of_lt hDpos)
        linarith
    have h2 : 0 ≤ 1.007 * zz * DD := by
      have := mul_nonneg hzz (le_of_lt hDpos); linarith [this]
    have hkl : 0 < Real.log (2 * (r:ℝ) * (dK K:ℝ)) := by
      apply Real.log_pos
      have h1 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast H.hr
      have h2 : (1:ℝ) ≤ (dK K:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := ℚ) (M := K))))
      nlinarith
    have h3 : 0 ≤ kumJ K b v σ J := by
      simp only [kumJ]
      have h1 : 0 ≤ 0.044 * (J:ℝ) / Real.log (2 * (r:ℝ) * (dK K:ℝ)) :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hkl)
      exact mul_nonneg (mul_nonneg h1 (le_of_lt hSpos)) (le_of_lt hDpos)
    have h4 : 0 ≤ 0.032 * SS * DD := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hSpos)) (le_of_lt hDpos)
    linarith
  -- ## supports on the finite places
  have hsO : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) => OMg (fun y => w y)) := hsuppO
  have hsA : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) => Real.log (SUPg (fun y => w y))) := hsuppA
  have hs2 : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) => |Real.log (w (inclE φ ρ (2 : K)))|) := hsupp2
  have hsZ : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) => zz * OMg (fun y => w y)) := by
    exact Function.HasFiniteSupport.mul_right (fun _ : NumberField.FinitePlace (EL φ ρ) => zz) hsO
  have hsC : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) => Cc * |Real.log (w (inclE φ ρ (2 : K)))|) := by
    exact Function.HasFiniteSupport.mul_right (fun _ : NumberField.FinitePlace (EL φ ρ) => Cc) hs2
  have hsG : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) => Real.log (w γ)) := by
    rw [Function.HasFiniteSupport]
    refine (NumberField.FinitePlace.hasFiniteMulSupport hg).subset ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, Real.log_one])
  -- ## the per-place bounds in abbreviated form
  have harchlog : ∀ w (hw : w ≠ w0 φ ρ),
      Real.log (w γ) ≤ Real.log (SUPg (fun y => w y)) + (Cst + zz * OMg (fun y => w y)) := by
    intro w hw
    exact harch w hw
  have hfinlog : ∀ w : NumberField.FinitePlace (EL φ ρ),
      Real.log (w γ) ≤ Real.log (SUPg (fun y => w y)) + (zz * OMg (fun y => w y) + Cc * |Real.log (w (inclE φ ρ (2 : K)))|) := by
    intro w
    have h := hfin w
    have e : (Real.log (⨆ lm, w (inclE φ ρ (p lm)))
          + (((|s|:ℤ):ℝ)/2/2^J) * (∑ j, (pDj r (dK K) σ j : ℝ) *
              (if 0 ≤ s then w (inclE φ ρ (α' j)) else (w (inclE φ ρ (α' j)))⁻¹).posLog))
        + 2 * ((J:ℝ)+1) * (acH K b v : ℝ) * ((pD0 r (dK K) σ:ℝ)+1) * |Real.log (w (inclE φ ρ (2:K)))|
        = Real.log (SUPg (fun y => w y)) + (zz * OMg (fun y => w y) + Cc * |Real.log (w (inclE φ ρ (2 : K)))|) := by
      simp only [SUPg, OMg, zz, Cc, hh]
      ring
    rwa [e] at h
  -- ## archimedean sum
  have h1arch : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (w γ))
      ≤ ∑ w ∈ Finset.univ.erase (w0 φ ρ),
          (w.mult : ℝ) * (Real.log (SUPg (fun y => w y)) + (Cst + zz * OMg (fun y => w y))) :=
    Finset.sum_le_sum (fun w hw =>
      mul_le_mul_of_nonneg_left (harchlog w (Finset.mem_erase.mp hw).1) (Nat.cast_nonneg _))
  have h2arch : (∑ w ∈ Finset.univ.erase (w0 φ ρ),
        (w.mult : ℝ) * (Real.log (SUPg (fun y => w y)) + (Cst + zz * OMg (fun y => w y))))
      = ArchS + (SA * Cst + zz * OMarch) := by
    have e1 : (∑ w ∈ Finset.univ.erase (w0 φ ρ),
        (w.mult : ℝ) * (Real.log (SUPg (fun y => w y)) + (Cst + zz * OMg (fun y => w y))))
      = (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (SUPg (fun y => w y)))
        + (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * (Cst + zz * OMg (fun y => w y))) := by
      simp only [mul_add]
      rw [Finset.sum_add_distrib]
    have e2 : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * (Cst + zz * OMg (fun y => w y)))
      = (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Cst)
        + (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * (zz * OMg (fun y => w y))) := by
      simp only [mul_add]
      rw [Finset.sum_add_distrib]
    have e3 : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Cst)
      = (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ)) * Cst := (Finset.sum_mul _ _ _).symm
    have e4 : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * (zz * OMg (fun y => w y)))
      = zz * (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * OMg (fun y => w y)) := by
      have h : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * (zz * OMg (fun y => w y)))
          = ∑ w ∈ Finset.univ.erase (w0 φ ρ), zz * ((w.mult : ℝ) * OMg (fun y => w y)) :=
        Finset.sum_congr rfl (fun w _ => by ring)
      rw [h, ← Finset.mul_sum]
    rw [e1, e2, e3, e4]
  -- ## finite sum
  have h1fin : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (w γ))
      ≤ ∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
          (Real.log (SUPg (fun y => w y)) + (zz * OMg (fun y => w y) + Cc * |Real.log (w (inclE φ ρ (2 : K)))|)) :=
    finsum_le_finsum' hsG (hsA.add (hsZ.add hsC)) (fun w => hfinlog w)
  have hsZC : Function.HasFiniteSupport (fun w : NumberField.FinitePlace (EL φ ρ) =>
      zz * OMg (fun y => w y) + Cc * |Real.log (w (inclE φ ρ (2 : K)))|) := hsZ.add hsC
  have h2fin : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ),
        (Real.log (SUPg (fun y => w y)) + (zz * OMg (fun y => w y) + Cc * |Real.log (w (inclE φ ρ (2 : K)))|)))
      = SupFin + (zz * OMfin + Cc * S2) := by
    rw [finsum_add_distrib hsA hsZC, finsum_add_distrib hsZ hsC,
      ← mul_finsum' (fun w : NumberField.FinitePlace (EL φ ρ) => OMg (fun y => w y)) zz hsO,
      ← mul_finsum' (fun w : NumberField.FinitePlace (EL φ ρ) => |Real.log (w (inclE φ ρ (2 : K)))|) Cc hs2]
  -- ## the C-part
  have hC : (SA * Cst + zz * OMarch) + (zz * OMfin + Cc * S2) ≤ (2:ℝ) ^ r * E := by
    have hb1 : SA * Cst ≤ (2 ^ r * dd - 1) * Cst := mul_le_mul_of_nonneg_right hSAlt hCst0
    have hb2 : zz * (OMarch + OMfin) ≤ zz * (2 ^ r * DD) := mul_le_mul_of_nonneg_left hOmega' hzz
    have hb2' : zz * OMarch + zz * OMfin = zz * (OMarch + OMfin) := by ring
    have hb3 : Cc * S2 = (2:ℝ) ^ r * (2 * ((J:ℝ)+1) * dd * hh * ((pD0 r (dK K) σ : ℝ) + 1) * Real.log 2) := by
      rw [h2sum']
      simp only [Cc]
      ring
    have hCst_eq : Cst = hh * Tst + 0.203 * SS * DD / dd + Real.log NN + 0.007 * zz * DD / dd := by
      have hSne : SS ≠ 0 := ne_of_gt hSpos
      have hdne : dd ≠ 0 := ne_of_gt hdd
      simp only [Cst]
      have h1 : (0.203 + 0.007 * (zz / SS)) * SS * DD / dd
          = 0.203 * SS * DD / dd + 0.007 * zz * DD / dd := by
        field_simp
      rw [h1]
      ring
    have hnum' : (2 ^ r * dd - 1) * (hh * Tst + 0.203 * SS * DD / dd + Real.log NN)
          + (2 ^ r * dd - 1) * (0.007 * zz * DD / dd)
          + (2:ℝ) ^ r * zz * DD
          + (2:ℝ) ^ r * (2 * ((J:ℝ)+1) * dd * hh * ((pD0 r (dK K) σ : ℝ) + 1) * Real.log 2)
          ≤ (2:ℝ) ^ r * E := hnum
    have hkey : (2 ^ r * dd - 1) * Cst + zz * (2 ^ r * DD)
        + (2:ℝ) ^ r * (2 * ((J:ℝ)+1) * dd * hh * ((pD0 r (dK K) σ : ℝ) + 1) * Real.log 2)
        ≤ (2:ℝ) ^ r * E := by
      rw [hCst_eq]
      have hdist : (2 ^ r * dd - 1) * (hh * Tst + 0.203 * SS * DD / dd + Real.log NN + 0.007 * zz * DD / dd)
          = (2 ^ r * dd - 1) * (hh * Tst + 0.203 * SS * DD / dd + Real.log NN)
            + (2 ^ r * dd - 1) * (0.007 * zz * DD / dd) := by ring
      rw [hdist]
      have hzzDD : zz * (2 ^ r * DD) = (2:ℝ) ^ r * zz * DD := by ring
      rw [hzzDD]
      linarith [hnum']
    linarith [hb1, hb2', hb2, hb3, hkey]
  -- ## Liouville + per-place bounds
  have hbound : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (w γ))
      + (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (w γ))
      ≤ (2 ^ r * Height.logHeight p - ((w0 φ ρ).mult : ℝ) * lnp φ p) + (2:ℝ) ^ r * E := by
    have ha : (∑ w ∈ Finset.univ.erase (w0 φ ρ), (w.mult : ℝ) * Real.log (w γ))
        ≤ ArchS + (SA * Cst + zz * OMarch) := le_trans h1arch (le_of_eq h2arch)
    have hb : (∑ᶠ w : NumberField.FinitePlace (EL φ ρ), Real.log (w γ))
        ≤ SupFin + (zz * OMfin + Cc * S2) := le_trans h1fin (le_of_eq h2fin)
    have hc : (SA * Cst + zz * OMarch) + (zz * OMfin + Cc * S2) ≤ (2:ℝ) ^ r * E := hC
    have hd : ArchS + SupFin = 2 ^ r * Height.logHeight p - ((w0 φ ρ).mult : ℝ) * lnp φ p := hsupfull
    linarith [ha, hb, hc, hd]
  -- ## conclusion
  have hMpos : (0:ℝ) < ((w0 φ ρ).mult : ℝ) := by
    exact_mod_cast (NumberField.InfinitePlace.mult_pos (w := w0 φ ρ))
  have hM1 : (1:ℝ) ≤ ((w0 φ ρ).mult : ℝ) := by
    have h : 1 ≤ (w0 φ ρ).mult :=
      Nat.one_le_iff_ne_zero.mpr (ne_of_gt (NumberField.InfinitePlace.mult_pos (w := w0 φ ρ)))
    exact_mod_cast h
  have hLH0 : 0 ≤ Height.logHeight p := Height.logHeight_nonneg p
  have h2r : (0:ℝ) ≤ (2:ℝ) ^ r := by positivity
  have hX : 0 ≤ (2:ℝ) ^ r * (Height.logHeight p + E) := mul_nonneg h2r (add_nonneg hLH0 hE0)
  have hMX : (2:ℝ) ^ r * (Height.logHeight p + E) ≤
      ((w0 φ ρ).mult : ℝ) * ((2:ℝ) ^ r * (Height.logHeight p + E)) := by nlinarith [hM1, hX]
  have hlog : Real.log ‖(γ : ℂ)‖ ≥ lnp φ p - 2 ^ r * (Height.logHeight p + E) := by
    have hMne : ((w0 φ ρ).mult : ℝ) ≠ 0 := ne_of_gt hMpos
    have h1 : ((w0 φ ρ).mult : ℝ) * Real.log ‖(γ : ℂ)‖
        ≥ ((w0 φ ρ).mult : ℝ) * (lnp φ p - 2 ^ r * (Height.logHeight p + E)) := by
      linarith [hliou, hbound, hMX]
    have h2 : ((w0 φ ρ).mult : ℝ) * (lnp φ p - 2 ^ r * (Height.logHeight p + E))
        / ((w0 φ ρ).mult : ℝ) = (lnp φ p - 2 ^ r * (Height.logHeight p + E)) :=
      mul_div_cancel_left₀ _ hMne
    have h3 : ((w0 φ ρ).mult : ℝ) * Real.log ‖(γ : ℂ)‖ / ((w0 φ ρ).mult : ℝ)
        = Real.log ‖(γ : ℂ)‖ := mul_div_cancel_left₀ _ hMne
    rw [← h3, ← h2]
    exact div_le_div_of_nonneg_right h1 hMpos.le
  have hpos : 0 < ‖(γ : ℂ)‖ := by
    rw [norm_pos_iff]
    intro h
    exact hg (Subtype.ext h)
  have hmain : Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p + E)) ≤ ‖(γ : ℂ)‖ :=
    (Real.le_log_iff_exp_le hpos).mp hlog
  have hkey : lnp φ p - 2 ^ r * (Height.logHeight p + E) =
      lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ
        + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J) := by
    simp only [E, zz, dd, hh, SS, DD]
    ring
  rw [hkey] at hmain
  simpa only [hγ] using hmain

/-- BW (17) at level `J` (p. 45–46): for `g(s/2) ≠ 0` (a number in `K' = K(α'^{1/2})`, `[K':K] = 2^r` by the Kummer condition), `2^{-r}{log|g(s/2)| − ln(p)} ≥ −{h(p) + (1 − 1/(2^r d))(dhT* + 0·204SD) + 1·007·2^{-J}|s/2|D} − 0·032SD − kum_J`. Uses `kummer_indep` (degree `2^r d`), the product formula over `K'`, `num_kum`. -/
theorem est17 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (hg : acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) ≠ 0) :
    Real.exp (lnp φ p - 2 ^ r * (Height.logHeight p +
        (1 - 1 / (2 ^ r * (dK K : ℝ))) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * acD K σ + 0.032 * acS K r b v * acD K σ + kumJ K b v σ J)) ≤
      ‖acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ := by

  classical
  have hα'ne : ∀ j, α' j ≠ 0 := fun j => (H.hBH.2.2.1 j).1
  have hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j) := fun j => (H.hBH.2.2.1 j).2
  have hKummer : KummerCond α' := H.hBH.2.2.2.1
  have hρ : ∀ j, rhoC φ α v L j ^ 2 = φ (α' j) := fun j =>
    rhoC_sq (Lm := L) (φ := φ) (α' := α') (α := α) (v := v) hexp j
  haveI hNF : NumberField (EL φ (rhoC φ α v L)) := EL_numberField hρ
  have hmem := est17_acg_mem H J μ t0 t s
  have hg0 : gamE α v L φ b k p J μ t0 t s hmem ≠ 0 := by
    intro h
    apply hg
    have h1 : ((gamE α v L φ b k p J μ t0 t s hmem : EL φ (rhoC φ α v L)) : ℂ) = 0 := by
      rw [h]; simp
    simpa [gamE_coe] using h1
  have hfinrank : (Module.finrank ℚ (EL φ (rhoC φ α v L)) : ℝ) = (2 : ℝ) ^ r * (dK K : ℝ) := by
    rw [est17_finrank hα'ne hρ hKummer]
    push_cast
    ring
  have hheightid : (∑ w : NumberField.InfinitePlace (EL φ (rhoC φ α v L)), (w.mult : ℝ) *
        Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm))))
      + (∑ᶠ w : NumberField.FinitePlace (EL φ (rhoC φ α v L)),
          Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm))))
      = Height.logHeight (fun lm => inclE φ (rhoC φ α v L) (p lm)) :=
    est15_height_id _ (by
      intro h
      apply H.hp0
      funext lm
      have h1 : inclE φ (rhoC φ α v L) (p lm) = 0 := congrFun h lm
      exact (inclE φ (rhoC φ α v L)).injective (by simpa using h1))
  have hheight := est17_height_ext_local hα'ne hρ hKummer p
  have h2sum := est17_finsum_log_two hα'ne hρ hKummer
  obtain ⟨hsupA, hOmg, h2supp, -⟩ := est17_fin_supports (K := K) (φ := φ) (α := α)
    (b := b) (k := k) (v := v) (L := L) (α' := α') (σl := σ) H.hp0 s J
  have hslack : (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Height.logHeight₁ (α' j)) ≤ acD K σ :=
    (num_est15_slacks H 0).2.1
  have hOmega : (∑ w ∈ Finset.univ.erase (w0 φ (rhoC φ α v L)), (w.mult : ℝ) *
        (∑ j, (pDj r (dK K) σ j : ℝ) *
          (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
             else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog))
      + (∑ᶠ w : NumberField.FinitePlace (EL φ (rhoC φ α v L)),
          ∑ j, (pDj r (dK K) σ j : ℝ) *
            (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
               else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog)
      ≤ (2 : ℝ) ^ r * acD K σ := by
    have hbase := est17_Omega_sum (K := K) (r := r) (φ := φ) (ρ := rhoC φ α v L) (α' := α') (σl := σ) hα'ne s
    have h1 : (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
        Height.logHeight₁ (inclE φ (rhoC φ α v L) (α' j)))
        = (2 : ℝ) ^ r * (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Height.logHeight₁ (α' j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [est17_height_ext1 hα'ne hρ hKummer (α' j)]
        ring)
    rw [h1] at hbase
    exact le_trans hbase (mul_le_mul_of_nonneg_left hslack (by positivity))
  have hnum := est17_num2 H J Tst hTst s
  have hsup_pos_of : ∀ w : NumberField.InfinitePlace (EL φ (rhoC φ α v L)),
      0 < ⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)) := by
    intro w
    obtain ⟨lm₀, hl₀⟩ := Function.ne_iff.mp H.hp0
    refine lt_of_lt_of_le ?_ (le_ciSup_of_le (Finite.bddAbove_range _) lm₀ le_rfl)
    exact (NumberField.InfinitePlace.pos_iff (w := w)).mpr
      (fun h => hl₀ ((inclE φ (rhoC φ α v L)).injective (by simpa using h)))
  have hsup_pos_fin : ∀ w : NumberField.FinitePlace (EL φ (rhoC φ α v L)),
      0 < ⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)) := by
    intro w
    obtain ⟨lm₀, hl₀⟩ := Function.ne_iff.mp H.hp0
    refine lt_of_lt_of_le ?_ (le_ciSup_of_le (Finite.bddAbove_range _) lm₀ le_rfl)
    exact (NumberField.FinitePlace.pos_iff (w := w)).mpr
      (fun h => hl₀ ((inclE φ (rhoC φ α v L)).injective (by simpa using h)))
  have harch : ∀ w (hw : w ≠ w0 φ (rhoC φ α v L)),
      Real.log (w (gamE α v L φ b k p J μ t0 t s hmem)) ≤
        Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)))
        + ((acH K b v : ℝ) * Tst
          + (0.203 + 0.007 * ((((|s| : ℤ) : ℝ) / 2 / 2 ^ J) / acS K r b v))
              * acS K r b v * acD K σ / (dK K : ℝ)
          + Real.log ((acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
              * ∏ j, ((pDj r (dK K) σ j : ℝ) + 1))
          + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σ j : ℝ) *
              (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
                 else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog) := by
    intro w hw
    have hb := est17_arch H J μ Tst hTst t0 t ht s hmem w hw
    have hwg : 0 < w (gamE α v L φ b k p J μ t0 t s hmem) :=
      (NumberField.InfinitePlace.pos_iff (w := w)).mpr hg0
    have h1 := Real.log_le_log hwg hb
    rwa [Real.log_mul (ne_of_gt (hsup_pos_of w)) (Real.exp_ne_zero _), Real.log_exp] at h1
  have hfin : ∀ w : NumberField.FinitePlace (EL φ (rhoC φ α v L)),
      Real.log (w (gamE α v L φ b k p J μ t0 t s hmem)) ≤
        Real.log (⨆ lm, w (inclE φ (rhoC φ α v L) (p lm)))
        + (((|s| : ℤ) : ℝ) / 2 / 2 ^ J) * ∑ j, (pDj r (dK K) σ j : ℝ) *
            (if 0 ≤ s then w (inclE φ (rhoC φ α v L) (α' j))
               else (w (inclE φ (rhoC φ α v L) (α' j)))⁻¹).posLog
        + 2 * ((J : ℝ) + 1) * (acH K b v : ℝ) * ((pD0 r (dK K) σ : ℝ) + 1)
            * |Real.log (w (inclE φ (rhoC φ α v L) (2 : K)))| := by
    intro w
    have hb := est17_fin H J μ Tst hTst t0 t ht s hmem w
    have hwg : 0 < w (gamE α v L φ b k p J μ t0 t s hmem) :=
      (NumberField.FinitePlace.pos_iff (w := w)).mpr hg0
    have h1 := Real.log_le_log hwg hb
    rw [Real.log_mul (ne_of_gt (hsup_pos_fin w)) (Real.exp_ne_zero _), Real.log_exp] at h1
    rw [← add_assoc] at h1
    exact h1
  exact est17_core H J μ Tst t0 t ht s (gamE α v L φ b k p J μ t0 t s hmem) rfl hg0
    hfinrank hheightid hheight hOmega h2sum hOmg hsupA h2supp hnum harch hfin

end Work.BW

end

/- SOURCE: Submission.Work.BW.est_f_ge_half_g_half_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Arithmetic core of the half-step estimate `est_f_ge_half_g_half_arith` (BW §19,
descent level `J`, half-integer points).  The exponential inequality is reduced — by taking
logarithms, i.e. multiplying `Real.exp u` by `2 = Real.exp (Real.log 2)` — to the linear
inequality `u + log 2 ≤ v`, which is closed by explicitly expanding the two composite
factors and combining the stated bounds with `2^r ≥ 4`.

After expansion the two `h·Tst` contributions cancel (`(2^r − 1/d)·d·h·Tst − h·Tst` against
the `+ h·Tst` of the left side), leaving the margin `(2·022 − 2·965·2^r) SD ≤ 0`. -/
theorem est_f_ge_half_g_half_arith {A d h S D Tst Hp kumJ ss : ℝ} {r J : ℕ}
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hS : 0 < S) (hD : 0 ≤ D) (hss0 : 0 ≤ ss)
    (hTs : d * h * Tst ≤ 0.735 * S * D)
    (hHp : Hp ≤ 0.85 * S * D)
    (hss : ss / 2 / 2 ^ J ≤ 2 * S)
    (hkum : kumJ ≤ 2.2 * S * D)
    (hSD : Real.log 2 ≤ 0.001 * S * D) :
    Real.exp (A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 / 2 ^ J) / S - 9 * 2 ^ r) * S * D) * 2
      ≤ Real.exp (A - 2 ^ r * (Hp + (1 - 1 / (2 ^ r * d)) * (d * h * Tst + 0.204 * S * D) +
          1.007 * (ss / 2 / 2 ^ J) * D + 0.032 * S * D + kumJ)) := by
  have hdpos : (0:ℝ) < d := by linarith
  have hdne : d ≠ 0 := ne_of_gt hdpos
  have hSne : S ≠ 0 := ne_of_gt hS
  have h2r4 : (4:ℝ) ≤ (2:ℝ)^r := by
    have h : (2:ℝ)^2 ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
    norm_num at h; exact h
  have h2rne : (2:ℝ)^r ≠ 0 := by positivity
  have h1dle : 1/d ≤ 1 := by rw [div_le_iff₀ hdpos]; linarith
  have hSD0 : (0:ℝ) ≤ S * D := mul_nonneg (le_of_lt hS) hD
  have h1dSD : (1/d) * (S*D) ≤ S*D := by
    have h := mul_le_mul_of_nonneg_right h1dle hSD0
    simpa using h
  have hzD : (ss / 2 / 2^J) * D ≤ (2 * S) * D := mul_le_mul_of_nonneg_right hss hD
  -- Expand the coefficient product, cancelling the `S` against the division by `S`.
  have hterm : (0.205 * (1 / d) + 1.01 * (ss / 2 / 2 ^ J) / S - 9 * 2 ^ r) * S * D
      = 0.205 * (1/d) * (S*D) + 1.01 * (ss/2/2^J) * D - 9 * (2:ℝ)^r * (S*D) := by
    have hSdiv : 1.01 * ((ss / 2 / 2^J) / S) * S * D = 1.01 * (ss/2/2^J) * D := by
      field_simp
    calc (0.205 * (1 / d) + 1.01 * (ss / 2 / 2 ^ J) / S - 9 * 2 ^ r) * S * D
        = 0.205 * (1/d) * S * D + 1.01 * ((ss/2/2^J)/S) * S * D - 9 * (2:ℝ)^r * S * D := by ring
      _ = 0.205 * (1/d) * (S*D) + 1.01 * (ss/2/2^J) * D - 9 * (2:ℝ)^r * (S*D) := by rw [hSdiv]; ring
  -- Distribute the common factor `2^r` over the bracket; `2^r·(1 - 1/(2^r d)) = 2^r - 1/d`
  -- produces the `- h·Tst` piece that cancels the left-hand `+ h·Tst`.
  have hQexpand : (2:ℝ)^r * (Hp + (1 - 1 / ((2:ℝ)^r * d)) * (d * h * Tst + 0.204 * S * D) +
          1.007 * (ss / 2 / 2^J) * D + 0.032 * S * D + kumJ)
      = (2:ℝ)^r * Hp
        + ((2:ℝ)^r * d * h * Tst - h * Tst + 0.204 * (2:ℝ)^r * (S*D) - 0.204 * (1/d) * (S*D))
        + 1.007 * (2:ℝ)^r * (ss/2/2^J) * D
        + 0.032 * (2:ℝ)^r * (S*D)
        + (2:ℝ)^r * kumJ := by
    field_simp
    ring
  have hmain : A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 / 2 ^ J) / S - 9 * 2 ^ r) * S * D
        + Real.log 2
      ≤ A - 2 ^ r * (Hp + (1 - 1 / (2 ^ r * d)) * (d * h * Tst + 0.204 * S * D) +
          1.007 * (ss / 2 / 2 ^ J) * D + 0.032 * S * D + kumJ) := by
    rw [hterm, hQexpand]
    nlinarith [hTs, hHp, hkum, hSD, h1dSD, hzD, h2r4, hSD0]
  calc Real.exp (A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 / 2 ^ J) / S - 9 * 2 ^ r) * S * D) * 2
      = Real.exp (A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 / 2 ^ J) / S - 9 * 2 ^ r) * S * D
          + Real.log 2) := by
        conv_rhs => rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ Real.exp (A - 2 ^ r * (Hp + (1 - 1 / (2 ^ r * d)) * (d * h * Tst + 0.204 * S * D) +
          1.007 * (ss / 2 / 2 ^ J) * D + 0.032 * S * D + kumJ)) := Real.exp_le_exp.mpr hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.est_f_ge_half_g -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, fix round 21:05). Your node is `est_f_ge_half_g`, a new helper (see FIXES_2105.md below). Definitions: Submission.Work.BW.DefsAC. Import proved siblings (est_gamma, …); do not reprove them.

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

## 2. H326 (`est22`): "(22) would not follow from (18) as stated, so it is mis-stated"

### Verdict

`est22` is **correctly stated**. H326's planned route is wrong: (22) is **not** derived from (18)
in BW. The docstring says "from the §17 bound for `f_m(l)` and `est17`".

### The route (BW p. 49–50)

* **Upper bound.** Use the §17 bound
  `log|f_m(l)| ≤ ln p + hT* + (0·282/d + 1·01·2^{-J}|l|/S − 9·2^r)SD`.
  This is **exactly the live node `est21_l`** (H325's child). `est22` should import it rather than
  reprove it. H326's planned `est22_upper` duplicates it.
* **Lower bound.** Use (17) (`est17`):
  `log|g(s/2)| ≥ ln p − 2^r{h(p) + (1 − 1/(2^rd))(dhT* + 0·204SD) + 1·007·2^{-J}|s/2|D + 0·032SD + kum_J}`.
* **Bridge.** Use `|g(s/2)| ≤ 2|f(s/2)|`, the new helper `est_f_ge_half_g`.

### Arithmetic check

Subtract the lower bound from the upper bound and add `log 2`.

**`hT*` terms.** `hT* + (2^r − 1/d)dhT* − hT* = 2^r dhT*`.

**`SD` terms.**
* `0·282/d − 9·2^r + 2^r(0·85 + 0·204 + 0·032) − 0·204/d = −7·914·2^r + 0·078/d`.
* This is `≤ −7·893·2^r − (log 2)/SD` for every `r ≥ 2`, since `0·021·2^r ≥ 0·084 > 0·078`.
* Here `h(p) ≤ 0·85SD` is (12).

**`|l|` term.** `1·01·2^{-J}|l|D = 2^r·1·01·2^{-J}(|l|/2^r)D`.

**`|s|` term.** `2^r·1·007 ≤ 2^r·1·01`.

**`kum_J`.** It carries through unchanged.

So (22) holds exactly as stated.

### New helper node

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

/-- Norm/`exp` glue. If `‖v−w‖ ≤ e^B`, `e^E ≤ ‖w‖` and `2e^B ≤ e^E`, then `‖w‖ ≤ 2‖v‖`:
`‖w‖ ≤ ‖v−w‖ + ‖v‖ ≤ e^B + ‖v‖` while `e^B ≤ e^E/2 ≤ ‖w‖/2`, so `‖w‖/2 ≤ ‖v‖`. This is the
first step of `est16_glue` (`h2`, `h4`), isolated because `est_f_ge_half_g` needs it twice. -/
theorem g_le_two_f {B E : ℝ} {v w : ℂ}
    (h14 : ‖v - w‖ ≤ Real.exp B) (h15 : Real.exp E ≤ ‖w‖)
    (hα : Real.exp B * 2 ≤ Real.exp E) :
    ‖w‖ ≤ 2 * ‖v‖ := by
  have hα' : Real.exp B ≤ Real.exp E / 2 := by linarith
  have hw : ‖w‖ ≤ Real.exp B + ‖v‖ := by
    have h1 : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
      calc ‖w‖ = ‖(w - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
    rw [norm_sub_rev w v] at h1
    linarith
  linarith

/-- BW §15 p. 45 and p. 46 (`|f(s)| > ½|g(s)|` and `|f(s/2)| > ½|g(s/2)|`), at descent level `J ≤ I`: for integer `s` with `2^{-J}|s| ≤ 2^r S`, `|g(s)| ≤ 2|f(s)|`; for `2^{-J}|s| ≤ 4S`, `|g(s/2)| ≤ 2|f(s/2)|`. Trivial if `g = 0`; otherwise `est14` gives `|f − g| ≤ exp(ln p − (9·2^r − 5)SD)` (resp. `− (9·2^r − 3)SD`), while `est15` (resp. `est17`) with (12) and `kum_J ≤ 2·2SD` gives `|g| ≥ exp(ln p − (1·007·2^r + 4)SD)` (resp. `exp(ln p − 6·04·2^r SD)`). Shared step of `est16`, `est18`, `est21`, `est22`. -/
theorem est_f_ge_half_g {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ) :
    (((|s| : ℤ) : ℝ) / 2 ^ J ≤ 2 ^ r * acS K r b v →
        ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ ≤ 2 * ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖) ∧
      (((|s| : ℤ) : ℝ) / 2 ^ J ≤ 4 * acS K r b v →
        ‖acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖ ≤
          2 * ‖acf φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2)‖) := by

  classical
  have hr : 2 ≤ r := H.hr
  have hdNat : 1 ≤ dK K :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Module.finrank_pos)
  have hdR : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hdNat
  have h19 : 19 ≤ acH K b v := (acH_lower H).1
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hlog2rd : 0 < Real.log (2 * r * (dK K : ℝ)) := log_2rd_pos hr hdNat
  have hDpos : 0 < acD K σ := pD_pos hr hdNat σ hσ
  have hD0 : 0 ≤ acD K σ := le_of_lt hDpos
  have hSpos : 0 < acS K r b v := by
    have h1 : 0 < pS r (dK K) (acH K b v) := by
      rw [pS]
      have : 0 < acH K b v := by omega
      positivity
    exact_mod_cast h1
  have hTs : (dK K : ℝ) * (acH K b v : ℝ) * Tst ≤ 0.735 * acS K r b v * acD K σ := by
    have h1 := (num_T hr hdNat h19 σ hσ).2.2.1
    have h2 : Tst ≤ (pT r (dK K) σ : ℝ) := hTst
    have h3 : (0 : ℝ) ≤ (dK K : ℝ) * (acH K b v : ℝ) := by positivity
    calc (dK K : ℝ) * (acH K b v : ℝ) * Tst
        ≤ (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ ≤ 0.735 * acS K r b v * acD K σ := h1
  have hHp : Height.logHeight p ≤ 0.85 * acS K r b v * acD K σ := H.hp12
  have hSD : Real.log 2 ≤ 0.001 * acS K r b v * acD K σ := (num_kum hr hdNat h19 σ hσ J).2.2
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
          rw [div_le_iff₀ hlog2rd]
          nlinarith [hJle]
      _ = 2.2 * acS K r b v * acD K σ := by ring
  have hss0 : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg s
  constructor
  · intro hs
    by_cases hg : acg φ α b k L ι v σ p J μ t0 t (s : ℂ) = 0
    · rw [hg, norm_zero]; positivity
    · have h14 := est14 H J hJ μ Tst hTst t0 t ht (s : ℂ)
      have h15 := est15 H J μ Tst hTst t0 t ht s hg
      have hnrm : ‖((s : ℤ) : ℂ)‖ = ((|s| : ℤ) : ℝ) := by simp
      rw [hnrm] at h14
      have harith := est16_half_arith (A := lnp φ p) (h := (acH K b v : ℝ)) (d := (dK K : ℝ))
        (ss := ((|s| : ℤ) : ℝ)) (S := acS K r b v) (D := acD K σ)
        (Tst := Tst) (Hp := Height.logHeight p) (kumJ := kumJ K b v σ J) (r := r) (J := J)
        hr hdR hSpos hD0 hss0 hTs hHp hs hkum hSD
      exact g_le_two_f h14 h15 harith
  · intro hs
    by_cases hg : acg φ α b k L ι v σ p J μ t0 t ((s : ℂ) / 2) = 0
    · rw [hg, norm_zero]; positivity
    · have h14 := est14 H J hJ μ Tst hTst t0 t ht ((s : ℂ) / 2)
      have h17 := est17 H J μ Tst hTst t0 t ht s hg
      have hnrm : ‖((s : ℂ) / 2)‖ = ((|s| : ℤ) : ℝ) / 2 := by
        rw [norm_div]
        have h1 : ‖(s : ℂ)‖ = ((|s| : ℤ) : ℝ) := by simp
        rw [h1]
        norm_num
      rw [hnrm] at h14
      have hss2 : ((|s| : ℤ) : ℝ) / 2 / 2 ^ J ≤ 2 * acS K r b v := by
        have hdd : ((|s| : ℤ) : ℝ) / 2 / 2 ^ J = (((|s| : ℤ) : ℝ) / 2 ^ J) / 2 := by
          rw [div_div, div_div, mul_comm]
        rw [hdd]
        linarith
      have harith := est_f_ge_half_g_half_arith (A := lnp φ p) (h := (acH K b v : ℝ))
        (d := (dK K : ℝ)) (ss := ((|s| : ℤ) : ℝ)) (S := acS K r b v) (D := acD K σ)
        (Tst := Tst) (Hp := Height.logHeight p) (kumJ := kumJ K b v σ J) (r := r) (J := J)
        hr hdR hSpos hD0 hss0 hTs hHp hss2 hkum hSD
      exact g_le_two_f h14 h17 harith


end Work.BW

end

/- SOURCE: Submission.Work.BW.est21 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### `est21` (BW (21), §17 p. 47–50, level `J`)

The analytic core of (21) — BW's "desired estimate for `f^{(t)}(l)`" — is the sibling
`Submission.Work.BW.est21_l`; the present file supplies the assembly with `est15` (via
`est_f_ge_half_g`, the `|f| ≥ ½|g|` step) and the numerical bookkeeping
(`acH_lower`, `sigma_ge`, `num_T`, `num_D_lower`). -/

namespace Work.BW

open Complex

/-- `d = [K:ℚ] ≥ 1`. -/
lemma est21_one_le_dK (K : Type*) [Field K] [NumberField K] : 1 ≤ dK K := by
  have h := Module.finrank_pos (R := ℚ) (M := K)
  show 1 ≤ Module.finrank ℚ K
  omega

/-- `D > 0` (from `σ_j ≥ 1/d` and `r ≥ 2`). -/
lemma acD_pos {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) : 0 < acD K σ := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := est21_one_le_dK K
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have h := (num_D_lower hr hd σ hσ).1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    apply Real.log_pos
    have h2r : (2:ℝ) * 2 ≤ 2 * (r:ℝ) := by linarith
    have h4 : (2:ℝ) * 2 * 1 ≤ (2 * (r:ℝ)) * (dK K:ℝ) :=
      mul_le_mul h2r hd1 (by norm_num) (by linarith)
    linarith
  have hpos : 0 < 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ) := by
    have h1 : (0:ℝ) < (r:ℝ) := by linarith
    positivity
  have hmain : 0 < 2 * (r : ℝ) ^ r * 32 ^ (r + 1) * (dK K : ℝ)
      * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := mul_pos hpos hlog
  linarith

/-- `D = acD K σ ≥ 262144 = 2·2^2·32^3·1·1` (from `num_D_lower`, `log(2rd) ≥ 1`). -/
lemma acD_ge {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) : (262144 : ℝ) ≤ acD K σ := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := est21_one_le_dK K
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hD := (num_D_lower hr hd σ hσ).1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by linarith
  have hrr : (4 : ℝ) ≤ (r : ℝ) ^ r := by
    calc (4:ℝ) = (2:ℝ)^2 := by norm_num
      _ ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hr2 2
      _ ≤ (r:ℝ)^r := pow_le_pow_right₀ hr1 hr
  have h32 : (32768 : ℝ) ≤ (32:ℝ)^(r+1) := by
    calc (32768:ℝ) = (32:ℝ)^3 := by norm_num
      _ ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog1 : (1:ℝ) ≤ Real.log (2 * (r:ℝ) * (dK K:ℝ)) := by
    have h4 : Real.exp 1 ≤ 2 * (r:ℝ) * (dK K:ℝ) := by
      have h2r : (2:ℝ) * 2 ≤ 2 * (r:ℝ) := by linarith
      have h41 : (2:ℝ) * 2 * 1 ≤ (2 * (r:ℝ)) * (dK K:ℝ) :=
        mul_le_mul h2r hd1 (by norm_num) (by linarith)
      have := Real.exp_one_lt_three
      linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (r:ℝ) * (dK K:ℝ)) := Real.log_le_log (Real.exp_pos 1) h4
  have h2 : (0:ℝ) < 2 * (r:ℝ) * (dK K:ℝ) := by positivity
  have hB : (0:ℝ) ≤ (r:ℝ)^r := by positivity
  have hD32 : (0:ℝ) ≤ (32:ℝ)^(r+1) := by positivity
  have hAB : 4 * 32768 ≤ (r:ℝ)^r * (32:ℝ)^(r+1) :=
    mul_le_mul hrr h32 (by norm_num) hB
  have hAB' : (0:ℝ) ≤ (r:ℝ)^r * (32:ℝ)^(r+1) := mul_nonneg hB hD32
  have hABd : 4 * 32768 * 1 ≤ (r:ℝ)^r * (32:ℝ)^(r+1) * (dK K:ℝ) :=
    mul_le_mul hAB hd1 (by norm_num) hAB'
  have h1 : (262144:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (dK K:ℝ) := by linarith
  have hprod : 262144 ≤ 2 * (r:ℝ)^r * 32^(r+1) * (dK K:ℝ)
      * Real.log (2 * (r:ℝ) * (dK K:ℝ)) := by nlinarith [h1, hlog1, h2]
  linarith

/-- `‖(s : ℂ)‖ = |s|` as a real number. -/
lemma norm_intCast_eq (s : ℤ) : ‖(s : ℂ)‖ = ((|s| : ℤ) : ℝ) := by
  rw [Complex.norm_intCast]
  simp

/-- `log 2 ≤ 0.001·S·D` (BW §15: `log 2` is absorbed in the `1.133`). -/
lemma log_two_le_SD {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) :
    Real.log 2 ≤ 0.001 * (acS K r b v * acD K σ) := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := est21_one_le_dK K
  have hh : 19 ≤ acH K b v := (acH_lower H).1
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hSge : (608 : ℝ) ≤ acS K r b v :=
    (num_T (r := r) (d := dK K) (h := acH K b v) hr hd hh σ hσ).2.2.2
  have hDge : (262144 : ℝ) ≤ acD K σ := acD_ge H
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hmul : (608:ℝ) * 262144 ≤ acS K r b v * acD K σ := by
    have h := mul_le_mul hSge hDge (by norm_num : (0:ℝ) ≤ 262144) (by linarith)
    linarith
  nlinarith

/-- `kumJ ≤ 2.2·S·D` (BW p. 59: `J ≤ 50 log(2rd)`). -/
lemma kumJ_le_two {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) :
    kumJ K b v σ J ≤ 2.2 * acS K r b v * acD K σ := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := est21_one_le_dK K
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    apply Real.log_pos
    have h2r : (2:ℝ) * 2 ≤ 2 * (r:ℝ) := by linarith
    have h4 : (2:ℝ) * 2 * 1 ≤ (2 * (r:ℝ)) * (dK K:ℝ) :=
      mul_le_mul h2r hd1 (by norm_num) (by linarith)
    linarith
  have hpI : (pI r (dK K) : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) := by
    rw [pI]
    exact Nat.floor_le (by positivity)
  have hJle : (J : ℝ) ≤ 50 * Real.log (2 * (r : ℝ) * (dK K : ℝ)) :=
    le_trans (by exact_mod_cast hJ) hpI
  have hk : 0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ)) ≤ 2.2 := by
    rw [div_le_iff₀ hlog]; nlinarith
  have hSD : 0 ≤ acS K r b v * acD K σ := by
    have hD := acD_pos H
    have hS : 0 ≤ acS K r b v := by
      simp only [acS, pS]; positivity
    positivity
  have hdef : kumJ K b v σ J
      = (0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ))) * (acS K r b v * acD K σ) := by
    unfold kumJ
    push_cast
    ring
  rw [hdef]
  calc (0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ))) * (acS K r b v * acD K σ)
      ≤ 2.2 * (acS K r b v * acD K σ) := mul_le_mul_of_nonneg_right hk hSD
    _ = 2.2 * acS K r b v * acD K σ := by ring

/-- BW (15)/(16)-style lower bound at level `J` for `f` (not `g`) at an integer `s`: the (15)
bound with `acg` replaced by `acf` and an extra factor `e^{-0.001·SD}` (which absorbs `log 2`).
From `est15` (`exp(lnp − A) ≤ ‖g(s)‖`), `est_f_ge_half_g` (`‖g(s)‖ ≤ 2‖f(s)‖`) and
`log 2 ≤ 0.001·SD` (`log_two_le_SD`). -/
lemma est21_fs {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (hs : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 2 ^ r * acS K r b v)
    (hg : acg φ α b k L ι v σ p J μ t0 t (s : ℂ) ≠ 0) :
    Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
        ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
      + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)
      - 0.001 * acS K r b v * acD K σ) ≤ ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
  have hlog2 : Real.log 2 ≤ 0.001 * (acS K r b v * acD K σ) := log_two_le_SD H
  have h15 := est15 H J μ Tst hTst t0 t ht s hg
  have hhalf := (est_f_ge_half_g H J hJ μ Tst hTst t0 t ht s).1 hs
  have hsfac : Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)
      - 0.001 * acS K r b v * acD K σ)
      = Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J))
        * Real.exp (-(0.001 * acS K r b v * acD K σ)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have h2exp : 2 * Real.exp (-(0.001 * acS K r b v * acD K σ)) ≤ 1 := by
    have h1 : Real.exp (-(0.001 * acS K r b v * acD K σ)) ≤ Real.exp (-(Real.log 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(Real.log 2)) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      norm_num
    linarith
  have hnn : (0:ℝ) ≤ ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := norm_nonneg _
  calc Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)
      - 0.001 * acS K r b v * acD K σ)
      = Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J))
        * Real.exp (-(0.001 * acS K r b v * acD K σ)) := hsfac
    _ ≤ ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
          * Real.exp (-(0.001 * acS K r b v * acD K σ)) :=
        mul_le_mul_of_nonneg_right h15 (Real.exp_pos _).le
    _ ≤ (2 * ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖)
          * Real.exp (-(0.001 * acS K r b v * acD K σ)) :=
        mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
    _ = ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
          * (2 * Real.exp (-(0.001 * acS K r b v * acD K σ))) := by ring
    _ ≤ ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left h2exp hnn
    _ = ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by ring

/-- BW (21) at level `J` (§17, p. 47–50; p. 58): if `g(l;t') = 0` for all `|t'| ≤ T'+T''`, then for `|t| ≤ T''`, `m ≤ T'` and integer `s` with `2^{-J}|s| ≤ 2^rS`, `g(s;t) ≠ 0`: `log|f_m(l)/f(s)| ≤ dhT* + (1·133 − 9·2^r)SD + 1·01·2^{-J}(|l|+|s|)D + kum_J`. Chain: `iteratedDeriv_fAt`, `ellM_eq_sum_derVec`, `derVec_mem_span_iota`, `applyDer_Qdesc_span` (so `g^{(t')}(l;t'') = 0`), the `f − g` comparison with 0·226, 0·255, 0·282 (`num_17`), then (12), (15). -/
theorem est21 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ)
    (hTst : Tst ≤ acT K σ) (Tp Tpp : ℝ) (hTp : 0 ≤ Tp) (hsum : Tp + Tpp ≤ Tst) (l : ℂ)
    (hvan : ∀ (t0' : ℕ) (t' : Fin (r - 1) → ℕ), ((t0' + ∑ m, t' m : ℕ) : ℝ) ≤ Tp + Tpp →
      acg φ α b k L ι v σ p J μ t0' t' l = 0)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tpp) (m : ℕ)
    (hm : (m : ℝ) ≤ Tp) (s : ℤ) (hs : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 2 ^ r * acS K r b v)
    (hg : acg φ α b k L ι v σ p J μ t0 t (s : ℂ) ≠ 0) :
    ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖ ≤ ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ *
      Real.exp ((dK K : ℝ) * (acH K b v : ℝ) * Tst + (1.133 - 9 * 2 ^ r) * acS K r b v * acD K σ +
        1.01 * ((‖l‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J) := by
  have hd : 1 ≤ dK K := est21_one_le_dK K
  have hord : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst := by linarith
  have hL := est21_l H J hJ μ Tst hTst Tp Tpp hTp hsum l hvan t0 t ht m hm
  have hR := est21_fs H J hJ μ Tst hTst t0 t hord s hs hg
  by_cases hzero : ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖ = 0
  · rw [hzero]; positivity
  · have hposL : 0 < ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hposR : 0 < ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ :=
      lt_of_lt_of_le (Real.exp_pos _) hR
    have hlogL : Real.log ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
        ≤ lnp φ p + (acH K b v : ℝ) * Tst + 0.282 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ
          + 1.01 * (‖l‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ := by
      have h := Real.log_le_log hposL hL
      rwa [Real.log_exp] at h
    have hlogR : lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)
        - 0.001 * acS K r b v * acD K σ
        ≤ Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
      have h := Real.log_le_log (Real.exp_pos _) hR
      rwa [Real.log_exp] at h
    have hSDnn : (0 : ℝ) ≤ acS K r b v * acD K σ := by
      have h1 : (0 : ℝ) ≤ acS K r b v := by simp only [acS, pS]; positivity
      have h2 : (0 : ℝ) ≤ acD K σ := le_of_lt (acD_pos H)
      positivity
    have h1d : 1 / (dK K : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hd
    have h204 : 0.204 * (1 - 1 / (dK K : ℝ)) + 0.282 * (1 / (dK K : ℝ)) + 0.001 ≤ 0.283 := by
      linarith [h1d]
    have hid : (acH K b v : ℝ) * Tst + (1 - 1 / (dK K : ℝ)) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst)
        = (dK K : ℝ) * (acH K b v : ℝ) * Tst := by
      field_simp
      ring
    have hsplit : ‖l‖ / 2 ^ J + ((|s| : ℤ) : ℝ) / 2 ^ J
        = (‖l‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J := by ring
    have hwz : 1.01 * (‖l‖ / 2 ^ J) * acD K σ
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ
        ≤ 1.01 * ((‖l‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ := by
      have hDnn : (0:ℝ) ≤ acD K σ := le_of_lt (acD_pos H)
      have hwnn : (0:ℝ) ≤ ‖l‖ / 2 ^ J := by positivity
      have hznn : (0:ℝ) ≤ ((|s| : ℤ) : ℝ) / 2 ^ J := by positivity
      nlinarith [hsplit, hDnn, hwnn, hznn]
    have hkey : Real.log ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
        - Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
        ≤ (dK K : ℝ) * (acH K b v : ℝ) * Tst + (1.133 - 9 * 2 ^ r) * acS K r b v * acD K σ
          + 1.01 * ((‖l‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J := by
      have hmid : Real.log ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
          - Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
          ≤ ((acH K b v : ℝ) * Tst + 0.282 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ
              + 1.01 * (‖l‖ / 2 ^ J) * acD K σ - 9 * 2 ^ r * acS K r b v * acD K σ)
            + (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
                ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
              + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)
            + 0.001 * acS K r b v * acD K σ := by
        linarith [hlogL, hlogR]
      have hh : Height.logHeight p ≤ 0.85 * (acS K r b v * acD K σ) := by
        have := H.hp12
        linarith
      have h101 : (1.007:ℝ) ≤ 1.01 := by norm_num
      nlinarith [hmid, h204, hid, hwz, hh, hSDnn, h101]
    calc ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
        = Real.exp (Real.log ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖) :=
          (Real.exp_log hposL).symm
      _ = Real.exp (Real.log ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
            - Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
            + Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖) := by ring_nf
      _ = Real.exp (Real.log ‖taylorC (acf φ α b k L ι v σ p J μ t0 t) m l‖
            - Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖)
          * Real.exp (Real.log ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖) :=
          Real.exp_add _ _
      _ ≤ Real.exp ((dK K : ℝ) * (acH K b v : ℝ) * Tst + (1.133 - 9 * 2 ^ r) * acS K r b v * acD K σ
            + 1.01 * ((‖l‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J)
          * ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
          rw [Real.exp_log hposR]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkey) (norm_nonneg _)
      _ = ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
          * Real.exp ((dK K : ℝ) * (acH K b v : ℝ) * Tst + (1.133 - 9 * 2 ^ r) * acS K r b v * acD K σ
            + 1.01 * ((‖l‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprod_real_le -/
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

/-! ### Helper lemmas for `bprod_real_le`

Writing the Blaschke factor on the real axis, pairing `k` with `-k`. -/

/-- `bfac` on the real axis, as a cast of a real number. -/
lemma bfac_ofReal (R : ℝ) (k : ℤ) (x : ℝ) :
    bfac R k (x:ℂ) = ((R*(x - (k:ℝ))/(R^2 - (k:ℝ)*x) : ℝ) : ℂ) := by
  unfold bfac; push_cast; ring

/-- The algebraic core of the pairing bound: for `x², k² ≤ R²`,
`R⁴| x² - k² | ≤ max(x²,k²)(R⁴ - k²x²)`. -/
lemma pair_core (x k R : ℝ) (hx : x^2 ≤ R^2) (hk : k^2 ≤ R^2) :
    R^4 * |x^2 - k^2| ≤ max (x^2) (k^2) * (R^4 - k^2*x^2) := by
  have hx0 : 0 ≤ x^2 := sq_nonneg x
  have hk0 : 0 ≤ k^2 := sq_nonneg k
  rcases le_total (x^2) (k^2) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    have hk4 : (k^2)^2 ≤ (R^2)^2 := pow_le_pow_left₀ hk0 hk 2
    nlinarith [hk4, sq_nonneg x]
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    have hx4 : (x^2)^2 ≤ (R^2)^2 := pow_le_pow_left₀ hx0 hx 2
    nlinarith [hx4, sq_nonneg k]

/-- Pairing `k` with `-k`: `|β(x;k)β(x;−k)| ≤ (max(|x|,|k|)/R)²`. -/
lemma pair_aux (R : ℝ) (hR : 0 < R) (x t : ℝ) (hx : |x| ≤ R) (ht : |t| < R) :
    ‖((R*(x-t)/(R^2-t*x) : ℝ) : ℂ) * ((R*(x+t)/(R^2+t*x) : ℝ) : ℂ)‖
      ≤ (max |x| |t| / R)^2 := by
  have hx2 : x^2 ≤ R^2 := by
    have h1 : |x|^2 ≤ R^2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [sq_abs] at h1
  have ht2 : t^2 ≤ R^2 := by
    have h1 : |t|^2 ≤ R^2 := pow_le_pow_left₀ (abs_nonneg t) (le_of_lt ht) 2
    rwa [sq_abs] at h1
  have hsmall : abs t * abs x < R^2 := by
    have h3 : abs t * abs x ≤ abs t * R := by nlinarith [abs_nonneg t, hx]
    have h4 : abs t * R < R*R := mul_lt_mul_of_pos_right ht hR
    nlinarith [h3, h4]
  have hA : 0 < R^2 - t*x := by
    have h1 : t*x ≤ abs t * abs x := by
      have hh := le_abs_self (t*x); rwa [abs_mul] at hh
    linarith
  have hB : 0 < R^2 + t*x := by
    have h1 : -(abs t * abs x) ≤ t*x := by
      have hh := neg_abs_le (t*x); rwa [abs_mul] at hh
    linarith
  have hdenpos : 0 < R^4 - t^2*x^2 := by
    have : R^4 - t^2*x^2 = (R^2-t*x)*(R^2+t*x) := by ring
    rw [this]; exact mul_pos hA hB
  have hval : (R*(x-t)/(R^2-t*x)) * (R*(x+t)/(R^2+t*x))
      = R^2*(x^2-t^2)/(R^4-t^2*x^2) := by
    rw [show R^4 - t^2*x^2 = (R^2-t*x)*(R^2+t*x) by ring]
    field_simp
    ring
  have hcast : ‖((R*(x-t)/(R^2-t*x) : ℝ) : ℂ) * ((R*(x+t)/(R^2+t*x) : ℝ) : ℂ)‖
      = |(R*(x-t)/(R^2-t*x)) * (R*(x+t)/(R^2+t*x))| := by
    rw [← Complex.ofReal_mul]; exact RCLike.norm_ofReal _
  rw [hcast, hval]
  have habs : |R^2*(x^2-t^2)/(R^4-t^2*x^2)| = R^2*|x^2-t^2|/(R^4-t^2*x^2) := by
    rw [abs_div, abs_mul, abs_of_pos hdenpos, abs_of_pos (by positivity)]
  rw [habs]
  have hmax : max (|x|^2) (|t|^2) = (max |x| |t|)^2 := by
    rcases le_total |x| |t| with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg x) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg t) h 2)]
  have htarget : (max |x| |t| / R)^2 = max (x^2) (t^2)/R^2 := by
    rw [div_pow, ← hmax, sq_abs, sq_abs]
  rw [htarget]
  have hcore := pair_core x t R hx2 ht2
  rw [div_le_div_iff₀ hdenpos (by positivity : (0:ℝ) < R^2)]
  nlinarith [hcore]

/-- `|β(x;k)β(x;−k)| ≤ (max(|x|,|k|)/R)²` for a pair of opposite integers. -/
lemma bfac_pair_bound (R : ℝ) (hR : 0 < R) (x : ℝ) (hx : |x| ≤ R) (k : ℤ)
    (hk : |(k:ℝ)| < R) :
    ‖bfac R k (x:ℂ) * bfac R (-k) (x:ℂ)‖ ≤ (max |x| |(k:ℝ)| / R)^2 := by
  have h1 : bfac R k (x:ℂ) = ((R*(x-(k:ℝ))/(R^2-(k:ℝ)*x) : ℝ):ℂ) := bfac_ofReal R k x
  have h2 : bfac R (-k) (x:ℂ) = ((R*(x+(k:ℝ))/(R^2+(k:ℝ)*x) : ℝ):ℂ) := by
    rw [bfac_ofReal]; push_cast; ring
  rw [h1, h2]
  exact pair_aux R hR x (k:ℝ) hx hk

/-- The `k = 0` factor: `|β(x;0)| = |x|/R`. -/
lemma bfac_zero (R : ℝ) (hR : 0 < R) (x : ℝ) :
    ‖bfac R 0 (x:ℂ)‖ = |x| / R := by
  have h : bfac R 0 (x:ℂ) = ((x/R : ℝ):ℂ) := by
    rw [bfac_ofReal]
    simp only [Int.cast_zero, sub_zero, zero_mul]
    congr 1
    field_simp
  rw [h]
  rw [show ‖((x/R : ℝ):ℂ)‖ = |x/R| from RCLike.norm_ofReal _]
  rw [abs_div, abs_of_pos hR]

/-- Recursion for `bprod`: adjoining the two new indices `±(n+1)`. -/
lemma bprod_peel (R : ℝ) (x : ℂ) (n : ℕ) :
    bprod R (n+1) x = bfac R ((n:ℤ)+1) x * bfac R (-((n:ℤ)+1)) x * bprod R n x := by
  have hR : insert ((n:ℤ)+1) (Finset.Icc (-(n:ℤ)) (n:ℤ))
      = Finset.Icc (-(n:ℤ)) ((n:ℤ)+1) :=
    Finset.insert_Icc_right_eq_Icc_add_one (a := -(n:ℤ)) (b := (n:ℤ)) (by omega)
  have hL : insert (-(n:ℤ) - 1) (Finset.Icc (-(n:ℤ)) ((n:ℤ)+1))
      = Finset.Icc (-(n:ℤ) - 1) ((n:ℤ)+1) :=
    Finset.insert_Icc_left_eq_Icc_sub_one (a := -(n:ℤ)) (b := (n:ℤ)+1) (by omega)
  have h1 : Finset.Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ)
      = insert (-(n:ℤ)-1) (insert ((n:ℤ)+1) (Finset.Icc (-(n:ℤ)) (n:ℤ))) := by
    rw [show ((n+1 : ℕ) : ℤ) = (n:ℤ)+1 by push_cast; ring]
    rw [show (-((n:ℤ)+1) : ℤ) = -(n:ℤ)-1 by ring]
    rw [← hL, ← hR]
  unfold bprod
  rw [h1]
  rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
  rw [Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [show (-(n:ℤ)-1 : ℤ) = -((n:ℤ)+1) by ring]
  ring

/-- The odd indices in `[-M-2, M+2]` are those in `[-M,M]` together with `±(M+1)` (`M` even). -/
lemma odd_filter_peel (M : ℤ) (hM0 : 0 ≤ M) (hM : Even M) :
    (Finset.Icc (-(M+2)) (M+2)).filter Odd =
      insert (M+1) (insert (-(M+1)) ((Finset.Icc (-M) M).filter Odd)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  obtain ⟨s, hs⟩ := hM
  constructor
  · rintro ⟨⟨h1, h2⟩, hodd⟩
    obtain ⟨t, ht⟩ := hodd
    by_cases hk : k = M+1
    · exact Or.inl hk
    by_cases hk2 : k = -(M+1)
    · exact Or.inr (Or.inl hk2)
    · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ⟨t, ht⟩⟩)
  · rintro (hcase | hcase | ⟨⟨h1, h2⟩, hodd⟩)
    · subst hcase
      exact ⟨⟨by omega, by omega⟩, ⟨s, by omega⟩⟩
    · subst hcase
      exact ⟨⟨by omega, by omega⟩, ⟨-s-1, by omega⟩⟩
    · exact ⟨⟨by omega, by omega⟩, hodd⟩

/-- Recursion for `bprodOdd`: adjoining the two new odd indices `±(2m+1)`. -/
lemma bprodOdd_peel (R : ℝ) (x : ℂ) (m : ℕ) :
    bprodOdd R (2*m+2) x
      = bfac R (((2*m+1 : ℕ)):ℤ) x * bfac R (-(((2*m+1:ℕ)):ℤ)) x * bprodOdd R (2*m) x := by
  have hM0 : (0:ℤ) ≤ ((2*m:ℕ):ℤ) := by positivity
  have hMeven : Even (((2*m:ℕ)):ℤ) := by
    refine ⟨(m:ℤ), ?_⟩; push_cast; ring
  have hpeel := odd_filter_peel (((2*m:ℕ)):ℤ) hM0 hMeven
  have hc2 : (((2*m+2:ℕ)):ℤ) = ((2*m:ℕ):ℤ)+2 := by push_cast; ring
  have hc1 : (((2*m+1:ℕ)):ℤ) = ((2*m:ℕ):ℤ)+1 := by push_cast; ring
  unfold bprodOdd
  rw [show (-(((2*m+2:ℕ)):ℤ)) = -(((2*m:ℕ):ℤ)+2) by rw [hc2]]
  rw [hc2]
  rw [hpeel]
  rw [Finset.prod_insert (by
        rw [Finset.mem_insert]
        rintro (h | h)
        · omega
        · rw [Finset.mem_filter, Finset.mem_Icc] at h; omega)]
  rw [Finset.prod_insert (by
        rw [Finset.mem_filter, Finset.mem_Icc]
        rintro ⟨⟨h1, h2⟩, ho⟩
        omega)]
  rw [hc1]; ring

/-- BW (23) and its lacunary analogue (p. 52): for real `|x| ≤ R`, `X < R`: `|B(x;X)| ≤ (max(|x|,X)/R)^{2X+1}` and, for even `X`, `|B'(x;X)| ≤ (max(|x|,X)/R)^X`. (Pairing `k, −k`: `|β(x;k)β(x;−k)| ≤ max(x²,k²)/R²`.) -/
theorem bprod_real_le (R : ℝ) (X : ℕ) (hXR : (X : ℝ) < R) (x : ℝ) (hx : |x| ≤ R) :
    ‖bprod R X x‖ ≤ (max |x| X / R) ^ (2 * X + 1) ∧
      (Even X → ‖bprodOdd R X x‖ ≤ (max |x| X / R) ^ X) := by
  have hR : 0 < R := by
    have h0 : (0:ℝ) ≤ (X:ℝ) := Nat.cast_nonneg X
    linarith
  set A : ℝ := max |x| (X:ℝ) with hAdef
  have hAx : |x| ≤ A := by rw [hAdef]; exact le_max_left _ _
  have hAX : (X:ℝ) ≤ A := by rw [hAdef]; exact le_max_right _ _
  have hA0 : 0 ≤ A := le_trans (abs_nonneg x) hAx
  have hbprod : ∀ n, n ≤ X → ‖bprod R n x‖ ≤ (A/R)^(2*n+1) := by
    intro n
    induction n with
    | zero =>
        intro _
        have hb : bprod R 0 x = bfac R 0 (x:ℂ) := by unfold bprod; simp
        rw [hb, bfac_zero R hR x, show 2*0+1 = 1 by norm_num, pow_one]
        exact div_le_div_of_nonneg_right hAx (le_of_lt hR)
    | succ n ih =>
        intro hn
        have hn' : n ≤ X := by omega
        have hih := ih hn'
        have hkabs : |(((n:ℤ)+1 : ℤ) : ℝ)| = (n:ℝ) + 1 := by
          rw [show ((((n:ℤ)+1 : ℤ)) : ℝ) = (n:ℝ)+1 by push_cast; ring,
              abs_of_nonneg (by positivity)]
        have h1 : ((n:ℝ)+1) ≤ (X:ℝ) := by exact_mod_cast hn
        have hkle : |(((n:ℤ)+1 : ℤ) : ℝ)| < R := by rw [hkabs]; linarith
        have hpair := bfac_pair_bound R hR x hx ((n:ℤ)+1) hkle
        rw [bprod_peel]
        calc ‖bfac R ((n:ℤ)+1) (x:ℂ) * bfac R (-((n:ℤ)+1)) (x:ℂ) * bprod R n x‖
            = ‖bfac R ((n:ℤ)+1) (x:ℂ) * bfac R (-((n:ℤ)+1)) (x:ℂ)‖
                * ‖bprod R n x‖ := by rw [norm_mul]
          _ ≤ (A/R)^2 * (A/R)^(2*n+1) := by
              refine mul_le_mul ?_ hih (norm_nonneg _) (by positivity)
              refine le_trans hpair ?_
              apply pow_le_pow_left₀ (by positivity)
              rw [hkabs]
              exact div_le_div_of_nonneg_right (max_le hAx (le_trans h1 hAX)) (le_of_lt hR)
          _ = (A/R)^(2*(n+1)+1) := by
              rw [show 2*(n+1)+1 = (2*n+1)+2 by ring, pow_add]; ring
  have hodd : ∀ m, 2*m ≤ X → ‖bprodOdd R (2*m) x‖ ≤ (A/R)^(2*m) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hb : bprodOdd R 0 x = 1 := by
          unfold bprodOdd; rw [Finset.prod_filter]; simp [Int.odd_iff]
        rw [hb, show 2*0 = 0 by norm_num, pow_zero]; simp
    | succ m ih =>
        intro hm
        have hm' : 2*m ≤ X := by omega
        have hih := ih hm'
        have hkabs : |(((2*m+1:ℕ):ℤ):ℝ)| = 2*(m:ℝ)+1 := by
          rw [show ((((2*m+1:ℕ)) : ℤ) : ℝ) = 2*(m:ℝ)+1 by push_cast; ring,
              abs_of_nonneg (by positivity)]
        have h1 : 2*(m:ℝ)+1 ≤ (X:ℝ) := by
          have : 2*m+1 ≤ X := by omega
          exact_mod_cast this
        have hkle : |(((2*m+1:ℕ):ℤ):ℝ)| < R := by rw [hkabs]; linarith
        have hpair := bfac_pair_bound R hR x hx (((2*m+1:ℕ):ℤ)) hkle
        rw [show 2*(m+1) = 2*m+2 by ring, bprodOdd_peel]
        calc ‖bfac R (((2*m+1:ℕ):ℤ)) (x:ℂ) * bfac R (-(((2*m+1:ℕ):ℤ))) (x:ℂ)
                * bprodOdd R (2*m) x‖
            = ‖bfac R (((2*m+1:ℕ):ℤ)) (x:ℂ) * bfac R (-(((2*m+1:ℕ):ℤ))) (x:ℂ)‖
                * ‖bprodOdd R (2*m) x‖ := by rw [norm_mul]
          _ ≤ (A/R)^2 * (A/R)^(2*m) := by
              refine mul_le_mul ?_ hih (norm_nonneg _) (by positivity)
              refine le_trans hpair ?_
              apply pow_le_pow_left₀ (by positivity)
              rw [hkabs]
              exact div_le_div_of_nonneg_right (max_le hAx (le_trans h1 hAX)) (le_of_lt hR)
          _ = (A/R)^(2*m+2) := by rw [mul_comm, ← pow_add]
  constructor
  · simpa using hbprod X le_rfl
  · intro hXe
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hXe
    have h2m : 2*m ≤ X := by omega
    have := hodd m h2m
    rw [hm]
    exact this

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprod_pair_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-! ### Auxiliary estimates for the per-pair lower bound

`bfac R k z = R(z − k)/(R² − kz)`.  On the circle `‖z − l‖ = η`, writing `z = l + t + iy` with
`t² + y² = η²` and `t = (z − l).re`, the squared modulus of one factor is
`‖β(z;κ)‖² = R²(A + Bt)/(P + Qt)` with `A = (l−κ)² + η²`, `B = 2(l−κ)`,
`P = (R²−κl)² + κ²η²`, `Q = −2κ(R²−κl)`.  A ratio of linear functions of `t` is monotone, with
derivative of sign `BP − AQ = 2(R²−κ²)((l−κ)(R²−κl) + κη²)`; hence the minimum of `‖β(·;κ)‖` over
the circle is attained at `t = ±η`, i.e. at the real point `z = l ∓ η`.  This is the tool for the
per-pair bound: depending on whether `k ≤ l` or `k > l`, the two factors `κ = k` and `κ = −k`
are bounded at the same or at different endpoints, and evaluating at a real point turns
`R²|z²−k²|/|R⁴−k²z²|` into the algebraic factor of BW p. 51. -/

/-- Norm of a real cast. -/
lemma norm_ofReal_cast (r : ℝ) : ‖((r:ℝ):ℂ)‖ = |r| := RCLike.norm_ofReal r

/-- Square of the norm of a real cast. -/
lemma norm_ofReal_cast_sq (r : ℝ) : ‖((r:ℝ):ℂ)‖^2 = r^2 := by
  rw [show ‖((r:ℝ):ℂ)‖ = |r| from RCLike.norm_ofReal r, sq_abs]

/-- `‖z − κ‖²` on the circle `‖z − l‖ = η`, expanded around `l`. -/
lemma normSq_sub_k (η l : ℝ) (κ : ℤ) (z : ℂ) (hz : ‖z - (l:ℂ)‖ = η) :
    Complex.normSq (z - (κ:ℂ)) = ((l-(κ:ℝ))^2 + η^2 + 2*(l-(κ:ℝ))*((z-(l:ℂ)).re)) := by
  have h1 : z - (κ:ℂ) = (z - (l:ℂ)) + ((l - (κ:ℝ) : ℝ):ℂ) := by push_cast; ring
  rw [h1, Complex.normSq_add, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hz]
  have h2 : ((z - (l:ℂ)) * (starRingEnd ℂ) ((l - (κ:ℝ) : ℝ):ℂ)).re
      = (l-(κ:ℝ))*((z-(l:ℂ)).re) := by
    rw [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h2]; ring

/-- `‖R² − κz‖²` on the circle `‖z − l‖ = η`, expanded around `l`. -/
lemma normSq_R2_sub_k (R η l : ℝ) (κ : ℤ) (z : ℂ) (hz : ‖z - (l:ℂ)‖ = η) :
    Complex.normSq ((R:ℂ)^2 - (κ:ℂ)*z)
      = (R^2 - (κ:ℝ)*l)^2 + (κ:ℝ)^2*η^2 - 2*(κ:ℝ)*(R^2-(κ:ℝ)*l)*((z-(l:ℂ)).re) := by
  have h1 : (R:ℂ)^2 - (κ:ℂ)*z = (((R^2 - (κ:ℝ)*l : ℝ)):ℂ) - ((κ:ℝ):ℂ)*(z - (l:ℂ)) := by
    push_cast; ring
  rw [h1, Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, hz]
  have h2 : ((((R^2 - (κ:ℝ)*l : ℝ)):ℂ) * (starRingEnd ℂ) (((κ:ℝ):ℂ) * (z - (l:ℂ)))).re
      = (R^2-(κ:ℝ)*l) * ((κ:ℝ)*((z-(l:ℂ)).re)) := by
    rw [map_mul, Complex.conj_ofReal]
    have h4 : (((R^2 - (κ:ℝ)*l : ℝ)):ℂ) * (((κ:ℝ):ℂ) * (starRingEnd ℂ) (z - (l:ℂ)))
        = ((((R^2-(κ:ℝ)*l)*(κ:ℝ)):ℝ):ℂ) * (starRingEnd ℂ) (z - (l:ℂ)) := by
      push_cast; ring
    rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.conj_re]
    simp only [Complex.sub_re, Complex.ofReal_re]
    ring
  rw [h2]; ring

/-- The squared modulus of one Blaschke factor on the circle, written with
`A = (l−κ)² + η²`, `B = 2(l−κ)`, `P = (R²−κl)² + κ²η²`, `Q = −2κ(R²−κl)` and `t = (z − l).re`. -/
lemma bfac_normSq_circle (R η l : ℝ) (κ : ℤ) (z : ℂ) (hz : ‖z - (l:ℂ)‖ = η) :
    ‖bfac R κ z‖^2 = R^2 * (((l-(κ:ℝ))^2 + η^2 + 2*(l-(κ:ℝ))*(z-(l:ℂ)).re)
      / ((R^2 - (κ:ℝ)*l)^2 + (κ:ℝ)^2*η^2 - 2*(κ:ℝ)*(R^2-(κ:ℝ)*l)*(z-(l:ℂ)).re)) := by
  have hL : ‖bfac R κ z‖^2
      = R^2 * Complex.normSq (z - (κ:ℂ)) / Complex.normSq ((R:ℂ)^2 - (κ:ℂ)*z) := by
    rw [← Complex.normSq_eq_norm_sq, bfac, Complex.normSq_div, Complex.normSq_mul,
        Complex.normSq_ofReal]
    ring
  rw [hL, normSq_sub_k η l κ z hz, normSq_R2_sub_k R η l κ z hz]
  rw [mul_div_assoc]

/-- `bfac_normSq_circle` written as `R²` times a single quotient of linear functions of `t`. -/
lemma bfac_sq_circle (R η l : ℝ) (κ : ℤ) (z : ℂ) (hz : ‖z - (l:ℂ)‖ = η) :
    ‖bfac R κ z‖^2 = R^2 * ((((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
      / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))) := by
  have hD : (R^2 - (κ:ℝ)*l)^2 + (κ:ℝ)^2*η^2 - 2*(κ:ℝ)*(R^2-(κ:ℝ)*l)*(z-(l:ℂ)).re
      = ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re) := by ring
  rw [bfac_normSq_circle R η l κ z hz, hD]

/-- The squared modulus of `β(·;κ)` at `z = l − η`, as `R²` times `(A − Bη)/(P − Qη)`. -/
lemma bfac_sq_left (R η l : ℝ) (κ : ℤ) :
    ‖bfac R κ ((l-η:ℝ):ℂ)‖^2 = R^2 * ((((l-(κ:ℝ))^2+η^2) - (2*(l-(κ:ℝ)))*η)
      / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η)) := by
  rw [bfac_ofReal, norm_ofReal_cast_sq, div_pow, mul_pow]
  rw [show l - η - (κ:ℝ) = (l - (κ:ℝ)) - η by ring,
      show R^2 - (κ:ℝ)*(l-η) = (R^2 - (κ:ℝ)*l) + (κ:ℝ)*η by ring]
  rw [show ((l - (κ:ℝ)) - η)^2 = ((l-(κ:ℝ))^2+η^2) - (2*(l-(κ:ℝ)))*η by ring,
      show ((R^2 - (κ:ℝ)*l) + (κ:ℝ)*η)^2
        = ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η by ring]
  rw [mul_div_assoc]

/-- The squared modulus of `β(·;κ)` at `z = l + η`, as `R²` times `(A + Bη)/(P + Qη)`. -/
lemma bfac_sq_right (R η l : ℝ) (κ : ℤ) :
    ‖bfac R κ ((l+η:ℝ):ℂ)‖^2 = R^2 * ((((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*η)
      / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η)) := by
  rw [bfac_ofReal, norm_ofReal_cast_sq, div_pow, mul_pow]
  rw [show l + η - (κ:ℝ) = (l - (κ:ℝ)) + η by ring,
      show R^2 - (κ:ℝ)*(l+η) = (R^2 - (κ:ℝ)*l) - (κ:ℝ)*η by ring]
  rw [show ((l - (κ:ℝ)) + η)^2 = ((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*η by ring,
      show ((R^2 - (κ:ℝ)*l) - (κ:ℝ)*η)^2
        = ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η by ring]
  rw [mul_div_assoc]

/-- **Endpoint lower bound for one factor.**  If `BP − AQ = 2(R²−κ²)((l−κ)(R²−κl) + κη²) ≥ 0`,
the modulus of `β(·;κ)` on the circle `‖z − l‖ = η` is minimal at the real point `z = l − η`. -/
lemma bfac_le_left_endpoint (R η l : ℝ) (κ : ℤ) (z : ℂ) (hR : 0 < R)
    (hz : ‖z - (l:ℂ)‖ = η) (hzR : ‖z‖ ≤ R) (hlηR : |l - η| ≤ R) (hκR : |(κ:ℝ)| < R)
    (hsgn : 0 ≤ (R^2 - (κ:ℝ)^2) * ((l - (κ:ℝ))*(R^2 - (κ:ℝ)*l) + (κ:ℝ)*η^2)) :
    ‖bfac R κ ((l - η : ℝ):ℂ)‖ ≤ ‖bfac R κ z‖ := by
  have ht : -η ≤ (z - (l:ℂ)).re := by
    have h1 : |(z - (l:ℂ)).re| ≤ η := (Complex.abs_re_le_norm (z - (l:ℂ))).trans_eq hz
    exact (abs_le.mp h1).1
  have hκnorm : ‖(κ:ℂ)‖ = |(κ:ℝ)| := by
    rw [← Complex.ofReal_intCast κ]; exact RCLike.norm_ofReal _
  have hnz : ((R:ℂ)^2 - (κ:ℂ)*z) ≠ 0 := by
    have hlt : ‖(κ:ℂ)*z‖ < ‖(R:ℂ)^2‖ := by
      have h1 : ‖(κ:ℂ)*z‖ = |(κ:ℝ)| * ‖z‖ := by rw [norm_mul, hκnorm]
      have h2 : ‖(R:ℂ)^2‖ = R^2 := by
        rw [norm_pow, show ‖((R:ℝ):ℂ)‖ = |R| from RCLike.norm_ofReal R, abs_of_pos hR]
      rw [h1, h2]
      have hstep1 : |(κ:ℝ)| * ‖z‖ ≤ |(κ:ℝ)| * R := mul_le_mul_of_nonneg_left hzR (abs_nonneg _)
      have hstep2 : |(κ:ℝ)| * R < R^2 := by
        have h3 := mul_lt_mul_of_pos_right hκR hR
        nlinarith [h3]
      linarith
    intro h0
    have h3 : ‖(R:ℂ)^2‖ = ‖(κ:ℂ)*z‖ := by rw [sub_eq_zero.mp h0]
    linarith
  have hD : 0 < ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re) := by
    have hbridge : ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re)
        = Complex.normSq ((R:ℂ)^2 - (κ:ℂ)*z) := by
      rw [normSq_R2_sub_k R η l κ z hz]; ring
    rw [hbridge, Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hnz) 2
  have hDx : 0 < ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η := by
    have h : ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η
        = (R^2 - (κ:ℝ)*(l-η))^2 := by ring
    rw [h]
    apply sq_pos_of_ne_zero
    intro h0
    have h1 : |(κ:ℝ)*(l-η)| = |(κ:ℝ)| * |l-η| := abs_mul _ _
    have h2 : |(κ:ℝ)| * |l-η| ≤ |(κ:ℝ)| * R := mul_le_mul_of_nonneg_left hlηR (abs_nonneg _)
    have h3 : |(κ:ℝ)| * R < R*R := mul_lt_mul_of_pos_right hκR hR
    have h5 : (κ:ℝ)*(l-η) = R^2 := by linarith [sub_eq_zero.mp h0]
    have h6 : |(κ:ℝ)| * |l-η| = R^2 := by
      rw [← h1, h5, abs_of_pos (pow_pos hR 2)]
    nlinarith [h6, h2, h3]
  have hBP : 0 ≤ (2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2)
      - ((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l)) := by
    have h : (2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2)
        - ((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))
        = 2 * ((R^2 - (κ:ℝ)^2) * ((l - (κ:ℝ))*(R^2 - (κ:ℝ)*l) + (κ:ℝ)*η^2)) := by ring
    rw [h]; linarith
  have hident : (((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η)
      - (((l-(κ:ℝ))^2+η^2) - (2*(l-(κ:ℝ)))*η)
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))
      = (((z-(l:ℂ)).re) + η)
        * ((2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2)
            - ((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))) := by ring
  have hcross : (((l-(κ:ℝ))^2+η^2) - (2*(l-(κ:ℝ)))*η)
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))
      ≤ (((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η) := by
    nlinarith [hident, mul_nonneg (by linarith : (0:ℝ) ≤ (z-(l:ℂ)).re + η) hBP]
  have hinner : ((((l-(κ:ℝ))^2+η^2) - (2*(l-(κ:ℝ)))*η)
        / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) - (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η))
      ≤ ((((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
        / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))) := by
    rw [div_le_div_iff₀ hDx hD]
    exact hcross
  have hsq : ‖bfac R κ ((l-η:ℝ):ℂ)‖^2 ≤ ‖bfac R κ z‖^2 := by
    rw [bfac_sq_left R η l κ, bfac_sq_circle R η l κ z hz]
    exact mul_le_mul_of_nonneg_left hinner (sq_nonneg R)
  calc ‖bfac R κ ((l-η:ℝ):ℂ)‖ = Real.sqrt (‖bfac R κ ((l-η:ℝ):ℂ)‖^2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖bfac R κ z‖^2) := Real.sqrt_le_sqrt hsq
    _ = ‖bfac R κ z‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Endpoint lower bound for one factor, other endpoint.**  If
`BP − AQ = 2(R²−κ²)((l−κ)(R²−κl) + κη²) ≤ 0`, the modulus of `β(·;κ)` on the circle
`‖z − l‖ = η` is minimal at the real point `z = l + η`. -/
lemma bfac_le_right_endpoint (R η l : ℝ) (κ : ℤ) (z : ℂ) (hR : 0 < R)
    (hz : ‖z - (l:ℂ)‖ = η) (hzR : ‖z‖ ≤ R) (hlηR : |l + η| ≤ R) (hκR : |(κ:ℝ)| < R)
    (hsgn : (R^2 - (κ:ℝ)^2) * ((l - (κ:ℝ))*(R^2 - (κ:ℝ)*l) + (κ:ℝ)*η^2) ≤ 0) :
    ‖bfac R κ ((l + η : ℝ):ℂ)‖ ≤ ‖bfac R κ z‖ := by
  have ht : (z - (l:ℂ)).re ≤ η := by
    have h1 : |(z - (l:ℂ)).re| ≤ η := (Complex.abs_re_le_norm (z - (l:ℂ))).trans_eq hz
    exact (abs_le.mp h1).2
  have hκnorm : ‖(κ:ℂ)‖ = |(κ:ℝ)| := by
    rw [← Complex.ofReal_intCast κ]; exact RCLike.norm_ofReal _
  have hnz : ((R:ℂ)^2 - (κ:ℂ)*z) ≠ 0 := by
    have hlt : ‖(κ:ℂ)*z‖ < ‖(R:ℂ)^2‖ := by
      have h1 : ‖(κ:ℂ)*z‖ = |(κ:ℝ)| * ‖z‖ := by rw [norm_mul, hκnorm]
      have h2 : ‖(R:ℂ)^2‖ = R^2 := by
        rw [norm_pow, show ‖((R:ℝ):ℂ)‖ = |R| from RCLike.norm_ofReal R, abs_of_pos hR]
      rw [h1, h2]
      have hstep1 : |(κ:ℝ)| * ‖z‖ ≤ |(κ:ℝ)| * R := mul_le_mul_of_nonneg_left hzR (abs_nonneg _)
      have hstep2 : |(κ:ℝ)| * R < R^2 := by
        have h3 := mul_lt_mul_of_pos_right hκR hR
        nlinarith [h3]
      linarith
    intro h0
    have h3 : ‖(R:ℂ)^2‖ = ‖(κ:ℂ)*z‖ := by rw [sub_eq_zero.mp h0]
    linarith
  have hD : 0 < ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re) := by
    have hbridge : ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re)
        = Complex.normSq ((R:ℂ)^2 - (κ:ℂ)*z) := by
      rw [normSq_R2_sub_k R η l κ z hz]; ring
    rw [hbridge, Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hnz) 2
  have hDx : 0 < ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η := by
    have h : ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η
        = (R^2 - (κ:ℝ)*(l+η))^2 := by ring
    rw [h]
    apply sq_pos_of_ne_zero
    intro h0
    have h1 : |(κ:ℝ)*(l+η)| = |(κ:ℝ)| * |l+η| := abs_mul _ _
    have h2 : |(κ:ℝ)| * |l+η| ≤ |(κ:ℝ)| * R := mul_le_mul_of_nonneg_left hlηR (abs_nonneg _)
    have h3 : |(κ:ℝ)| * R < R*R := mul_lt_mul_of_pos_right hκR hR
    have h5 : (κ:ℝ)*(l+η) = R^2 := by linarith [sub_eq_zero.mp h0]
    have h6 : |(κ:ℝ)| * |l+η| = R^2 := by
      rw [← h1, h5, abs_of_pos (pow_pos hR 2)]
    nlinarith [h6, h2, h3]
  have hBP : (2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2)
      - ((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l)) ≤ 0 := by
    have h : (2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2)
        - ((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))
        = 2 * ((R^2 - (κ:ℝ)^2) * ((l - (κ:ℝ))*(R^2 - (κ:ℝ)*l) + (κ:ℝ)*η^2)) := by ring
    rw [h]; linarith
  have hident : (((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η)
      - (((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*η)
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))
      = (η - (z-(l:ℂ)).re)
        * (((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))
            - (2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2)) := by ring
  have hcross : (((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*η)
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))
      ≤ (((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
        * (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η) := by
    have h1 : (0:ℝ) ≤ η - (z-(l:ℂ)).re := by linarith
    have h2 : (0:ℝ) ≤ ((l-(κ:ℝ))^2+η^2) * (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))
        - (2*(l-(κ:ℝ))) * ((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) := by linarith [hBP]
    nlinarith [hident, mul_nonneg h1 h2]
  have hinner : ((((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*η)
        / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*η))
      ≤ ((((l-(κ:ℝ))^2+η^2) + (2*(l-(κ:ℝ)))*((z-(l:ℂ)).re))
        / (((R^2-(κ:ℝ)*l)^2+(κ:ℝ)^2*η^2) + (-2*(κ:ℝ)*(R^2-(κ:ℝ)*l))*((z-(l:ℂ)).re))) := by
    rw [div_le_div_iff₀ hDx hD]
    exact hcross
  have hsq : ‖bfac R κ ((l+η:ℝ):ℂ)‖^2 ≤ ‖bfac R κ z‖^2 := by
    rw [bfac_sq_right R η l κ, bfac_sq_circle R η l κ z hz]
    exact mul_le_mul_of_nonneg_left hinner (sq_nonneg R)
  calc ‖bfac R κ ((l+η:ℝ):ℂ)‖ = Real.sqrt (‖bfac R κ ((l+η:ℝ):ℂ)‖^2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖bfac R κ z‖^2) := Real.sqrt_le_sqrt hsq
    _ = ‖bfac R κ z‖ := Real.sqrt_sq (norm_nonneg _)

/-- Modulus of `bfac` at a real point. -/
lemma bfac_norm_ofReal (R : ℝ) (hR : 0 < R) (κ : ℤ) (x : ℝ) :
    ‖bfac R κ (x:ℂ)‖ = R * |x - (κ:ℝ)| / |R^2 - (κ:ℝ)*x| := by
  rw [bfac_ofReal]
  rw [show ‖(((R * (x - (κ:ℝ)) / (R^2 - (κ:ℝ)*x)) : ℝ):ℂ)‖
        = |R * (x - (κ:ℝ)) / (R^2 - (κ:ℝ)*x)| from RCLike.norm_ofReal _]
  rw [abs_div, abs_mul, abs_of_pos hR]

/-- Pairing `k` and `−k` at the same real point `x`: the product of the two moduli is at least
`|x−k| · |x+k| / R²`. -/
lemma bfac_pair_real_ge (R : ℝ) (hR : 0 < R) (k : ℤ) (x : ℝ) (hx : |x| ≤ R)
    (hk : |(k:ℝ)| < R) :
    |x - (k:ℝ)| * |x + (k:ℝ)| / R^2 ≤ ‖bfac R k (x:ℂ) * bfac R (-k) (x:ℂ)‖ := by
  have hA : 0 < R^2 - (k:ℝ)*x := by
    have h4 : |(k:ℝ)*x| ≤ |(k:ℝ)| * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have h5 : |(k:ℝ)| * R < R*R := mul_lt_mul_of_pos_right hk hR
    have h6 : (k:ℝ)*x ≤ |(k:ℝ)*x| := le_abs_self _
    nlinarith [h4, h5, h6]
  have hB : 0 < R^2 + (k:ℝ)*x := by
    have h4 : |(k:ℝ)*x| ≤ |(k:ℝ)| * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have h5 : |(k:ℝ)| * R < R*R := mul_lt_mul_of_pos_right hk hR
    have h6 : -((k:ℝ)*x) ≤ |(k:ℝ)*x| := neg_le_abs _
    nlinarith [h4, h5, h6]
  have hden : 0 < R^4 - (k:ℝ)^2*x^2 := by
    have h : R^4 - (k:ℝ)^2*x^2 = (R^2-(k:ℝ)*x)*(R^2+(k:ℝ)*x) := by ring
    rw [h]; exact mul_pos hA hB
  have hden_le : R^4 - (k:ℝ)^2*x^2 ≤ R^4 := by nlinarith [sq_nonneg ((k:ℝ)*x)]
  rw [norm_mul, bfac_norm_ofReal R hR k x, bfac_norm_ofReal R hR (-k) x, Int.cast_neg]
  rw [show x - -(k:ℝ) = x + (k:ℝ) by ring,
      show R^2 - -(k:ℝ)*x = R^2 + (k:ℝ)*x by ring]
  rw [abs_of_pos hA, abs_of_pos hB]
  rw [div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < R^2) (mul_pos hA hB)]
  have ha : (0:ℝ) ≤ |x - (k:ℝ)| * |x + (k:ℝ)| := by positivity
  have hstep : (|x - (k:ℝ)| * |x + (k:ℝ)|) * (R^4 - (k:ℝ)^2*x^2)
      ≤ (|x - (k:ℝ)| * |x + (k:ℝ)|) * R^4 := mul_le_mul_of_nonneg_left hden_le ha
  nlinarith [hstep]

/-- Pairing `k` and `−k` at the two real points `l+η` and `l−η` (`l ≥ 0`, `η < R`). -/
lemma bfac_pair_split_ge (R η l : ℝ) (k : ℤ) (hR : 0 < R) (hη : 0 < η) (hl0 : 0 ≤ l)
    (hk1 : 0 < (k:ℝ)) (hkR : |(k:ℝ)| < R) (hηR : η < R)
    (hxp : |l + η| ≤ R) (hxm : |l - η| ≤ R) :
    |(l + η) - (k:ℝ)| * |(l - η) + (k:ℝ)| / R^2
      ≤ ‖bfac R k ((l+η:ℝ):ℂ) * bfac R (-k) ((l-η:ℝ):ℂ)‖ := by
  have hklt : (k:ℝ) < R := (le_abs_self _).trans_lt hkR
  have hA : 0 < R^2 - (k:ℝ)*(l+η) := by
    have h1 : (k:ℝ)*(l+η) ≤ (k:ℝ)*R := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hk1)
      exact (le_abs_self _).trans hxp
    have h2 : (k:ℝ)*R < R*R := mul_lt_mul_of_pos_right hklt hR
    nlinarith [h1, h2]
  have hB : 0 < R^2 + (k:ℝ)*(l-η) := by
    have h4 : -R ≤ l - η := by linarith [neg_abs_le (l-η), hxm]
    have h3 : -((k:ℝ)*R) ≤ (k:ℝ)*(l-η) := by nlinarith [h4, hk1]
    have h6 : (k:ℝ)*R < R*R := mul_lt_mul_of_pos_right hklt hR
    nlinarith [h3, h6]
  have hprod : (R^2 - (k:ℝ)*(l+η))*(R^2 + (k:ℝ)*(l-η)) ≤ R^4 := by
    have hm : 0 < (k:ℝ)*η := mul_pos hk1 hη
    have h7 : (k:ℝ)*η < R^2 := by
      have h8 : (k:ℝ)*η < R*η := mul_lt_mul_of_pos_right hklt hη
      have h9 : R*η < R*R := mul_lt_mul_of_pos_left hηR hR
      linarith
    have hm4 : ((k:ℝ)*η)^2 ≤ 2*(k:ℝ)*η*R^2 := by
      have h10 : ((k:ℝ)*η) ≤ 2*R^2 := by linarith [h7]
      calc ((k:ℝ)*η)^2 = ((k:ℝ)*η)*((k:ℝ)*η) := by ring
        _ ≤ ((k:ℝ)*η)*(2*R^2) := mul_le_mul_of_nonneg_left h10 (le_of_lt hm)
        _ = 2*(k:ℝ)*η*R^2 := by ring
    have h11 : 0 ≤ 2*(k:ℝ)*η*R^2 + ((k:ℝ)*l)^2 - ((k:ℝ)*η)^2 := by
      nlinarith [hm4, sq_nonneg ((k:ℝ)*l)]
    have h12 : R^4 - (R^2 - (k:ℝ)*(l+η))*(R^2 + (k:ℝ)*(l-η))
        = 2*(k:ℝ)*η*R^2 + ((k:ℝ)*l)^2 - ((k:ℝ)*η)^2 := by ring
    linarith [h11, h12]
  rw [norm_mul, bfac_norm_ofReal R hR k (l+η), bfac_norm_ofReal R hR (-k) (l-η), Int.cast_neg]
  rw [show (l-η) - -(k:ℝ) = (l-η) + (k:ℝ) by ring,
      show R^2 - -(k:ℝ)*(l-η) = R^2 + (k:ℝ)*(l-η) by ring]
  rw [abs_of_pos hA, abs_of_pos hB]
  rw [div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < R^2) (mul_pos hA hB)]
  have ha : (0:ℝ) ≤ |(l + η) - (k:ℝ)| * |(l - η) + (k:ℝ)| := by positivity
  have hstep : (|(l + η) - (k:ℝ)| * |(l - η) + (k:ℝ)|) * ((R^2 - (k:ℝ)*(l+η))*(R^2 + (k:ℝ)*(l-η)))
      ≤ (|(l + η) - (k:ℝ)| * |(l - η) + (k:ℝ)|) * R^4 := mul_le_mul_of_nonneg_left hprod ha
  nlinarith [hstep]

/-- Case `k ≤ l`: both factors are bounded at `l − η`. -/
lemma pair_caseA_bound (R η l : ℝ) (k : ℤ) (hR : 0 < R) (hη' : η < 1/2)
    (hkl : (k:ℝ) ≤ l) (hk1 : 1 ≤ (k:ℝ)) (hxm : |l - η| ≤ R) (hkR : |(k:ℝ)| < R) :
    |(|l - (k:ℝ)|) - η| * (l + (k:ℝ) - η) / R^2
      ≤ ‖bfac R k ((l-η:ℝ):ℂ) * bfac R (-k) ((l-η:ℝ):ℂ)‖ := by
  have hpair := bfac_pair_real_ge R hR k (l-η) hxm hkR
  have hLM : |(|l - (k:ℝ)|) - η| * (l + (k:ℝ) - η) / R^2
      = |(l-η) - (k:ℝ)| * |(l-η) + (k:ℝ)| / R^2 := by
    have h1 : |l - (k:ℝ)| = l - (k:ℝ) := abs_of_nonneg (by linarith)
    have h3 : 0 ≤ (l-η) + (k:ℝ) := by linarith
    rw [h1, abs_of_nonneg h3]
    rw [show l - (k:ℝ) - η = l - η - (k:ℝ) by ring]
    ring
  rw [hLM]; exact hpair

/-- Case `k > l`: `β(·;k)` is bounded at `l + η` and `β(·;−k)` at `l − η`. -/
lemma pair_caseB_bound (R η l : ℝ) (k : ℤ) (hR : 0 < R) (hη : 0 < η) (hη' : η < 1/2)
    (hlk : l < (k:ℝ)) (hk1 : 1 ≤ (k:ℝ)) (hl0 : 0 ≤ l) (hηR : η < R) (hkR : |(k:ℝ)| < R)
    (hxp : |l + η| ≤ R) (hxm : |l - η| ≤ R) :
    |(|l - (k:ℝ)|) - η| * (l + (k:ℝ) - η) / R^2
      ≤ ‖bfac R k ((l+η:ℝ):ℂ) * bfac R (-k) ((l-η:ℝ):ℂ)‖ := by
  have hpair := bfac_pair_split_ge R η l k hR hη hl0 (by linarith) hkR hηR hxp hxm
  have hLM : |(|l - (k:ℝ)|) - η| * (l + (k:ℝ) - η) / R^2
      = |(l+η) - (k:ℝ)| * |(l-η) + (k:ℝ)| / R^2 := by
    have e1 : |l - (k:ℝ)| = (k:ℝ) - l := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (k:ℝ) - l)]
    have h3 : 0 ≤ (l-η) + (k:ℝ) := by linarith
    rw [e1, abs_of_nonneg h3]
    rw [show (k:ℝ) - l - η = -(l + η - (k:ℝ)) by ring, abs_neg]
    ring
  rw [hLM]; exact hpair

/-- BW p. 51, per-pair lower bound, for `l ≥ 0`; the general case follows by `z ↦ −z`,
`l ↦ −l`. -/
theorem bprod_pair_lower_nonneg (R η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (X : ℕ)
    (hXR : (X : ℝ) + η ≤ R) (l : ℤ) (hl0 : 0 ≤ l) (hlX : l ≤ (X : ℤ))
    (z : ℂ) (hz : ‖z - (l : ℂ)‖ = η) (k : ℤ) (hk1 : 1 ≤ k) (hkX : k ≤ (X : ℤ)) :
    |(|(l : ℝ) - (k : ℝ)|) - η| * ((l : ℝ) + (k : ℝ) - η) / R ^ 2 ≤
      ‖bfac R k z * bfac R (-k) z‖ := by
  have hk1R : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
  have hkXR : (k:ℝ) ≤ (X:ℝ) := by exact_mod_cast hkX
  have hl0R : (0:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl0
  have hlXR : (l:ℝ) ≤ (X:ℝ) := by exact_mod_cast hlX
  have hX0R : (0:ℝ) ≤ (X:ℝ) := le_trans (by linarith : (0:ℝ) ≤ (k:ℝ)) hkXR
  have hk0R : (0:ℝ) ≤ (k:ℝ) := by linarith
  have hR : 0 < R := by linarith
  have hXltR : (X:ℝ) < R := by linarith
  have hkltR : (k:ℝ) < R := by linarith
  have hηR : η < R := by linarith
  have hkap : |(k:ℝ)| < R := by rw [abs_of_pos (by linarith)]; linarith
  have hkam : |((((-k:ℤ))):ℝ)| < R := by
    rw [Int.cast_neg, abs_neg, abs_of_pos (by linarith)]; linarith
  have hzR : ‖z‖ ≤ R := by
    calc ‖z‖ = ‖(l:ℂ) + (z - (l:ℂ))‖ := by congr 1; ring
      _ ≤ ‖(l:ℂ)‖ + ‖z - (l:ℂ)‖ := norm_add_le _ _
      _ = (l:ℝ) + η := by
          rw [hz]
          rw [show ‖(l:ℂ)‖ = |(l:ℝ)| from RCLike.norm_ofReal _, abs_of_nonneg hl0R]
      _ ≤ R := by linarith
  have hk2R : (k:ℝ)^2 < R^2 := (sq_lt_sq₀ hk0R (le_of_lt hR)).mpr hkltR
  have hX2R : (X:ℝ)^2 < R^2 := (sq_lt_sq₀ hX0R (le_of_lt hR)).mpr hXltR
  have hη2R : η^2 < R^2 := (sq_lt_sq₀ (le_of_lt hη) (le_of_lt hR)).mpr hηR
  have hklsq : (k:ℝ)*(l:ℝ) ≤ (X:ℝ)^2 := by
    have h := mul_le_mul hkXR hlXR hl0R hX0R
    simpa [pow_two] using h
  rcases le_or_gt (k:ℝ) (l:ℝ) with hkl | hkl
  · have hxm : |(l:ℝ) - η| ≤ R := by rw [abs_le]; constructor <;> linarith
    have hsgn_k : 0 ≤ (R^2 - (k:ℝ)^2) * ((l - (k:ℝ))*(R^2 - (k:ℝ)*l) + (k:ℝ)*η^2) := by
      have h1 : 0 ≤ R^2 - (k:ℝ)^2 := by linarith
      have ha : 0 ≤ (l:ℝ) - (k:ℝ) := by linarith
      have hb : 0 ≤ R^2 - (k:ℝ)*l := by linarith
      have hc : 0 ≤ (k:ℝ)*η^2 := mul_nonneg (by linarith) (sq_nonneg η)
      have h2 : 0 ≤ (l - (k:ℝ))*(R^2 - (k:ℝ)*l) + (k:ℝ)*η^2 := by
        nlinarith [mul_nonneg ha hb, hc]
      exact mul_nonneg h1 h2
    have hsgn_mk : 0 ≤ (R^2 - (((-k:ℤ)):ℝ)^2) *
        ((l - (((-k:ℤ)):ℝ))*(R^2 - (((-k:ℤ)):ℝ)*l) + (((-k:ℤ)):ℝ)*η^2) := by
      rw [Int.cast_neg]
      have h1 : 0 ≤ R^2 - (-(k:ℝ))^2 := by rw [neg_sq]; linarith
      have h2 : 0 ≤ (l - -(k:ℝ))*(R^2 - -(k:ℝ)*l) + (-(k:ℝ))*η^2 := by
        have e : (l - -(k:ℝ))*(R^2 - -(k:ℝ)*l) + (-(k:ℝ))*η^2
            = (l + (k:ℝ))*(R^2 + (k:ℝ)*l) - (k:ℝ)*η^2 := by ring
        rw [e]
        have hkl0 : 0 ≤ (k:ℝ)*l := mul_nonneg hk0R hl0R
        have hkR2 : (k:ℝ)*R^2 ≤ (l + (k:ℝ))*(R^2 + (k:ℝ)*l) := by
          have h2' : R^2 ≤ R^2 + (k:ℝ)*l := by linarith
          have h1' : (k:ℝ) ≤ l + (k:ℝ) := by linarith [hl0R]
          exact mul_le_mul h1' h2' (sq_nonneg R) (by linarith : (0:ℝ) ≤ l + (k:ℝ))
        have h3 : (k:ℝ)*η^2 ≤ (k:ℝ)*R^2 := mul_le_mul_of_nonneg_left (le_of_lt hη2R) hk0R
        linarith
      exact mul_nonneg h1 h2
    have h1 := bfac_le_left_endpoint R η (l:ℝ) k z hR hz hzR hxm hkap hsgn_k
    have h2 := bfac_le_left_endpoint R η (l:ℝ) (-k) z hR hz hzR hxm hkam hsgn_mk
    have h3 := pair_caseA_bound R η (l:ℝ) k hR hη' hkl hk1R hxm hkap
    calc |(|(l:ℝ) - (k:ℝ)|) - η| * ((l:ℝ) + (k:ℝ) - η) / R^2
        ≤ ‖bfac R k ((l-η:ℝ):ℂ) * bfac R (-k) ((l-η:ℝ):ℂ)‖ := h3
      _ ≤ ‖bfac R k z * bfac R (-k) z‖ := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  · have hxp : |(l:ℝ) + η| ≤ R := by rw [abs_le]; constructor <;> linarith
    have hxm : |(l:ℝ) - η| ≤ R := by rw [abs_le]; constructor <;> linarith
    have hsgn_k : (R^2 - (k:ℝ)^2) * ((l - (k:ℝ))*(R^2 - (k:ℝ)*l) + (k:ℝ)*η^2) ≤ 0 := by
      have h1 : 0 ≤ R^2 - (k:ℝ)^2 := by linarith
      have hkl1 : (1:ℝ) ≤ (k:ℝ) - l := by
        have hhZ : l < k := by exact_mod_cast hkl
        have hh : (1:ℤ) ≤ k - l := by omega
        exact_mod_cast hh
      have h3 : 0 ≤ R^2 - (X:ℝ)^2 := by linarith
      have h4 : R^2 - (X:ℝ)^2 ≤ R^2 - (k:ℝ)*l := by linarith
      have h5 : (R^2 - (X:ℝ)^2) ≤ ((k:ℝ)-l)*(R^2-(k:ℝ)*l) := by
        calc (R^2-(X:ℝ)^2) = 1*(R^2-(X:ℝ)^2) := by ring
          _ ≤ ((k:ℝ)-l)*(R^2-(k:ℝ)*l) := mul_le_mul hkl1 h4 h3 (by linarith)
      have h6 : 2*(X:ℝ)*η + η^2 ≤ R^2 - (X:ℝ)^2 := by
        have hh : 0 ≤ (R - ((X:ℝ)+η)) * (R + ((X:ℝ)+η)) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [hh]
      have h7 : (k:ℝ)*η^2 ≤ 2*(X:ℝ)*η + η^2 := by
        have hXk : 0 ≤ (X:ℝ) - (k:ℝ) := by linarith
        have hh1 : 0 ≤ 2*η*((X:ℝ) - (k:ℝ)) :=
          mul_nonneg (by linarith : (0:ℝ) ≤ 2*η) hXk
        have hh2 : 0 ≤ (k:ℝ)*(2-η) := mul_nonneg hk0R (by linarith : (0:ℝ) ≤ 2-η)
        have hh3 : 0 ≤ η*((k:ℝ)*(2-η) + η) := mul_nonneg (le_of_lt hη) (by linarith)
        nlinarith [hh1, hh3]
      have hkeyB : (k:ℝ)*η^2 ≤ ((k:ℝ)-l)*(R^2-(k:ℝ)*l) := by linarith
      have h2 : (l - (k:ℝ))*(R^2 - (k:ℝ)*l) + (k:ℝ)*η^2 ≤ 0 := by nlinarith [hkeyB]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hsgn_mk : 0 ≤ (R^2 - (((-k:ℤ)):ℝ)^2) *
        ((l - (((-k:ℤ)):ℝ))*(R^2 - (((-k:ℤ)):ℝ)*l) + (((-k:ℤ)):ℝ)*η^2) := by
      rw [Int.cast_neg]
      have h1 : 0 ≤ R^2 - (-(k:ℝ))^2 := by rw [neg_sq]; linarith
      have h2 : 0 ≤ (l - -(k:ℝ))*(R^2 - -(k:ℝ)*l) + (-(k:ℝ))*η^2 := by
        have e : (l - -(k:ℝ))*(R^2 - -(k:ℝ)*l) + (-(k:ℝ))*η^2
            = (l + (k:ℝ))*(R^2 + (k:ℝ)*l) - (k:ℝ)*η^2 := by ring
        rw [e]
        have hkl0 : 0 ≤ (k:ℝ)*l := mul_nonneg hk0R hl0R
        have hkR2 : (k:ℝ)*R^2 ≤ (l + (k:ℝ))*(R^2 + (k:ℝ)*l) := by
          have h2' : R^2 ≤ R^2 + (k:ℝ)*l := by linarith
          have h1' : (k:ℝ) ≤ l + (k:ℝ) := by linarith [hl0R]
          exact mul_le_mul h1' h2' (sq_nonneg R) (by linarith : (0:ℝ) ≤ l + (k:ℝ))
        have h3 : (k:ℝ)*η^2 ≤ (k:ℝ)*R^2 := mul_le_mul_of_nonneg_left (le_of_lt hη2R) hk0R
        linarith
      exact mul_nonneg h1 h2
    have h1 := bfac_le_right_endpoint R η (l:ℝ) k z hR hz hzR hxp hkap hsgn_k
    have h2 := bfac_le_left_endpoint R η (l:ℝ) (-k) z hR hz hzR hxm hkam hsgn_mk
    have h3 := pair_caseB_bound R η (l:ℝ) k hR hη hη' hkl hk1R hl0R hηR hkap hxp hxm
    calc |(|(l:ℝ) - (k:ℝ)|) - η| * ((l:ℝ) + (k:ℝ) - η) / R^2
        ≤ ‖bfac R k ((l+η:ℝ):ℂ) * bfac R (-k) ((l-η:ℝ):ℂ)‖ := h3
      _ ≤ ‖bfac R k z * bfac R (-k) z‖ := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- **BW p. 51, per-pair lower bound.** For `0 < η < 1/2`, `1 ≤ X`, `X + η ≤ R`, integer `l` with `|l| ≤ X`, `z` on the circle `C_l : ‖z − l‖ = η`, and `1 ≤ k ≤ X`:
`‖β(z;k)·β(z;−k)‖ ≥ |‖l| − k| − η|·(|l| + k − η)/R²`, where `β(z;k) = R(z−k)/(R²−kz)`.
Proved by: writing `z = l + w`, `‖w‖ = η`, `c = Re w ∈ [−η,η]`, so that
`‖β(z;k)‖² = R²(A+Bc)/(P+Qc)` with `A = (l−k)²+η²`, `B = 2(l−k)`, `P = (R²−kl)²+k²η²`, `Q = −2k(R²−kl)`;
a ratio of linear functions has derivative of constant sign, so the minimum over the circle is attained at `c = ±η`, i.e. at `z = l±η`; evaluating and pairing the two rational factors gives the bound. Equivalent to BW's `∏(k+l′−η)(|k−l′|−η)/R²`. -/
theorem bprod_pair_lower (R η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (X : ℕ) (hXR : (X : ℝ) + η ≤ R)
    (l : ℤ) (hl : |l| ≤ (X : ℤ)) (z : ℂ) (hz : ‖z - (l : ℂ)‖ = η) (k : ℤ) (hk1 : 1 ≤ k)
    (hkX : k ≤ (X : ℤ)) :
    |(|(|l| : ℝ) - (k : ℝ)|) - η| * ((|l| : ℝ) + (k : ℝ) - η) / R ^ 2 ≤
      ‖bfac R k z * bfac R (-k) z‖ := by
  rcases le_or_gt 0 l with hl0 | hl0
  · have hlX : l ≤ (X:ℤ) := (abs_le.mp hl).2
    have h1 : (|l| : ℝ) = (l:ℝ) := abs_of_nonneg (by exact_mod_cast hl0)
    rw [h1]
    exact bprod_pair_lower_nonneg R η hη hη' X hXR l hl0 hlX z hz k hk1 hkX
  · have hlX : -l ≤ (X:ℤ) := by
      have h2 : |l| = -l := abs_of_neg hl0
      rw [h2] at hl
      exact hl
    have hzn : ‖(-z) - (((-l:ℤ)):ℂ)‖ = η := by
      rw [show (((-l:ℤ)):ℂ) = -(l:ℂ) by push_cast; ring]
      rw [show -z - -(l:ℂ) = -(z - (l:ℂ)) by ring, norm_neg, hz]
    have hkey := bprod_pair_lower_nonneg R η hη hη' X hXR (-l) (by omega) hlX (-z) hzn k hk1 hkX
    have hbfac : ∀ κ : ℤ, bfac R κ (-z) = - bfac R (-κ) z := by
      intro κ
      rw [bfac, bfac]; push_cast; ring
    have hprod : ‖bfac R k (-z) * bfac R (-k) (-z)‖ = ‖bfac R k z * bfac R (-k) z‖ := by
      rw [hbfac k, hbfac (-k), show (-(-k) : ℤ) = k by ring, neg_mul_neg, mul_comm]
    have hlabs : (|l| : ℝ) = (((-l:ℤ)):ℝ) := by
      rw [abs_of_neg (by exact_mod_cast hl0 : (l:ℝ) < 0), Int.cast_neg]
    rw [hlabs, ← hprod]
    exact hkey

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprod_lower_assemb -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- `bwW η n = ∏_{i=1}^{n} (i - η)`. -/
noncomputable def bwW (η : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 n, ((i : ℝ) - η)

lemma bwW_zero (η : ℝ) : bwW η 0 = 1 := by simp [bwW]

lemma bwW_succ (η : ℝ) (n : ℕ) :
    bwW η (n + 1) = bwW η n * ((n : ℝ) + 1 - η) := by
  unfold bwW
  rw [Finset.prod_Icc_succ_top (show (1:ℕ) ≤ n + 1 by omega) (fun i => ((i:ℝ) - η))]
  push_cast
  ring

lemma bwW_lower_succ (η : ℝ) (h1 : η < 1) (n : ℕ) :
    (1 - η) * ((n.factorial : ℕ) : ℝ) ≤ bwW η (n + 1) := by
  have h1n : (0:ℝ) ≤ 1 - η := by linarith
  induction n with
  | zero =>
    rw [bwW_succ, bwW_zero, Nat.factorial_zero, Nat.cast_one]
    apply le_of_eq; ring
  | succ m ih =>
    rw [bwW_succ, Nat.factorial_succ]
    push_cast
    have hW : (0:ℝ) ≤ bwW η (m + 1) :=
      le_trans (mul_nonneg h1n (Nat.cast_nonneg _)) ih
    have hstep : ((m:ℝ) + 1) ≤ (m:ℝ) + 1 + 1 - η := by linarith
    have hmain := mul_le_mul ih hstep (by positivity) hW
    calc (1 - η) * ((↑m + 1) * ↑(m.factorial))
        = ((1 - η) * ↑(m.factorial)) * (↑m + 1) := by ring
      _ ≤ bwW η (m + 1) * (↑m + 1 + 1 - η) := hmain

lemma bwW_lower (η : ℝ) (h0 : 0 ≤ η) (h1 : η < 1) (n : ℕ) :
    (1 - η) * (((n - 1).factorial : ℕ) : ℝ) ≤ bwW η n := by
  cases n with
  | zero =>
    rw [bwW_zero]
    simp only [Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, mul_one]
    linarith
  | succ k =>
    rw [show (k + 1) - 1 = k by omega]
    exact bwW_lower_succ η h1 k

/-- `bprod` splits into the `k = 0` factor and the pairs `±k`. -/
lemma bprod_split_aux (R : ℝ) (z : ℂ) (X : ℕ) :
    bprod R X z
      = bfac R 0 z * ∏ k ∈ Finset.Icc 1 X, (bfac R (k : ℤ) z * bfac R (-(k : ℤ)) z) := by
  induction X with
  | zero => simp [bprod]
  | succ n ih =>
    rw [bprod_peel, ih, Finset.prod_Icc_succ_top (show (1:ℕ) ≤ n + 1 by omega)
      (fun k => (bfac R (k : ℤ) z * bfac R (-(k : ℤ)) z))]
    push_cast
    ring

/-- `‖β(z;0)‖ = ‖z‖/R` for `R > 0`. -/
lemma bfac_zero_complex (R : ℝ) (hR : 0 < R) (z : ℂ) :
    ‖bfac R 0 z‖ = ‖z‖ / R := by
  have hRne : (R : ℂ) ≠ 0 := by
    intro hcon
    have h0 : R = 0 := by exact_mod_cast hcon
    linarith
  have h : bfac R 0 z = z / (R : ℂ) := by
    unfold bfac
    push_cast
    field_simp
    ring
  rw [h, norm_div, Complex.norm_of_nonneg (le_of_lt hR)]

/-- Shifting the index set: `∏_{k=1}^{X}(k + r - η) = ∏_{j=r+1}^{r+X}(j - η)`. -/
lemma prod_shift_Icc (η : ℝ) (X r : ℕ) :
    (∏ k ∈ Finset.Icc 1 X, (((k:ℝ) + (r:ℝ)) - η))
      = ∏ j ∈ Finset.Icc (r + 1) (r + X), ((j:ℝ) - η) := by
  have h1 : (∏ k ∈ Finset.Icc 1 X, (((k:ℝ) + (r:ℝ)) - η))
      = ∏ k ∈ Finset.Ico 1 (X + 1), (((k:ℝ) + (r:ℝ)) - η) := by
    rw [Finset.Ico_add_one_right_eq_Icc]
  have h2 : (∏ j ∈ Finset.Icc (r + 1) (r + X), ((j:ℝ) - η))
      = ∏ j ∈ Finset.Ico (r + 1) ((r + X) + 1), ((j:ℝ) - η) := by
    rw [Finset.Ico_add_one_right_eq_Icc]
  rw [h1, h2]
  have h3 : (∏ k ∈ Finset.Ico 1 (X + 1), (((k:ℝ) + (r:ℝ)) - η))
      = ∏ k ∈ Finset.Ico 1 (X + 1), ((fun j : ℕ => ((j:ℝ) - η)) (r + k)) := by
    apply Finset.prod_congr rfl
    intro k _
    push_cast
    ring
  rw [h3, Finset.prod_Ico_add (fun j : ℕ => ((j:ℝ) - η)) 1 (X + 1) r]
  rw [show Finset.Ico (1 + r) ((X + 1) + r) = Finset.Ico (r + 1) ((r + X) + 1) by
    congr 1 <;> omega]

/-- Splitting `bwW η (X+r)` off its first `r` factors. -/
lemma bwW_consecutive (η : ℝ) (X r : ℕ) :
    bwW η (X + r) = bwW η r * ∏ j ∈ Finset.Icc (r + 1) (r + X), ((j:ℝ) - η) := by
  have e1 : bwW η r = ∏ j ∈ Finset.Ico 1 (r + 1), ((j:ℝ) - η) := by
    rw [bwW, Finset.Ico_add_one_right_eq_Icc]
  have e2 : bwW η (X + r) = ∏ j ∈ Finset.Ico 1 (X + r + 1), ((j:ℝ) - η) := by
    rw [bwW, Finset.Ico_add_one_right_eq_Icc]
  have e3 : (∏ j ∈ Finset.Icc (r + 1) (r + X), ((j:ℝ) - η))
      = ∏ j ∈ Finset.Ico (r + 1) (X + r + 1), ((j:ℝ) - η) := by
    rw [Finset.Ico_add_one_right_eq_Icc, show r + X = X + r by omega]
  have hcon := Finset.prod_Ico_consecutive (fun j : ℕ => ((j:ℝ) - η))
      (show (1:ℕ) ≤ r + 1 by omega) (show r + 1 ≤ X + r + 1 by omega)
  rw [e1, e2, e3, hcon]

/-- Peeling the last factor of `bwW`. -/
lemma bwW_peel (η : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    bwW η r = bwW η (r - 1) * ((r:ℝ) - η) := by
  conv_lhs => rw [← Nat.sub_add_cancel hr]
  rw [bwW_succ]
  have hc : (((r - 1 : ℕ)):ℝ) + 1 = (r:ℝ) := by
    rw [Nat.cast_sub hr]; ring
  rw [hc]

set_option maxHeartbeats 1000000 in
/-- The product of `| |k − r| − η |` over `1 ≤ k ≤ X`. -/
lemma bwW_abs_split (η : ℝ) (h0 : 0 ≤ η) (h1 : η < 1) (X r : ℕ) (hr : 1 ≤ r) (hrX : r ≤ X) :
    (∏ k ∈ Finset.Icc 1 X, |(|(k:ℝ) - (r:ℝ)|) - η|)
      = η * bwW η (r - 1) * bwW η (X - r) := by
  refine Nat.le_induction (m := r) ?base ?step X hrX
  · rw [Nat.sub_self, bwW_zero, mul_one]
    have hgr : |(|(r:ℝ) - (r:ℝ)|) - η| = η := by
      rw [sub_self, abs_zero, zero_sub, abs_neg, abs_of_nonneg h0]
    have hp : (∏ k ∈ Finset.Icc 1 r, |(|(k:ℝ) - (r:ℝ)|) - η|)
        = (∏ k ∈ Finset.Ico 1 r, |(|(k:ℝ) - (r:ℝ)|) - η|) * η := by
      rw [← Finset.Ico_add_one_right_eq_Icc (a := 1) (b := r)]
      rw [Finset.prod_Ico_succ_top (show (1:ℕ) ≤ r by omega)
        (fun k => |(|(k:ℝ) - (r:ℝ)|) - η|)]
      rw [hgr]
    rw [hp]
    have hp2 : (∏ k ∈ Finset.Ico 1 r, |(|(k:ℝ) - (r:ℝ)|) - η|) = bwW η (r - 1) := by
      have h1' : (∏ k ∈ Finset.Ico 1 r, |(|(k:ℝ) - (r:ℝ)|) - η|)
          = ∏ k ∈ Finset.Ico 1 r, ((((r - k : ℕ)):ℝ) - η) := by
        apply Finset.prod_congr rfl
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hkr : k ≤ r := by omega
        have hle : (k:ℝ) ≤ (r:ℝ) := by exact_mod_cast hkr
        rw [abs_of_nonpos (by linarith : (k:ℝ) - (r:ℝ) ≤ 0), neg_sub]
        rw [← Nat.cast_sub hkr]
        have h3 : (0:ℝ) ≤ (((r - k : ℕ)):ℝ) - η := by
          have hk1 : (1:ℝ) ≤ ((r - k : ℕ):ℝ) := by
            have : 1 ≤ r - k := by omega
            exact_mod_cast this
          linarith
        rw [abs_of_nonneg h3]
      rw [h1']
      rw [Finset.prod_Ico_reflect (fun j : ℕ => ((j:ℝ) - η)) 1 (m := r) (n := r) (by omega)]
      rw [show r + 1 - r = 1 by omega, show r + 1 - 1 = r by omega]
      unfold bwW
      rfl
    rw [hp2]
    ring
  · intro n hn ih
    rw [Finset.prod_Icc_succ_top (show (1:ℕ) ≤ n + 1 by omega)
      (fun k => |(|(k:ℝ) - (r:ℝ)|) - η|), ih]
    have hg : |(|((n+1:ℕ):ℝ) - (r:ℝ)|) - η| = (((n+1-r:ℕ)):ℝ) - η := by
      rw [abs_of_nonneg (by
        have : (r:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show r ≤ n + 1 by omega)
        linarith : (0:ℝ) ≤ ((n+1:ℕ):ℝ) - (r:ℝ))]
      rw [← Nat.cast_sub (show r ≤ n + 1 by omega)]
      have h3 : (0:ℝ) ≤ (((n+1-r:ℕ)):ℝ) - η := by
        have hk1 : (1:ℝ) ≤ (((n+1-r:ℕ)):ℝ) := by
          have : 1 ≤ n + 1 - r := by omega
          exact_mod_cast this
        linarith
      rw [abs_of_nonneg h3]
    rw [hg]
    have hcast : (((n+1-r:ℕ)):ℝ) = (((n-r:ℕ)):ℝ) + 1 := by
      rw [show n + 1 - r = n - r + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hcast, show (n + 1) - r = (n - r) + 1 by omega, bwW_succ]
    ring

set_option maxHeartbeats 1000000 in
/-- `(X-1)!² ≤ (X+r-1)! (X-r-1)!` for `r ≤ X`. -/
lemma fact_paired_le (X r : ℕ) (hX : 1 ≤ X) (hr : r ≤ X) :
    ((((X - 1).factorial : ℕ)) : ℝ) ^ 2 ≤
      ((((X + r - 1).factorial : ℕ)) : ℝ) * ((((X - r - 1).factorial : ℕ)) : ℝ) := by
  by_cases hcase : r ≤ X - 1
  · have h1 : X + r - 1 - r = X - 1 := by omega
    have h2 : X - 1 - r = X - r - 1 := by omega
    have hd1 : (X + r - 1).choose r * r.factorial * (X - 1).factorial = (X + r - 1).factorial := by
      have hh := Nat.choose_mul_factorial_mul_factorial (show r ≤ X + r - 1 by omega)
      rw [h1] at hh
      exact hh
    have hd2 : (X - 1).choose r * r.factorial * (X - r - 1).factorial = (X - 1).factorial := by
      have hh := Nat.choose_mul_factorial_mul_factorial (show r ≤ X - 1 by omega)
      rw [h2] at hh
      exact hh
    have hchoose : (X - 1).choose r ≤ (X + r - 1).choose r :=
      Nat.choose_le_choose r (show X - 1 ≤ X + r - 1 by omega)
    have hcast : (((X - 1).choose r : ℕ) : ℝ) ≤ (((X + r - 1).choose r : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    have e1 : (((X - 1).choose r : ℕ) : ℝ) * ((r.factorial : ℕ) : ℝ) *
        (((X - r - 1).factorial : ℕ) : ℝ) = (((X - 1).factorial : ℕ) : ℝ) := by
      have hh := congrArg (fun n : ℕ => (n:ℝ)) hd2
      push_cast at hh
      exact hh
    have e2 : (((X + r - 1).choose r : ℕ) : ℝ) * ((r.factorial : ℕ) : ℝ) *
        (((X - 1).factorial : ℕ) : ℝ) = (((X + r - 1).factorial : ℕ) : ℝ) := by
      have hh := congrArg (fun n : ℕ => (n:ℝ)) hd1
      push_cast at hh
      exact hh
    have hpos : (0:ℝ) < ((r.factorial : ℕ) : ℝ) * (((X - 1).factorial : ℕ) : ℝ) *
        (((X - r - 1).factorial : ℕ) : ℝ) := by
      have h1p : (0:ℝ) < ((r.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have h2p : (0:ℝ) < (((X - 1).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (X-1)
      have h3p : (0:ℝ) < (((X - r - 1).factorial : ℕ) : ℝ) :=
        by exact_mod_cast Nat.factorial_pos (X-r-1)
      exact mul_pos (mul_pos h1p h2p) h3p
    have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hpos)
    have hA : (((X - 1).choose r : ℕ) : ℝ) * (((r.factorial : ℕ) : ℝ) *
        (((X - 1).factorial : ℕ) : ℝ) * (((X - r - 1).factorial : ℕ) : ℝ))
        = (((X - 1).factorial : ℕ) : ℝ) * (((X - 1).factorial : ℕ) : ℝ) := by
      rw [show (((X - 1).choose r : ℕ) : ℝ) * (((r.factorial : ℕ) : ℝ) *
          (((X - 1).factorial : ℕ) : ℝ) * (((X - r - 1).factorial : ℕ) : ℝ))
          = ((((X - 1).choose r : ℕ) : ℝ) * ((r.factorial : ℕ) : ℝ) *
              (((X - r - 1).factorial : ℕ) : ℝ)) * (((X - 1).factorial : ℕ) : ℝ) by ring]
      rw [e1]
    have hB : (((X + r - 1).choose r : ℕ) : ℝ) * (((r.factorial : ℕ) : ℝ) *
        (((X - 1).factorial : ℕ) : ℝ) * (((X - r - 1).factorial : ℕ) : ℝ))
        = (((X + r - 1).factorial : ℕ) : ℝ) * (((X - r - 1).factorial : ℕ) : ℝ) := by
      rw [show (((X + r - 1).choose r : ℕ) : ℝ) * (((r.factorial : ℕ) : ℝ) *
          (((X - 1).factorial : ℕ) : ℝ) * (((X - r - 1).factorial : ℕ) : ℝ))
          = ((((X + r - 1).choose r : ℕ) : ℝ) * ((r.factorial : ℕ) : ℝ) *
              (((X - 1).factorial : ℕ) : ℝ)) * (((X - r - 1).factorial : ℕ) : ℝ) by ring]
      rw [e2]
    rw [hA, hB] at hmul
    simpa [pow_two] using hmul
  · have hrX' : r = X := by omega
    rw [hrX']
    have hXr : X - X - 1 = 0 := by omega
    have hXX : X + X - 1 = 2 * X - 1 := by omega
    rw [hXr, hXX, Nat.factorial_zero, Nat.cast_one, mul_one]
    have had : (2 * X - 1).choose (X - 1) * (X - 1).factorial * X.factorial
        = (2 * X - 1).factorial := by
      have hh := Nat.choose_mul_factorial_mul_factorial (show X - 1 ≤ 2 * X - 1 by omega)
      rw [show 2 * X - 1 - (X - 1) = X by omega] at hh
      exact hh
    have eC : (((2 * X - 1).choose (X - 1) : ℕ) : ℝ) * (((X - 1).factorial : ℕ) : ℝ) *
        ((X.factorial : ℕ) : ℝ) = (((2 * X - 1).factorial : ℕ) : ℝ) := by
      have hh := congrArg (fun n : ℕ => (n:ℝ)) had
      push_cast at hh
      exact hh
    have hXf : (((X - 1).factorial : ℕ) : ℝ) ≤ ((X.factorial : ℕ) : ℝ) := by
      have hfac : X.factorial = X * (X - 1).factorial := by
        conv_lhs => rw [show X = (X - 1) + 1 by omega]
        rw [Nat.factorial_succ, show (X - 1) + 1 = X by omega]
      rw [hfac]
      push_cast
      have h1X : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
      have := mul_le_mul_of_nonneg_right h1X (Nat.cast_nonneg ((X - 1).factorial))
      simpa using this
    have hC1 : (1:ℝ) ≤ (((2 * X - 1).choose (X - 1) : ℕ) : ℝ) := by
      have : (1:ℕ) ≤ (2 * X - 1).choose (X - 1) :=
        Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.choose_pos (show X - 1 ≤ 2 * X - 1 by omega)))
      exact_mod_cast this
    rw [pow_two]
    calc (((X - 1).factorial : ℕ) : ℝ) * (((X - 1).factorial : ℕ) : ℝ)
        ≤ (((X - 1).factorial : ℕ) : ℝ) * ((X.factorial : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hXf (Nat.cast_nonneg _)
      _ ≤ (((2 * X - 1).choose (X - 1) : ℕ) : ℝ) * (((X - 1).factorial : ℕ) : ℝ) *
            ((X.factorial : ℕ) : ℝ) := by
          have hnn : (0:ℝ) ≤ (((X-1).factorial:ℕ):ℝ) * ((X.factorial:ℕ):ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hthis := mul_le_mul_of_nonneg_right hC1 hnn
          calc (((X - 1).factorial : ℕ) : ℝ) * ((X.factorial : ℕ) : ℝ)
              = (1:ℝ) * ((((X-1).factorial:ℕ):ℝ) * ((X.factorial:ℕ):ℝ)) := by ring
            _ ≤ (((2*X-1).choose (X-1) : ℕ) : ℝ) *
                  ((((X-1).factorial:ℕ):ℝ) * ((X.factorial:ℕ):ℝ)) := hthis
            _ = (((2 * X - 1).choose (X - 1) : ℕ) : ℝ) * (((X - 1).factorial : ℕ) : ℝ) *
                  ((X.factorial : ℕ) : ℝ) := by ring
      _ = (((2 * X - 1).factorial : ℕ) : ℝ) := eC

/-- **BW p. 51, assembly of the lower bound for `B(z;X)` on `C_l`.** Given the per-pair bounds `hpair` (the conclusion of `bprod_pair_lower`), deduce
`η·(1−η)²·((X−1)!)²/R^{2X+1} ≤ ‖B(z;X)‖`, where `B(z;X) = ∏_{|k|≤X} β(z;k)`.
Proof: peel the two extreme factors with `bprod_peel` (`B(·;n+1) = β(·;n+1)β(·;−(n+1))B(·;n)`) and induct, or use `bprod(·;X) = β(·;0)·∏_{k=1}^{X} β(·;k)β(·;−k)`. Also `‖β(z;0)‖ = ‖z‖/R ≥ |‖l‖−η|/R`. Then `∏_{k=1}^{X}(|l|+k−η) ≥ (X+|l|−1)!/(|l|−1)!`, `∏_{k=1}^{X} |‖l|−k|−η| ≥ η(|l|−2)!(X−|l|−1)!` (empty products = 1, so `|l| ≤ 1` and `|l| = X` are fine), and `(X+r−1)!(X−r−1)! ≥ ((X−1)!)²` for `0 ≤ r ≤ X`. -/
theorem bprod_lower_assemb (R η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (X : ℕ) (hX : 1 ≤ X)
    (hXR : (X : ℝ) + η ≤ R) (l : ℤ) (hl : |l| ≤ (X : ℤ)) (z : ℂ) (hz : ‖z - (l : ℂ)‖ = η)
    (hpair : ∀ k : ℤ, 1 ≤ k → k ≤ (X : ℤ) →
      |(|(|l| : ℝ) - (k : ℝ)|) - η| * ((|l| : ℝ) + (k : ℝ) - η) / R ^ 2 ≤
        ‖bfac R k z * bfac R (-k) z‖) :
    η * (1 - η) ^ 2 * ((((X - 1).factorial : ℕ)) : ℝ) ^ 2 / R ^ (2 * X + 1) ≤ ‖bprod R X z‖ := by
  have hR : 0 < R := by
    have hX0 : (0:ℝ) < (X:ℝ) := by exact_mod_cast hX
    have : (0:ℝ) < (X:ℝ) + η := by linarith
    linarith
  have hη0 : (0:ℝ) ≤ η := le_of_lt hη
  have hη1 : η < 1 := by linarith
  have h1η : (0:ℝ) < 1 - η := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ, (r:ℤ) = |l| := ⟨l.natAbs, Int.natCast_natAbs l⟩
  have hrR : (r:ℝ) = |(l:ℝ)| := by
    have h : ((r:ℤ):ℝ) = ((|l|:ℤ):ℝ) := by rw [hrdef]
    rw [Int.cast_abs] at h
    simpa using h
  have hrX : r ≤ X := by
    have h : (r:ℤ) ≤ (X:ℤ) := by rw [hrdef]; exact hl
    exact_mod_cast h
  have hL : ‖bprod R X z‖
      = ‖bfac R 0 z‖ * ∏ k ∈ Finset.Icc 1 X, ‖bfac R (k:ℤ) z * bfac R (-(k:ℤ)) z‖ := by
    rw [bprod_split_aux, norm_mul, norm_prod]
  rcases r.eq_zero_or_pos with hr0 | hrpos
  · -- r = 0
    have hl0 : l = 0 := by
      have h2 : |(l:ℝ)| = 0 := by rw [← hrR, hr0]; simp
      have h3 : (l:ℝ) = 0 := abs_eq_zero.mp h2
      exact_mod_cast h3
    have hz0 : ‖z‖ = η := by rw [← hz, hl0]; simp
    have hlem0 : |(l:ℝ)| = 0 := by rw [← hrR, hr0]; simp
    have hbf0 : ‖bfac R 0 z‖ = η / R := by rw [bfac_zero_complex R hR z, hz0]
    have hprod0 : (∏ k ∈ Finset.Icc 1 X, (((k:ℝ) - η)^2 / R^2))
        = (bwW η X)^2 / R^(2*X) := by
      have hnum : (∏ k ∈ Finset.Icc 1 X, (((k:ℝ) - η)^2)) = (bwW η X)^2 := by
        rw [Finset.prod_pow]
        simp only [bwW]
      have hden : (∏ k ∈ Finset.Icc 1 X, (R^2)) = R^(2*X) := by
        rw [Finset.prod_const (R^2), show (Finset.Icc 1 X).card = X by simp, pow_mul R 2 X]
      rw [Finset.prod_div_distrib, hnum, hden]
    have hpairs0 : (∏ k ∈ Finset.Icc 1 X, (((k:ℝ) - η)^2 / R^2))
        ≤ ∏ k ∈ Finset.Icc 1 X, ‖bfac R (k:ℤ) z * bfac R (-(k:ℤ)) z‖ := by
      apply Finset.prod_le_prod
      · intro k _
        exact div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hR) 2)
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (1:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk.1
        have hk2 : (k:ℤ) ≤ (X:ℤ) := by exact_mod_cast hk.2
        have h := hpair (k:ℤ) hk1 hk2
        rw [hlem0] at h
        have hk1' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk.1
        push_cast at h
        have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
        have hkη : (0:ℝ) ≤ (k:ℝ) - η := by linarith
        have e1 : |(0:ℝ) - (k:ℝ)| = (k:ℝ) := by rw [zero_sub, abs_neg, abs_of_nonneg hk0]
        have e2 : |(k:ℝ) - η| = (k:ℝ) - η := abs_of_nonneg hkη
        have hsimp : |(|(0:ℝ) - (k:ℝ)|) - η| * (0 + (k:ℝ) - η) / R^2
            = ((k:ℝ) - η)^2 / R^2 := by
          rw [e1, e2, zero_add]
          ring_nf
        rwa [hsimp] at h
    have hbig0 : η * (bwW η X)^2 / R^(2*X+1) ≤ ‖bprod R X z‖ := by
      rw [hL, hbf0]
      have h1 : (η/R) * ((bwW η X)^2 / R^(2*X))
          ≤ (η/R) * (∏ k ∈ Finset.Icc 1 X, ‖bfac R (k:ℤ) z * bfac R (-(k:ℤ)) z‖) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hη0 (le_of_lt hR))
        rw [← hprod0]
        exact hpairs0
      have h2 : η * (bwW η X)^2 / R^(2*X+1) = (η/R) * ((bwW η X)^2 / R^(2*X)) := by
        rw [div_mul_div_comm, ← pow_succ']
      rw [h2]
      exact h1
    have hbwX : (1 - η) * ((((X - 1).factorial : ℕ)) : ℝ) ≤ bwW η X := bwW_lower η hη0 hη1 X
    have hsq0 : (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2 ≤ (bwW η X)^2 := by
      have h1 : ((1-η) * ((((X-1).factorial:ℕ)):ℝ))^2 ≤ (bwW η X)^2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt h1η) (Nat.cast_nonneg _)) hbwX 2
      have h2 : ((1-η) * ((((X-1).factorial:ℕ)):ℝ))^2
          = (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2 := by ring
      rwa [h2] at h1
    have hfin0 : η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2 / R^(2*X+1)
        ≤ η * (bwW η X)^2 / R^(2*X+1) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hR) _)
      have h3 : η * ((1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2) ≤ η * (bwW η X)^2 :=
        mul_le_mul_of_nonneg_left hsq0 hη0
      calc η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2
          = η * ((1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2) := by ring
        _ ≤ η * (bwW η X)^2 := h3
    exact le_trans hfin0 hbig0
  · -- 1 ≤ r
    have hr1 : 1 ≤ r := hrpos
    have hnl : ‖(l:ℂ)‖ = |(l:ℝ)| := Complex.norm_intCast l
    have hz_ge : |(l:ℝ)| ≤ ‖z‖ + η := by
      have h := norm_add_le ((l:ℂ) - z) z
      rw [show (l:ℂ) - z + z = (l:ℂ) by ring] at h
      have h2 : ‖(l:ℂ) - z‖ = η := by
        rw [show (l:ℂ) - z = -(z - (l:ℂ)) by ring, norm_neg, hz]
      rw [h2, hnl] at h
      linarith
    have hbf0 : (r - η)/R ≤ ‖bfac R 0 z‖ := by
      rw [bfac_zero_complex R hR z, div_le_div_iff_of_pos_right hR]
      have hre : (r - η) = |(l:ℝ)| - η := by rw [hrR]
      rw [hre]
      linarith
    have hpairs : (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η) / R^2))
        ≤ ∏ k ∈ Finset.Icc 1 X, ‖bfac R (k:ℤ) z * bfac R (-(k:ℤ)) z‖ := by
      apply Finset.prod_le_prod
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk.1
        have hr0 : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg r
        exact div_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (pow_nonneg (le_of_lt hR) 2)
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : (1:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk.1
        have hk2 : (k:ℤ) ≤ (X:ℤ) := by exact_mod_cast hk.2
        have h := hpair (k:ℤ) hk1 hk2
        rwa [← hrR] at h
    have hprodabs : (∏ k ∈ Finset.Icc 1 X, |(|(r:ℝ) - (k:ℝ)|) - η|)
        = η * bwW η (r - 1) * bwW η (X - r) := by
      rw [show (∏ k ∈ Finset.Icc 1 X, |(|(r:ℝ) - (k:ℝ)|) - η|)
            = ∏ k ∈ Finset.Icc 1 X, |(|(k:ℝ) - (r:ℝ)|) - η| from by
            apply Finset.prod_congr rfl
            intro k _
            rw [abs_sub_comm (r:ℝ) (k:ℝ)]]
      exact bwW_abs_split η hη0 hη1 X r hr1 hrX
    have hprodlin : (∏ k ∈ Finset.Icc 1 X, ((r:ℝ) + (k:ℝ) - η))
        = ∏ j ∈ Finset.Icc (r + 1) (r + X), ((j:ℝ) - η) := by
      rw [show (∏ k ∈ Finset.Icc 1 X, ((r:ℝ) + (k:ℝ) - η))
            = ∏ k ∈ Finset.Icc 1 X, (((k:ℝ) + (r:ℝ)) - η) from by
            apply Finset.prod_congr rfl
            intro k _
            ring]
      exact prod_shift_Icc η X r
    have hkey : (r - η) * (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η)))
        = η * bwW η (X + r) * bwW η (X - r) := by
      rw [Finset.prod_mul_distrib, hprodabs, hprodlin, bwW_consecutive η X r, bwW_peel η r hr1]
      ring
    have hproddiv : (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η) / R^2))
        = (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η))) / R^(2*X) := by
      rw [Finset.prod_div_distrib, Finset.prod_const (R^2),
        show (Finset.Icc 1 X).card = X by simp, pow_mul R 2 X]
    have hbig : (r - η) * (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η))) / R^(2*X+1)
        ≤ ‖bprod R X z‖ := by
      rw [hL]
      have h1 : (r-η)/R * ((∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η))) / R^(2*X))
          ≤ ‖bfac R 0 z‖ * (∏ k ∈ Finset.Icc 1 X, ‖bfac R (k:ℤ) z * bfac R (-(k:ℤ)) z‖) := by
        refine mul_le_mul hbf0 ?_ ?_ (norm_nonneg _)
        · rw [← hproddiv]; exact hpairs
        · exact div_nonneg (Finset.prod_nonneg (fun k hk => by
            rw [Finset.mem_Icc] at hk
            have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk.1
            have hr0 : (0:ℝ) ≤ (r:ℝ) := Nat.cast_nonneg r
            exact mul_nonneg (abs_nonneg _) (by linarith))) (pow_nonneg (le_of_lt hR) _)
      have h2 : (r-η) * (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η))) / R^(2*X+1)
          = (r-η)/R * ((∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η))) / R^(2*X)) := by
        rw [div_mul_div_comm, ← pow_succ']
      rw [h2]
      exact h1
    have hbw1 : (1 - η) * ((((X + r - 1).factorial : ℕ)) : ℝ) ≤ bwW η (X + r) :=
      bwW_lower η hη0 hη1 (X + r)
    have hbw2 : (1 - η) * ((((X - r - 1).factorial : ℕ)) : ℝ) ≤ bwW η (X - r) :=
      bwW_lower η hη0 hη1 (X - r)
    have hfact := fact_paired_le X r hX hrX
    have hbwpos : (0:ℝ) ≤ bwW η (X + r) :=
      le_trans (mul_nonneg (le_of_lt h1η) (Nat.cast_nonneg _)) hbw1
    have hkey2 : η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2 ≤ η * bwW η (X + r) * bwW η (X - r) := by
      have h1 : ((1-η) * ((((X+r-1).factorial:ℕ)):ℝ)) * ((1-η) * ((((X-r-1).factorial:ℕ)):ℝ))
          ≤ bwW η (X + r) * bwW η (X - r) :=
        mul_le_mul hbw1 hbw2 (mul_nonneg (le_of_lt h1η) (Nat.cast_nonneg _)) hbwpos
      have h2 : (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2
          ≤ ((1-η) * ((((X+r-1).factorial:ℕ)):ℝ)) * ((1-η) * ((((X-r-1).factorial:ℕ)):ℝ)) := by
        have h2a : (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2
            ≤ (1-η)^2 * (((((X+r-1).factorial:ℕ)):ℝ) * ((((X-r-1).factorial:ℕ)):ℝ)) :=
          mul_le_mul_of_nonneg_left hfact (sq_nonneg _)
        convert h2a using 1
        ring
      have h3 : η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2 ≤ η * (bwW η (X + r) * bwW η (X - r)) := by
        calc η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2
            = η * ((1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2) := by ring
          _ ≤ η * (bwW η (X + r) * bwW η (X - r)) :=
              mul_le_mul_of_nonneg_left (le_trans h2 h1) hη0
      calc η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2
          ≤ η * (bwW η (X + r) * bwW η (X - r)) := h3
        _ = η * bwW η (X + r) * bwW η (X - r) := by ring
    have hfin : η * (1-η)^2 * ((((X-1).factorial:ℕ)):ℝ)^2 / R^(2*X+1)
        ≤ (r - η) * (∏ k ∈ Finset.Icc 1 X, (|(|(r:ℝ) - (k:ℝ)|) - η| * ((r:ℝ) + (k:ℝ) - η))) / R^(2*X+1) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hR) _)
      rw [hkey]
      exact hkey2
    exact le_trans hfin hbig

end Work.BW

end

/- SOURCE: Submission.Work.BW.stirling_sq_identity -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem stirling_sq_identity (x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ n) ^ 2 =
      x ^ 2 * (2 * Real.pi * x ^ (2 * n - 1) * Real.exp (-(2 * (n : ℝ)))) := by
  have hA : (Real.sqrt (2 * Real.pi * x)) ^ 2 = 2 * Real.pi * x := Real.sq_sqrt (by positivity)
  have hB : ((x / Real.exp 1) ^ n) ^ 2 = x ^ (2 * n) * Real.exp (-(2 * (n : ℝ))) := by
    rw [div_pow, div_pow, ← pow_mul x n 2, ← pow_mul (Real.exp 1) n 2]
    rw [show n * 2 = 2 * n from by omega]
    rw [← Real.exp_nat_mul 1 (2 * n)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_one]
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [mul_pow, hA, hB]
  have hl : x * x ^ (2 * n) = x ^ (2 * n + 1) := by rw [mul_comm, ← pow_succ]
  have hp : x ^ 2 * x ^ (2 * n - 1) = x ^ (2 * n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hPQ : x * x ^ (2 * n) = x ^ 2 * x ^ (2 * n - 1) := by rw [hl, hp]
  have h1 : 2 * Real.pi * x * (x ^ (2 * n) * Real.exp (-(2 * (n : ℝ))))
      = 2 * Real.pi * (x * x ^ (2 * n)) * Real.exp (-(2 * (n : ℝ))) := by ring
  have h2 : x ^ 2 * (2 * Real.pi * x ^ (2 * n - 1) * Real.exp (-(2 * (n : ℝ))))
      = 2 * Real.pi * (x ^ 2 * x ^ (2 * n - 1)) * Real.exp (-(2 * (n : ℝ))) := by ring
  rw [h1, h2, hPQ]

end Work.BW

end

/- SOURCE: Submission.Work.BW.factorial_sq_identity -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem factorial_sq_identity (X : ℕ) (hX : 1 ≤ X) :
    ((X.factorial : ℕ) : ℝ) ^ 2 =
      (X : ℝ) ^ 2 * ((((X - 1).factorial : ℕ)) : ℝ) ^ 2 := by
  have h : X.factorial = X * (X - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  rw [h]
  push_cast
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.stirling_fact_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Stirling, lower bound.** For `1 ≤ X`: `2π·X^{2X−1}·e^{−2X} ≤ ((X−1)!)²`.
Immediate from Mathlib's `Stirling.le_factorial_stirling` at `n = X`
(`√(2πX)·(X/e)^X ≤ X!`), squared and divided by `X²`, using `(X!)²/X² = ((X−1)!)²`. -/
theorem stirling_fact_lower (X : ℕ) (hX : 1 ≤ X) :
    2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) ≤
      ((((X - 1).factorial : ℕ)) : ℝ) ^ 2 := by
  have hXr : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hS := Stirling.le_factorial_stirling X
  have hnn : 0 ≤ Real.sqrt (2 * Real.pi * ↑X) * (↑X / Real.exp 1) ^ X := by positivity
  have hsq := pow_le_pow_left₀ hnn hS 2
  rw [stirling_sq_identity (X : ℝ) X hX hXr, factorial_sq_identity X hX] at hsq
  have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by
    have : (0 : ℕ) < X := by omega
    positivity
  exact le_of_mul_le_mul_left hsq hX2

end Work.BW

end

/- SOURCE: Submission.Work.BW.bprod_ratio24 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `bprod_ratio24`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

/-- `exp (−a)·exp a = 1`. -/
lemma exp_neg_mul_self (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exponent bookkeeping: for `1 ≤ X`, `X^{2X+1} = X^{2X−1}·X²`. -/
lemma pow_two_mul_sub_one (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) ^ (2 * X + 1) = (X : ℝ) ^ (2 * X - 1) * (X : ℝ) ^ 2 := by
  have h : (2 * X - 1) + 2 = 2 * X + 1 := by omega
  rw [← h, pow_add]

/-- Arithmetic core of (24): the Stirling lower bound `hF` closes the derivation
`|B(x;X)| ≤ (X/R)^{2X+1}M^{2X+1} ≤ (η(1−η)²F/R^{2X+1})·(2πη)^{-1}(1−η)^{-2}X²e^{2X}M^{2X+1}`. -/
lemma ratio24_arith (X : ℕ) (hX : 1 ≤ X) (R η M F : ℝ) (hR : 0 < R) (hη : 0 < η)
    (hη1 : η < 1) (hM : 1 ≤ M)
    (hF : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) ≤ F) :
    ((X : ℝ) / R) ^ (2 * X + 1) * M ^ (2 * X + 1) ≤
      (η * (1 - η) ^ 2 * F / R ^ (2 * X + 1)) *
        ((2 * Real.pi * η)⁻¹ * (1 - η)⁻¹ ^ 2 * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) *
          M ^ (2 * X + 1)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hne_pi : Real.pi ≠ 0 := ne_of_gt hpi
  have hne_R : R ≠ 0 := ne_of_gt hR
  have hne_eta : η ≠ 0 := ne_of_gt hη
  have hne_1eta : (1 : ℝ) - η ≠ 0 := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM
  have hGpos : 0 < (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
      (2 * Real.pi * R ^ (2 * X + 1)) := by positivity
  have hstep : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) *
        ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1)))
      ≤ F * ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1))) :=
    mul_le_mul_of_nonneg_right hF (le_of_lt hGpos)
  have eA : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) *
        ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1)))
      = (Real.exp (-(2 * (X : ℝ))) * Real.exp (2 * (X : ℝ))) *
        (2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * (X : ℝ) ^ 2 * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1))) := by ring
  have eB : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * (X : ℝ) ^ 2 * M ^ (2 * X + 1) /
        (2 * Real.pi * R ^ (2 * X + 1))
      = (X : ℝ) ^ (2 * X - 1) * (X : ℝ) ^ 2 * M ^ (2 * X + 1) / R ^ (2 * X + 1) := by
    field_simp
  have hL1 : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) *
        ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1)))
      = (X : ℝ) ^ (2 * X + 1) * M ^ (2 * X + 1) / R ^ (2 * X + 1) := by
    rw [eA, exp_neg_mul_self, one_mul, eB, ← pow_two_mul_sub_one X hX]
  have hL : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) *
        ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1)))
      = ((X : ℝ) / R) ^ (2 * X + 1) * M ^ (2 * X + 1) := by
    rw [hL1, div_pow]
    try ring
  have eC1 : (η * (1 - η) ^ 2 * F / R ^ (2 * X + 1)) *
        ((2 * Real.pi * η)⁻¹ * (1 - η)⁻¹ ^ 2 * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) *
          M ^ (2 * X + 1))
      = (η * (2 * Real.pi * η)⁻¹) * ((1 - η) ^ 2 * ((1 - η)⁻¹) ^ 2) *
        (F * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) / R ^ (2 * X + 1)) := by
    ring
  have eC2 : η * (2 * Real.pi * η)⁻¹ = (2 * Real.pi)⁻¹ := by
    field_simp
  have eC3 : (1 - η) ^ 2 * ((1 - η)⁻¹) ^ 2 = 1 := by
    field_simp
  have eC4 : (2 * Real.pi)⁻¹ *
        (F * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) / R ^ (2 * X + 1))
      = F * ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
          (2 * Real.pi * R ^ (2 * X + 1))) := by
    field_simp
    try ring
  have hmid : (η * (2 * Real.pi * η)⁻¹) * ((1 - η) ^ 2 * ((1 - η)⁻¹) ^ 2) *
        (F * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) / R ^ (2 * X + 1))
      = (2 * Real.pi)⁻¹ *
        (F * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) / R ^ (2 * X + 1)) := by
    rw [eC2, eC3, mul_one]
  have hRHS : F * ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) * M ^ (2 * X + 1) /
        (2 * Real.pi * R ^ (2 * X + 1)))
      = (η * (1 - η) ^ 2 * F / R ^ (2 * X + 1)) *
        ((2 * Real.pi * η)⁻¹ * (1 - η)⁻¹ ^ 2 * (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) *
          M ^ (2 * X + 1)) := by
    rw [← eC4, ← hmid]
    exact eC1.symm
  rw [hL, hRHS] at hstep
  exact hstep

/-- BW (24) (p. 51–52; Stirling): for `0 < η < ½`, `1 ≤ X`, `X + η ≤ R`, integer `|l| ≤ X`, `z` on `C_l: |z − l| = η`, real `|x| ≤ R`: `|B(x;X)/B(z;X)| ≤ (2πη)^{-1}(1−η)^{-2}X²e^{2X}(max(1,|x|/X))^{2X+1}`. (Checked numerically on 4000 random cases.) -/
theorem bprod_ratio24 (R η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (X : ℕ) (hX : 1 ≤ X)
    (hXR : (X : ℝ) + η ≤ R) (l : ℤ) (hl : |l| ≤ X) (z : ℂ) (hz : ‖z - l‖ = η) (x : ℝ)
    (hx : |x| ≤ R) :
    ‖bprod R X x‖ ≤ ‖bprod R X z‖ * ((2 * Real.pi * η)⁻¹ * (1 - η)⁻¹ ^ 2 * (X : ℝ) ^ 2 *
      Real.exp (2 * X) * (max 1 (|x| / X)) ^ (2 * X + 1)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hXR' : (X : ℝ) < R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  set M : ℝ := max 1 (|x| / X) with hMdef
  have hM1 : 1 ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  -- BW (23)
  have hA : ‖bprod R X x‖ ≤ (max |x| (X : ℝ) / R) ^ (2 * X + 1) :=
    (bprod_real_le R X hXR' x hx).1
  have hmaxle : max |x| (X : ℝ) ≤ (X : ℝ) * M := by
    rw [hMdef]
    refine max_le ?_ ?_
    · calc |x| = (X : ℝ) * (|x| / X) := by field_simp
        _ ≤ (X : ℝ) * max 1 (|x| / X) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hXpos)
    · exact le_mul_of_one_le_right (le_of_lt hXpos) (le_max_left _ _)
  have hA' : ‖bprod R X x‖ ≤ ((X : ℝ) / R) ^ (2 * X + 1) * M ^ (2 * X + 1) := by
    refine le_trans hA ?_
    have h1 : max |x| (X : ℝ) / R ≤ (X : ℝ) * M / R :=
      div_le_div_of_nonneg_right hmaxle (le_of_lt hRpos)
    have h2 : ((X : ℝ) * M / R) ^ (2 * X + 1) = ((X : ℝ) / R) ^ (2 * X + 1) * M ^ (2 * X + 1) := by
      rw [show (X : ℝ) * M / R = (X : ℝ) / R * M by ring, mul_pow]
    rw [← h2]
    exact pow_le_pow_left₀ (by positivity) h1 (2 * X + 1)
  -- lower bound for `‖B(z;X)‖` on `C_l` (BW p. 51)
  have hpair : ∀ k : ℤ, 1 ≤ k → k ≤ (X : ℤ) →
      |(|(|l| : ℝ) - (k : ℝ)|) - η| * ((|l| : ℝ) + (k : ℝ) - η) / R ^ 2 ≤
        ‖bfac R k z * bfac R (-k) z‖ :=
    fun k hk1 hkX => bprod_pair_lower R η hη hη' X hXR l hl z hz k hk1 hkX
  have hB : η * (1 - η) ^ 2 * ((((X - 1).factorial : ℕ)) : ℝ) ^ 2 / R ^ (2 * X + 1) ≤
      ‖bprod R X z‖ :=
    bprod_lower_assemb R η hη hη' X hX hXR l hl z hz hpair
  -- Stirling
  have hD : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) ≤
      ((((X - 1).factorial : ℕ)) : ℝ) ^ 2 := stirling_fact_lower X hX
  -- arithmetic
  have hF2 : 2 * Real.pi * (X : ℝ) ^ (2 * X - 1) * Real.exp (-(2 * (X : ℝ))) ≤
      ((((X - 1).factorial : ℕ) : ℝ) ^ 2) := hD
  have harith := ratio24_arith X hX R η M ((((X - 1).factorial : ℕ) : ℝ) ^ 2) hRpos hη
    (by linarith) hM1 hF2
  have hCnn : 0 ≤ (2 * Real.pi * η)⁻¹ * (1 - η)⁻¹ ^ 2 * (X : ℝ) ^ 2 * Real.exp (2 * X) *
      M ^ (2 * X + 1) := by positivity
  exact le_trans hA' (le_trans harith (mul_le_mul_of_nonneg_right hB hCnn))

end Work.BW

end

/- SOURCE: Submission.Work.BW.num19_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num19_int`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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
| `kummer_odd_step` | (29), odd `s` | 1–1.5 | `Qdesc_half_split`, `Qdesc_val_mem`, `kummer_indep` |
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

set_option maxHeartbeats 1000000


namespace Work.BW

private lemma bwLocal469_num19_pxi_le_one (r : ℕ) : pxi r ≤ 1 := by
  rw [pxi]
  have h : (0:ℝ) ≤ 0.536 / (r:ℝ) := by positivity
  linarith

private lemma bwLocal469_num19_pxi_ge {r : ℕ} (hr : 2 ≤ r) : (0.732:ℝ) ≤ pxi r := by
  rw [pxi]
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have h : 0.536 / (r:ℝ) ≤ 0.536/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrR
  linarith

private lemma bwLocal469_num19_pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by linarith [bwLocal469_num19_pxi_ge hr]

private lemma bwLocal469_num19_pxi_mono {r r₀ : ℕ} (h : r₀ ≤ r) (hr₀ : 1 ≤ r₀) : pxi r₀ ≤ pxi r := by
  rw [pxi, pxi]
  have h1 : (0:ℝ) < r₀ := by exact_mod_cast (by omega : 0 < r₀)
  have h3 : (r₀:ℝ) ≤ r := by exact_mod_cast h
  have : 0.536 / (r:ℝ) ≤ 0.536 / (r₀:ℝ) := div_le_div_of_nonneg_left (by norm_num) h1 h3
  linarith

private lemma bwLocal469_num19_pxi_neglog_le {r : ℕ} (hr : 2 ≤ r) : (r:ℝ) * (-Real.log (pxi r)) ≤ 0.68 := by
  have hxpos : 0 < pxi r := bwLocal469_num19_pxi_pos hr
  have hlog : -Real.log (pxi r) = 2 * Real.log (Real.sqrt (1/pxi r)) := by
    rw [← Real.log_inv (pxi r)]
    rw [one_div, ← Real.sq_sqrt (show (0:ℝ) ≤ (pxi r)⁻¹ by positivity)]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt (1/pxi r)) ≤ Real.sqrt (1/pxi r) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hr0 : (0:ℝ) ≤ (r:ℝ) := by positivity
  have h2 : (r:ℝ) * (-Real.log (pxi r)) ≤ (r:ℝ) * (2 * (Real.sqrt (1/pxi r) - 1)) := by
    rw [hlog]; exact mul_le_mul_of_nonneg_left (by linarith) hr0
  have hwsq : Real.sqrt (pxi r) * Real.sqrt (pxi r) = pxi r := by
    rw [← pow_two]; exact Real.sq_sqrt (le_of_lt hxpos)
  have hwpos : 0 < Real.sqrt (pxi r) := Real.sqrt_pos.mpr hxpos
  have hr1 : (r:ℝ) * (1 - pxi r) = 0.536 := by rw [pxi]; field_simp; ring
  have halg : (r:ℝ) * (2 * (Real.sqrt (1/pxi r) - 1)) = 1.072/(pxi r + Real.sqrt (pxi r)) := by
    have hs : Real.sqrt (1/pxi r) = (Real.sqrt (pxi r))⁻¹ := by rw [one_div, Real.sqrt_inv]
    rw [hs, eq_div_iff (by positivity : pxi r + Real.sqrt (pxi r) ≠ 0)]
    field_simp
    ring_nf
    nlinarith [hwsq, hr1, hwpos]
  have hden : (1.587:ℝ) ≤ pxi r + Real.sqrt (pxi r) := by
    have h1 : (0.732:ℝ) ≤ pxi r := bwLocal469_num19_pxi_ge hr
    have h2 : (0.855:ℝ) ≤ Real.sqrt (pxi r) := Real.le_sqrt_of_sq_le (by linarith [h1])
    linarith
  calc (r:ℝ) * (-Real.log (pxi r)) ≤ (r:ℝ) * (2 * (Real.sqrt (1/pxi r) - 1)) := h2
    _ = 1.072/(pxi r + Real.sqrt (pxi r)) := halg
    _ ≤ 1.072/1.587 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    _ ≤ 0.68 := by norm_num

private lemma bwLocal469_num19_pxi_pow_r_ge_half {r : ℕ} (hr : 2 ≤ r) : (1/2:ℝ) ≤ pxi r ^ r := by
  have hxpos : 0 < pxi r := bwLocal469_num19_pxi_pos hr
  have hge : Real.log (1/2) ≤ Real.log (pxi r ^ r) := by
    rw [Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    have hb := bwLocal469_num19_pxi_neglog_le hr
    have h2 := Real.log_two_gt_d9
    linarith
  have hpos : 0 < pxi r ^ r := pow_pos hxpos r
  have := Real.exp_le_exp.mpr hge
  rwa [Real.exp_log (by norm_num), Real.exp_log hpos] at this

private lemma bwLocal469_num19_exp_neg_ge : (0.585:ℝ) ≤ Real.exp (-0.536) := by
  have h : Real.exp (0.536:ℝ) ≤ 1.7092 := by
    have hb := Real.exp_bound' (x := (0.536:ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ] at hb
    linarith
  have hpos : 0 < Real.exp (0.536:ℝ) := Real.exp_pos _
  have h2 : (1.7092:ℝ)⁻¹ ≤ (Real.exp (0.536:ℝ))⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hpos h
  have h3 : (0.585:ℝ) ≤ (1.7092:ℝ)⁻¹ := by norm_num
  rw [Real.exp_neg]
  linarith

private lemma bwLocal469_num19_pxi_pow_ge_exp {r : ℕ} (hr : 2 ≤ r) : Real.exp (-0.536) ≤ pxi r ^ (r-1) := by
  have hxpos : 0 < pxi r := bwLocal469_num19_pxi_pos hr
  have h1 : -Real.log (pxi r) ≤ 1/pxi r - 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (pxi r)⁻¹ by positivity)
    rw [Real.log_inv] at h
    rw [one_div]; exact h
  have hr1ge : (0:ℝ) ≤ ((r-1:ℕ):ℝ) := by positivity
  have h2 : ((r-1:ℕ):ℝ) * (-Real.log (pxi r)) ≤ ((r-1:ℕ):ℝ) * (1/pxi r - 1) :=
    mul_le_mul_of_nonneg_left h1 hr1ge
  have h3 : ((r-1:ℕ):ℝ) * (1/pxi r - 1) ≤ 0.536 := by
    have hrge1 : 1 ≤ r := by omega
    have hrr : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hden : (0:ℝ) < (r:ℝ) - 0.536 := by linarith
    have hx : pxi r = ((r:ℝ) - 0.536)/(r:ℝ) := by rw [pxi]; field_simp
    rw [Nat.cast_sub hrge1, Nat.cast_one, hx]
    rw [one_div, inv_div]
    have key : (r:ℝ)/((r:ℝ) - 0.536) - 1 = 0.536/((r:ℝ) - 0.536) := by field_simp; ring
    rw [key]
    have hcleared : ((r:ℝ) - 1) * 0.536 ≤ 0.536 * ((r:ℝ) - 0.536) := by nlinarith
    calc ((r:ℝ) - 1) * (0.536/((r:ℝ)-0.536)) = (((r:ℝ)-1)*0.536)/((r:ℝ)-0.536) := by ring
      _ ≤ 0.536 := (div_le_iff₀ hden).mpr hcleared
  have h4 : ((r-1:ℕ):ℝ) * (-Real.log (pxi r)) ≤ 0.536 := le_trans h2 h3
  have h5 : Real.log (Real.exp (-0.536)) ≤ Real.log (pxi r ^ (r-1)) := by
    rw [Real.log_exp, Real.log_pow]
    linarith
  exact (Real.log_le_log_iff (Real.exp_pos _) (pow_pos hxpos _)).mp h5

private lemma bwLocal469_num19_pxi_pow_j_ge_exp {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r - 1) : Real.exp (-0.536) ≤ pxi r ^ j := by
  have hxpos : 0 < pxi r := bwLocal469_num19_pxi_pos hr
  have hxle1 : pxi r ≤ 1 := bwLocal469_num19_pxi_le_one r
  have hmono : pxi r ^ (r-1) ≤ pxi r ^ j := pow_le_pow_of_le_one (le_of_lt hxpos) hxle1 hj
  linarith [bwLocal469_num19_pxi_pow_ge_exp hr]

/-- BW §19 numerics, integer extrapolation step `j → j+1` at descent level `J` (`0 ≤ j ≤ r−2`), in units `S'D` resp. `SD` with `S' = 2^jS^{(J)}`, `T' = [(1−ξ)ξ^jT^{(J)}]`. 𝒥-part (p. 53–54): `2^{-j}(0·735ξ^{j+rJ} + 1·055 + 0·044J/log(2rd)) + 9·275(2ξ^r)^{-J} − 16·13ξ^j ≤ −0·05` (BW's `(1·79/2^j) + 9·275 − 16·13ξ^j ≤ −0·05` at `J = 0`). ℐ-part (p. 54): `3·422·2^j(6·3ξ^j + q) + 0·735ξ^{j+rJ} + 1·133 + 3·03·2^j(2ξ^r)^{-J} + 0·044J/log(2rd) − 9·2^r ≤ −2·2·2^r`, where `q = ξ^{-rJ}/D` accounts for the `+1` in `S'(T'+1)` (BW drop it). Checked numerically for `r ≤ 1000`, `d ≤ 10^6`, all `J ≤ I*`, all `j` (worst margins −0·171 and −2·39·2^r; 3·422 = 3·42 + 0·002 replaces BW's 3·41 + 0·002, see `num_blaschke_eta`). -/
theorem num19_int {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : (J : ℝ) ≤ 50 * Real.log (2 * r * d)) (j : ℕ) (hj : j + 2 ≤ r) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ (2 * pxi r ^ r)⁻¹ ^ J / r)
    (hq2 : q ≤ (pxi r ^ r)⁻¹ ^ J / (2 * (r : ℝ) ^ r * 32 ^ (r + 1) * d * Real.log (2 * r * d))) :
    (2 : ℝ)⁻¹ ^ j * (0.735 * pxi r ^ (j + r * J) + 1.055 + 0.044 * J / Real.log (2 * r * d)) +
        9.275 * (2 * pxi r ^ r)⁻¹ ^ J - 16.13 * pxi r ^ j ≤ -0.05 ∧
      3.422 * 2 ^ j * (6.3 * pxi r ^ j + q) + 0.735 * pxi r ^ (j + r * J) + 1.133 +
        3.03 * 2 ^ j * (2 * pxi r ^ r)⁻¹ ^ J + 0.044 * J / Real.log (2 * r * d) - 9 * 2 ^ r ≤
        -2.2 * 2 ^ r := by

  constructor
  · -- ===== J-part =====
    have hx0 : 0 < pxi r := bwLocal469_num19_pxi_pos hr
    have hx1 : pxi r ≤ 1 := bwLocal469_num19_pxi_le_one r
    have hrd : (1:ℝ) < 2 * (r:ℝ) * (d:ℝ) := by
      have h1 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
      have h2 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      nlinarith
    have hlogpos : 0 < Real.log (2 * (r:ℝ) * (d:ℝ)) := Real.log_pos hrd
    have hcJ : 0.044 * (J:ℝ) / Real.log (2 * (r:ℝ) * (d:ℝ)) ≤ 2.2 := by
      rw [div_le_iff₀ hlogpos]; nlinarith [hJ]
    have hw0 : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ j := by positivity
    have hu1 : pxi r ^ j ≤ 1 := pow_le_one₀ (le_of_lt hx0) hx1
    have hXJ : pxi r ^ (j + r*J) ≤ pxi r ^ j :=
      pow_le_pow_of_le_one (le_of_lt hx0) hx1 (Nat.le_add_right j (r*J))
    have hB1 : 1 ≤ 2 * pxi r ^ r := by have := bwLocal469_num19_pxi_pow_r_ge_half hr; linarith
    have hBin : (2 * pxi r ^ r)⁻¹ ^ J ≤ 1 := by
      rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have hwx : (2:ℝ)⁻¹^j * pxi r^j ≤ (2:ℝ)⁻¹^j := by
      simpa using mul_le_mul_of_nonneg_left hu1 hw0
    have hwc : (2:ℝ)⁻¹^j * (0.044 * (J:ℝ) / Real.log (2 * (r:ℝ) * (d:ℝ))) ≤ (2:ℝ)⁻¹^j * 2.2 :=
      mul_le_mul_of_nonneg_left hcJ hw0
    have hXJ' : (2:ℝ)⁻¹^j * (0.735 * pxi r ^ (j + r*J)) ≤ (2:ℝ)⁻¹^j * (0.735 * pxi r ^ j) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hXJ]) hw0
    have hmain : (2 : ℝ)⁻¹ ^ j * (0.735 * pxi r ^ (j + r * J) + 1.055 + 0.044 * J / Real.log (2 * r * d)) +
        9.275 * (2 * pxi r ^ r)⁻¹ ^ J - 16.13 * pxi r ^ j ≤
        3.99 * (2:ℝ)⁻¹^j + 9.275 - 16.13 * pxi r^j := by
      nlinarith [hXJ', hBin, hwx, hwc]
    rcases lt_or_ge j 6 with h6 | h6
    · interval_cases j
      · norm_num at hmain; linarith
      · have hp : (pxi 3)^1 ≤ (pxi r)^1 :=
          pow_le_pow_left₀ (le_of_lt (bwLocal469_num19_pxi_pos (by omega))) (bwLocal469_num19_pxi_mono (r₀ := 3) (by omega) (by norm_num)) 1
        have h5 : (3.99:ℝ) * (2:ℝ)⁻¹^1 + 9.275 - 16.13 * (pxi 3)^1 ≤ -0.05 := by norm_num [pxi]
        nlinarith [hmain, hp, h5]
      · have hp : (pxi 4)^2 ≤ (pxi r)^2 :=
          pow_le_pow_left₀ (le_of_lt (bwLocal469_num19_pxi_pos (by omega))) (bwLocal469_num19_pxi_mono (r₀ := 4) (by omega) (by norm_num)) 2
        have h5 : (3.99:ℝ) * (2:ℝ)⁻¹^2 + 9.275 - 16.13 * (pxi 4)^2 ≤ -0.05 := by norm_num [pxi]
        nlinarith [hmain, hp, h5]
      · have hp : (pxi 5)^3 ≤ (pxi r)^3 :=
          pow_le_pow_left₀ (le_of_lt (bwLocal469_num19_pxi_pos (by omega))) (bwLocal469_num19_pxi_mono (r₀ := 5) (by omega) (by norm_num)) 3
        have h5 : (3.99:ℝ) * (2:ℝ)⁻¹^3 + 9.275 - 16.13 * (pxi 5)^3 ≤ -0.05 := by norm_num [pxi]
        nlinarith [hmain, hp, h5]
      · have hp : (pxi 6)^4 ≤ (pxi r)^4 :=
          pow_le_pow_left₀ (le_of_lt (bwLocal469_num19_pxi_pos (by omega))) (bwLocal469_num19_pxi_mono (r₀ := 6) (by omega) (by norm_num)) 4
        have h5 : (3.99:ℝ) * (2:ℝ)⁻¹^4 + 9.275 - 16.13 * (pxi 6)^4 ≤ -0.05 := by norm_num [pxi]
        nlinarith [hmain, hp, h5]
      · have hp : (pxi 7)^5 ≤ (pxi r)^5 :=
          pow_le_pow_left₀ (le_of_lt (bwLocal469_num19_pxi_pos (by omega))) (bwLocal469_num19_pxi_mono (r₀ := 7) (by omega) (by norm_num)) 5
        have h5 : (3.99:ℝ) * (2:ℝ)⁻¹^5 + 9.275 - 16.13 * (pxi 7)^5 ≤ -0.05 := by norm_num [pxi]
        nlinarith [hmain, hp, h5]
    · have hw6 : (2:ℝ)⁻¹^j ≤ (2:ℝ)⁻¹^6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h6
      have hu : Real.exp (-0.536) ≤ pxi r ^ j := bwLocal469_num19_pxi_pow_j_ge_exp hr (by omega)
      have he : (0.585:ℝ) ≤ pxi r^j := le_trans bwLocal469_num19_exp_neg_ge hu
      have h64 : (2:ℝ)⁻¹^6 = 1/64 := by norm_num
      rw [h64] at hw6
      nlinarith [hmain, hw6, he]
  · -- ===== I-part =====
    have hx0 : 0 < pxi r := bwLocal469_num19_pxi_pos hr
    have hx1 : pxi r ≤ 1 := bwLocal469_num19_pxi_le_one r
    have hrd : (1:ℝ) < 2 * (r:ℝ) * (d:ℝ) := by
      have h1 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
      have h2 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      nlinarith
    have hlogpos : 0 < Real.log (2 * (r:ℝ) * (d:ℝ)) := Real.log_pos hrd
    have hcJ : 0.044 * (J:ℝ) / Real.log (2 * (r:ℝ) * (d:ℝ)) ≤ 2.2 := by
      rw [div_le_iff₀ hlogpos]; nlinarith [hJ]
    have hB1 : 1 ≤ 2 * pxi r ^ r := by have := bwLocal469_num19_pxi_pow_r_ge_half hr; linarith
    have hBin : (2 * pxi r ^ r)⁻¹ ^ J ≤ 1 := by
      rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    rcases eq_or_lt_of_le hr with h2 | hlt
    · -- r = 2
      subst h2
      have hj0 : j = 0 := by omega
      subst hj0
      norm_num at hq1 hq2 hJ ⊢
      rw [pow_mul]
      set A : ℝ := pxi 2 ^ 2 with hA
      set Bin : ℝ := (A⁻¹ * (1/2))^J with hBin
      have hAval : A = 0.535824 := by rw [hA]; norm_num [pxi]
      have hApos : 0 < A := by rw [hAval]; norm_num
      have hA1 : A ≤ 1 := by rw [hAval]; norm_num
      have hBin0 : (0:ℝ) ≤ Bin := by rw [hBin]; positivity
      have hBinle : Bin ≤ 1 := by
        rw [hBin]
        exact pow_le_one₀ (by positivity) (by rw [hAval]; norm_num)
      have hAJ1 : A^J ≤ 1 := pow_le_one₀ (le_of_lt hApos) hA1
      have hL : (1.3862:ℝ) ≤ Real.log (4 * (d:ℝ)) := by
        have h4d : (4:ℝ) ≤ 4 * (d:ℝ) := by
          have : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
          nlinarith
        have h1 : Real.log (4:ℝ) ≤ Real.log (4 * (d:ℝ)) := Real.log_le_log (by norm_num) h4d
        have h3 : (1.3862:ℝ) ≤ Real.log (4:ℝ) := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
          push_cast
          linarith [Real.log_two_gt_d9]
        exact le_trans h3 h1
      have hLpos : 0 < Real.log (4 * (d:ℝ)) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.3862) hL
      rcases lt_or_ge J 13 with hJ13 | hJ13
      · -- J ≤ 12
        have h2J : (2:ℝ)^J ≤ 4096 := by
          have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : J ≤ 12)
          norm_num at h; exact h
        have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
        have hD : (363000:ℝ) ≤ 262144 * (d:ℝ) * Real.log (4 * (d:ℝ)) := by
          calc (363000:ℝ) ≤ 262144 * 1 * 1.3862 := by norm_num
            _ ≤ 262144 * (d:ℝ) * Real.log (4 * (d:ℝ)) := by
                have h1 : (262144:ℝ) * 1 ≤ 262144 * (d:ℝ) :=
                  mul_le_mul_of_nonneg_left hd1 (by norm_num)
                have h2 : (262144 * (d:ℝ)) * 1.3862 ≤ (262144 * (d:ℝ)) * Real.log (4 * (d:ℝ)) :=
                  mul_le_mul_of_nonneg_left hL (by positivity)
                calc 262144 * 1 * 1.3862 = (262144 * 1) * 1.3862 := by ring
                  _ ≤ (262144 * (d:ℝ)) * 1.3862 := mul_le_mul_of_nonneg_right h1 (by norm_num)
                  _ ≤ _ := h2
        have hAinv : (A^J)⁻¹ = 2^J * Bin := by
          rw [hBin, ← inv_pow, mul_pow]
          rw [show (2:ℝ)^J * ((A⁻¹)^J * (1/2:ℝ)^J) = (A⁻¹)^J * ((2:ℝ)^J * (1/2:ℝ)^J) by ring]
          rw [show (2:ℝ)^J * (1/2:ℝ)^J = 1 by rw [← mul_pow]; norm_num, mul_one]
        have hq2' : q ≤ (2:ℝ)^J * Bin / 363000 := by
          have h := hq2
          rw [hAinv] at h
          exact le_trans h (div_le_div_of_nonneg_left (by positivity) (by norm_num) hD)
        have hq2'' : 3.422 * q ≤ 0.03862 * Bin := by
          calc 3.422 * q ≤ 3.422 * ((2:ℝ)^J * Bin / 363000) := by linarith [hq2']
            _ = (3.422 * (2:ℝ)^J / 363000) * Bin := by ring
            _ ≤ (3.422 * 4096 / 363000) * Bin := by
                apply mul_le_mul_of_nonneg_right _ hBin0
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2J (by norm_num)) (by norm_num)
            _ ≤ 0.03862 * Bin := by
                apply mul_le_mul_of_nonneg_right _ hBin0
                norm_num
        have hcJ12 : 0.044 * (J:ℝ) / Real.log (4 * (d:ℝ)) ≤ 0.381 := by
          rw [div_le_iff₀ hLpos]
          have hJ12 : (J:ℝ) ≤ 12 := by exact_mod_cast (by omega : J ≤ 12)
          nlinarith [hL, hJ12]
        nlinarith [hq2'', hAJ1, hcJ12, hBinle, hBin0]
      · -- J ≥ 13
        have hq1' : q ≤ Bin / 2 := hq1
        have hBin13 : Bin ≤ 0.407 := by
          rw [hBin]
          rw [show A⁻¹ * (1/2:ℝ) = (2 * A)⁻¹ by rw [mul_inv, one_div]; exact mul_comm _ _]
          rw [inv_pow]
          have h1 : (2 * A)^13 ≤ (2 * A)^J :=
            pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2 * A) (by omega : 13 ≤ J)
          have h2 : (2.4582:ℝ) ≤ (2 * A)^13 := by
            rw [show (2 * A)^13 = (2 * (0.535824:ℝ))^13 by rw [hAval]]
            norm_num
          have hpos : 0 < (2 * A)^J := by rw [hAval]; positivity
          have h3 : ((2 * A)^J)⁻¹ ≤ ((2.4582:ℝ))⁻¹ := by
            rw [inv_le_inv₀ hpos (by norm_num)]; linarith
          have h4 : ((2.4582:ℝ))⁻¹ ≤ 0.407 := by norm_num
          linarith
        have hAJ13 : A^J ≤ 0.001 := by
          have h := pow_le_pow_of_le_one (le_of_lt hApos) hA1 (by omega : 13 ≤ J)
          have h2' : ((0.535824:ℝ))^13 ≤ 0.001 := by norm_num
          calc A^J ≤ A^13 := h
            _ ≤ ((0.535824:ℝ))^13 := by rw [hAval]
            _ ≤ 0.001 := h2'
        have hcJ13 : 0.044 * (J:ℝ) / Real.log (4 * (d:ℝ)) ≤ 2.2 := by
          rw [div_le_iff₀ hLpos]
          nlinarith [hJ]
        have hq1'' : 3.422 * q ≤ 1.711 * Bin := by
          calc 3.422 * q ≤ 3.422 * (Bin/2) := mul_le_mul_of_nonneg_left hq1' (by norm_num)
            _ = 1.711 * Bin := by ring
        nlinarith [hq1'', hBin13, hAJ13, hcJ13, hBin0]
    · -- 3 ≤ r
      have hr3 : 3 ≤ r := by omega
      have hxpow : pxi r ^ (r-2) ≤ 0.83 := by
        rcases eq_or_lt_of_le hr3 with h3 | h4
        · rw [← h3]; norm_num [pxi]
        · have hx86 : (0.866:ℝ) ≤ pxi r := by
            have h : pxi 4 ≤ pxi r := bwLocal469_num19_pxi_mono (r₀ := 4) (by omega) (by norm_num)
            have h4' : pxi 4 = 0.866 := by norm_num [pxi]
            rw [h4'] at h; exact h
          have hlog83 : (-0.268:ℝ) ≤ Real.log 0.83 := by
            have hexp : Real.exp (-0.268) ≤ 0.83 := by
              rw [Real.exp_neg]
              have h : (1.268:ℝ) ≤ Real.exp 0.268 := by
                have := Real.add_one_le_exp (0.268:ℝ); linarith
              have hpos : 0 < Real.exp (0.268:ℝ) := Real.exp_pos _
              have h2 : (Real.exp (0.268:ℝ))⁻¹ ≤ (1.268:ℝ)⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1.268) h
              have h3 : (1.268:ℝ)⁻¹ ≤ 0.83 := by norm_num
              exact le_trans h2 h3
            exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
          have hxlog : ((r-2:ℕ):ℝ) * Real.log (pxi r) ≤ -0.268 := by
            have hxle : Real.log (pxi r) ≤ -0.536/(r:ℝ) := by
              have h := Real.log_le_sub_one_of_pos hx0
              have : pxi r - 1 = -0.536/(r:ℝ) := by rw [pxi]; ring
              linarith
            have hr2 : (0:ℝ) ≤ ((r-2:ℕ):ℝ) := by positivity
            have h2 : ((r-2:ℕ):ℝ) * (-0.536/(r:ℝ)) ≤ -0.268 := by
              have hr4 : (4:ℝ) ≤ (r:ℝ) := by exact_mod_cast (by omega : 4 ≤ r)
              have hrpos : (0:ℝ) < (r:ℝ) := by linarith
              rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
              have heq : ((r:ℝ) - 2) * (-0.536/(r:ℝ)) = -((0.536*((r:ℝ)-2))/(r:ℝ)) := by ring
              rw [heq, neg_le_neg_iff, le_div_iff₀ hrpos]
              nlinarith
            nlinarith [hxle, hr2]
          exact (Real.log_le_log_iff (pow_pos hx0 _) (by norm_num)).mp (by
            rw [Real.log_pow]; exact le_trans hxlog hlog83)
      have hT : 2^j * pxi r^j ≤ 2^(r-2) * 0.83 := by
        have h2x : (1:ℝ) ≤ 2 * pxi r := by nlinarith [bwLocal469_num19_pxi_ge hr]
        have h := pow_le_pow_right₀ h2x (by omega : j ≤ r - 2)
        simp only [mul_pow] at h
        calc 2^j * pxi r^j ≤ 2^(r-2) * pxi r^(r-2) := h
          _ ≤ 2^(r-2) * 0.83 := by apply mul_le_mul_of_nonneg_left hxpow; positivity
      have hS : 2^j * ((2*pxi r^r)⁻¹^J) ≤ 2^(r-2) := by
        have h1 : (2:ℝ)^j ≤ 2^(r-2) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j ≤ r - 2)
        calc 2^j * ((2*pxi r^r)⁻¹^J) ≤ 2^j * 1 := mul_le_mul_of_nonneg_left hBin (by positivity)
          _ ≤ 2^(r-2) := by rw [mul_one]; exact h1
      have hq3 : 3.422 * 2^j * q ≤ (3.422/(r:ℝ)) * (2^j * ((2*pxi r^r)⁻¹^J)) := by
        have hr' : (0:ℝ) < (r:ℝ) := by positivity
        calc 3.422 * 2^j * q ≤ 3.422 * 2^j * (((2*pxi r^r)⁻¹^J)/r) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hq1
          _ = (3.422/(r:ℝ)) * (2^j * ((2*pxi r^r)⁻¹^J)) := by ring
      have hI3 : 21.5586 * (2^j * pxi r^j) + 3.422 * 2^j * q + 0.735 * pxi r ^ (j + r*J) + 1.133 +
          3.03 * (2^j * ((2 * pxi r ^ r)⁻¹ ^ J)) + 0.044 * J / Real.log (2 * r * d) - 9 * 2 ^ r
          ≤ 2^(r-2) * (21.5586 * 0.83 + 3.422/(r:ℝ) + 3.03) + 4.068 - 9*2^r := by
        have h0 : 0.735 * pxi r ^ (j + r*J) ≤ 0.735 := by
          have := pow_le_one₀ (le_of_lt hx0) hx1 (n := j + r*J); nlinarith
        have hA : 21.5586 * (2^j * pxi r^j) ≤ 2^(r-2) * (21.5586 * 0.83) := by
          calc 21.5586 * (2^j * pxi r^j) ≤ 21.5586 * (2^(r-2) * 0.83) :=
                mul_le_mul_of_nonneg_left hT (by norm_num)
            _ = 2^(r-2) * (21.5586 * 0.83) := by ring
        have hB : (3.422/(r:ℝ)) * (2^j * ((2*pxi r^r)⁻¹^J)) ≤ (3.422/(r:ℝ)) * 2^(r-2) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
        have hC : 3.03 * (2^j * ((2*pxi r^r)⁻¹^J)) ≤ 3.03 * 2^(r-2) :=
          mul_le_mul_of_nonneg_left hS (by norm_num)
        nlinarith [hq3, hA, hB, hC, h0, hcJ]
      have hfinal : 2^(r-2) * (21.5586 * 0.83 + 3.422/(r:ℝ) + 3.03) + 4.068 - 9*2^r ≤ -2.2 * 2^r := by
        have hr3' : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr3
        have hle : 3.422/(r:ℝ) ≤ 3.422/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr3'
        have h2 : (2:ℝ) ≤ 2^(r-2) := by
          have : (1:ℕ) ≤ r - 2 := by omega
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) this
        have hpow : (2:ℝ)^r = 4 * 2^(r-2) := by
          rw [show r = (r-2)+2 by omega, pow_add]; norm_num; ring
        nlinarith [hle, h2, hpow]
      have hkey : 3.422 * 2 ^ j * (6.3 * pxi r ^ j + q) + 0.735 * pxi r ^ (j + r * J) + 1.133 +
          3.03 * 2 ^ j * (2 * pxi r ^ r)⁻¹ ^ J + 0.044 * J / Real.log (2 * r * d) - 9 * 2 ^ r =
        21.5586 * (2^j * pxi r^j) + 3.422 * 2^j * q + 0.735 * pxi r ^ (j + r*J) + 1.133 +
          3.03 * (2^j * ((2 * pxi r ^ r)⁻¹ ^ J)) + 0.044 * J / Real.log (2 * r * d) - 9 * 2 ^ r := by
        ring
      exact le_trans (le_of_eq hkey) (le_trans hI3 hfinal)

end Work.BW

end
