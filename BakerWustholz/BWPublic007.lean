/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic007B
public import BakerWustholz.Compat007
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.est15_mon1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- The logarithmic height `logHeight₁ y` dominates the sum of the contributions of all
finite places together with the contributions of all but one infinite place: the omitted
infinite place `v₀` contributes the nonnegative amount `v₀.mult * log⁺ (v₀ y)`.

This is the "monotonicity" half of the place decomposition of `logHeight₁`
(`NumberField.logHeight₁_eq`), as used in estimate (15) of Baker–Wüstholz. -/
theorem est15_mon1 {K : Type*} [Field K] [NumberField K]
    (v₀ : NumberField.InfinitePlace K) [DecidableEq (NumberField.InfinitePlace K)] (y : K) :
    (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w y))
      + (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w y))
      ≤ Height.logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hsub : Finset.univ.erase v₀ ⊆ (Finset.univ : Finset (NumberField.InfinitePlace K)) := by
    intro x _; exact Finset.mem_univ x
  have hnn : ∀ x ∈ (Finset.univ : Finset (NumberField.InfinitePlace K)),
      x ∉ Finset.univ.erase v₀ → 0 ≤ ((x.mult : ℕ) : ℝ) * Real.posLog (x y) := by
    intro x _ hx
    have hx' : x = v₀ := by
      by_contra h
      exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩)
    subst hx'
    exact mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn) le_rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_mon_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Interchange of a `finsum` with a finite sum of functions of finite support:
`∑ᶠ a, ∑ i, f i a = ∑ i, ∑ᶠ a, f i a`. -/
lemma finsum_sum_univ {ι α : Type*} [Fintype ι] {f : ι → α → ℝ}
    (h : ∀ i, Function.HasFiniteSupport (f i)) :
    (∑ᶠ a, ∑ i : ι, f i a) = ∑ i, ∑ᶠ a, f i a := by
  classical
  have hmem : ∀ i (a : α), a ∈ (h i).toFinset ↔ f i a ≠ 0 := fun i a =>
    Iff.trans (Set.Finite.mem_toFinset _) Function.mem_support
  have hsub_i : ∀ i, Function.support (f i) ⊆
      (((Finset.univ.biUnion (fun i => (h i).toFinset) : Finset α)) : Set α) := by
    intro i a ha
    rw [Function.mem_support] at ha
    exact Finset.subset_biUnion_of_mem (fun i => (h i).toFinset) (Finset.mem_univ i)
      ((hmem i a).mpr ha)
  have hsub_sum : Function.support (fun a => ∑ i, f i a) ⊆
      (((Finset.univ.biUnion (fun i => (h i).toFinset) : Finset α)) : Set α) := by
    intro a ha
    by_contra hcon
    rw [Function.mem_support] at ha
    exact ha (Finset.sum_eq_zero (fun i _ => by
      by_contra hne
      exact hcon (Finset.subset_biUnion_of_mem (fun i => (h i).toFinset) (Finset.mem_univ i)
        ((hmem i a).mpr hne))))
  rw [finsum_eq_finsetSum_of_support_subset _ hsub_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl
    (fun i _ => (finsum_eq_finsetSum_of_support_subset _ (hsub_i i)).symm)

theorem est15_mon_bound {K : Type*} [Field K] [NumberField K] {r : ℕ} {σ : Fin r → ℝ}
    (v₀ : NumberField.InfinitePlace K) [DecidableEq (NumberField.InfinitePlace K)]
    (β : Fin r → K) (J : ℕ) (s : ℤ)
    (hβ : (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
        ((∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))
          + (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j))))) ≤ acD K σ) :
    (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * estMon K σ β J s w)
      + (∑ᶠ w : NumberField.FinitePlace K, estMon K σ β J s w)
    ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ := by
  classical
  -- ### Finite support of the finite-place summands
  have hfs : ∀ j : Fin r, Function.HasFiniteSupport
      (fun w : NumberField.FinitePlace K => Real.posLog (w (β j))) := by
    intro j
    by_cases hj : β j = 0
    · rw [hj]
      simp [Function.HasFiniteSupport, Function.support]
    · exact LiouvilleAux.posLog_hasFiniteSupport (β j) hj
  have hfs_mul : ∀ j : Fin r, Function.HasFiniteSupport
      (fun w : NumberField.FinitePlace K =>
        (pDj r (dK K) σ j : ℝ) * Real.posLog (w (β j))) := by
    intro j
    refine (hfs j).subset ?_
    intro w hw
    rw [Function.mem_support] at hw ⊢
    intro h
    exact hw (by rw [h, mul_zero])
  -- ### The finite-place part factors out the common scalar
  have hfin : (∑ᶠ w : NumberField.FinitePlace K, estMon K σ β J s w)
      = (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
          (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j))) := by
    have e1 : (∑ᶠ w : NumberField.FinitePlace K, estMon K σ β J s w)
        = ∑ᶠ w : NumberField.FinitePlace K,
            (((|s| : ℤ) : ℝ) / 2 ^ J) *
              ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Real.posLog (w (β j)) :=
      finsum_congr (fun w => by rw [estMon])
    have e2 : (∑ᶠ w : NumberField.FinitePlace K,
            (((|s| : ℤ) : ℝ) / 2 ^ J) *
              ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Real.posLog (w (β j)))
        = (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ᶠ w : NumberField.FinitePlace K,
              ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Real.posLog (w (β j)) :=
      (mul_finsum _ _).symm
    rw [e1, e2, finsum_sum_univ hfs_mul]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (mul_finsum _ _).symm)
  -- ### The infinite-place part factors out the common scalar
  have hinf : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * estMon K σ β J s w)
      = (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
          (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j))) := by
    have e1 : ∀ w : NumberField.InfinitePlace K, ((w.mult : ℕ) : ℝ) * estMon K σ β J s w
        = ∑ j : Fin r, (((|s| : ℤ) : ℝ) / 2 ^ J) *
            ((pDj r (dK K) σ j : ℝ) * (((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))) := by
      intro w
      rw [estMon, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have e1' : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * estMon K σ β J s w)
        = ∑ w ∈ Finset.univ.erase v₀, ∑ j : Fin r, (((|s| : ℤ) : ℝ) / 2 ^ J) *
            ((pDj r (dK K) σ j : ℝ) * (((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))) :=
      Finset.sum_congr rfl (fun w _ => e1 w)
    rw [e1', Finset.sum_comm]
    have key : ∀ j : Fin r,
        (∑ w ∈ Finset.univ.erase v₀, (((|s| : ℤ) : ℝ) / 2 ^ J) *
            ((pDj r (dK K) σ j : ℝ) * (((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))))
        = (((|s| : ℤ) : ℝ) / 2 ^ J) * ((pDj r (dK K) σ j : ℝ) *
            (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))) := by
      intro j
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j _ => key j)]
    exact (Finset.mul_sum Finset.univ
      (fun j : Fin r => (pDj r (dK K) σ j : ℝ) *
        (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j))))
      (((|s| : ℤ) : ℝ) / 2 ^ J)).symm
  -- ### Split the hypothesis into its infinite- and finite-place parts
  have hXY : ((∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
          (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j))))
      + (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
          (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j))))) ≤ acD K σ := by
    have hsplit : (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
          ((∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))
            + (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j)))))
        = (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
            (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j))))
          + (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
            (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j)))) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit] at hβ
    exact hβ
  -- ### Assemble
  have hLHS : (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * estMon K σ β J s w)
      + (∑ᶠ w : NumberField.FinitePlace K, estMon K σ β J s w)
      = (((|s| : ℤ) : ℝ) / 2 ^ J) *
          ((∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
              (∑ w ∈ Finset.univ.erase v₀, ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j))))
            + (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
              (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j))))) := by
    rw [hinf, hfin, ← mul_add]
  rw [hLHS]
  have hc_nonneg : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) / 2 ^ J := by
    have h1 : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg s
    have h2 : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    exact div_nonneg h1 h2.le
  exact mul_le_mul_of_nonneg_left hXY hc_nonneg

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_kum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `num_kum`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

private lemma bwLocal381_log2_le_log_2rd {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    Real.log 2 ≤ Real.log (2 * r * d) := by
  have hR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hDd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have h4 : (4:ℝ) ≤ 2 * (r:ℝ) * (d:ℝ) := by nlinarith
  have h := Real.log_le_log (show (0:ℝ) < 4 by norm_num) h4
  have hlog4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlog4] at h
  linarith

private lemma bwLocal381_log2_le_half_log {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    Real.log 2 ≤ Real.log (2 * r * d) / 2 := by
  have hR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hDd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have h4 : (4:ℝ) ≤ 2 * (r:ℝ) * (d:ℝ) := by nlinarith
  have h := Real.log_le_log (show (0:ℝ) < 4 by norm_num) h4
  have hlog4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlog4] at h
  linarith

private lemma bwLocal381_core1 {R H D x L : ℝ} (hR : 2 ≤ R) (hH : 0 < H)
    (hL : Real.log 2 ≤ L / 2) (hLpos : 0 < L) (hD : 2048 * L ≤ D)
    (hx : x ≤ R * D / (2 * L)) :
    2 * H * (x + 1) * Real.log 2 ≤ 0.512 * R * H * D := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDnn : 0 ≤ D := by linarith
  have hRDnn : 0 ≤ R * D := by positivity
  have hRD_low : 4096 * L ≤ R * D := by
    have h1 : 2 * D ≤ R * D := mul_le_mul_of_nonneg_right hR hDnn
    linarith
  have key : R * D * Real.log 2 / L + 2 * Real.log 2 ≤ 0.512 * R * D := by
    have he : R * D * Real.log 2 / L + 2 * Real.log 2 =
        (R * D * Real.log 2 + 2 * Real.log 2 * L) / L := by
      field_simp
    rw [he, div_le_iff₀ hLpos]
    have hA : R * D * Real.log 2 ≤ R * D * (L / 2) := mul_le_mul_of_nonneg_left hL hRDnn
    have hB : 2 * Real.log 2 * L ≤ L * L := by
      have h : 2 * Real.log 2 ≤ L := by linarith
      exact mul_le_mul_of_nonneg_right h hLpos.le
    have hC : L * L ≤ L * (0.012 * R * D) := by
      have hLle : L ≤ 0.012 * R * D := by linarith
      exact mul_le_mul_of_nonneg_left hLle hLpos.le
    nlinarith [hA, hB, hC]
  have hstep : 2 * H * (x + 1) * Real.log 2 ≤ 2 * H * (R * D / (2 * L) + 1) * Real.log 2 := by
    have hpos : 0 ≤ 2 * H * Real.log 2 := by positivity
    have hx1 : x + 1 ≤ R * D / (2 * L) + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx1 hpos]
  have heq : 2 * H * (R * D / (2 * L) + 1) * Real.log 2 =
      H * (R * D * Real.log 2 / L + 2 * Real.log 2) := by
    field_simp
  rw [heq] at hstep
  have hfin : H * (R * D * Real.log 2 / L + 2 * Real.log 2) ≤ H * (0.512 * R * D) :=
    mul_le_mul_of_nonneg_left key hH.le
  linarith [hstep, hfin]

private lemma bwLocal381_core2 {R Dd H D x L Jj : ℝ} (hR : 2 ≤ R) (hDd : 0 < Dd) (hH : 0 < H)
    (hJ : 0 ≤ Jj) (hL : Real.log 2 ≤ L / 2) (hLpos : 0 < L)
    (hl2_07 : Real.log 2 ≤ 0.7) (hD : 2048 * L ≤ D) (hx : x ≤ R * D / (2 * L)) :
    2 * Dd * Jj * H * (x + 1) * Real.log 2 ≤ 0.704 * Jj * R * Dd * H * D / L := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDnn : 0 ≤ D := by linarith
  have hRDnn : 0 ≤ R * D := by positivity
  have hRD_low : 4096 * L ≤ R * D := by
    have h1 : 2 * D ≤ R * D := mul_le_mul_of_nonneg_right hR hDnn
    linarith
  have key : R * D * Real.log 2 / L + 2 * Real.log 2 ≤ 0.704 * R * D / L := by
    have he : R * D * Real.log 2 / L + 2 * Real.log 2 =
        (R * D * Real.log 2 + 2 * Real.log 2 * L) / L := by
      field_simp
    rw [he, div_le_div_iff_of_pos_right hLpos]
    have hA : R * D * Real.log 2 ≤ (R * D) * 0.7 := mul_le_mul_of_nonneg_left hl2_07 hRDnn
    have hB : 2 * Real.log 2 * L ≤ 1.4 * L := by
      have h : 2 * Real.log 2 ≤ 1.4 := by linarith
      exact mul_le_mul_of_nonneg_right h hLpos.le
    have hC : 1.4 * L ≤ 0.004 * (R * D) := by nlinarith [hRD_low, hLpos.le]
    nlinarith [hA, hB, hC]
  have hmain : 2 * (x + 1) * Real.log 2 ≤ 0.704 * R * D / L := by
    have hx1 : x + 1 ≤ R * D / (2 * L) + 1 := by linarith
    have he : 2 * (R * D / (2 * L) + 1) * Real.log 2 =
        R * D * Real.log 2 / L + 2 * Real.log 2 := by
      field_simp
    have hs : 2 * (x + 1) * Real.log 2 ≤ 2 * (R * D / (2 * L) + 1) * Real.log 2 := by
      have hp : 0 ≤ 2 * Real.log 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hx1 hp]
    rw [he] at hs
    linarith [hs, key]
  calc 2 * Dd * Jj * H * (x + 1) * Real.log 2
      = (Dd * Jj * H) * (2 * (x + 1) * Real.log 2) := by ring
    _ ≤ (Dd * Jj * H) * (0.704 * R * D / L) := by
        apply mul_le_mul_of_nonneg_left hmain; positivity
    _ = 0.704 * Jj * R * Dd * H * D / L := by field_simp

private lemma bwLocal381_core3 {R Dd H D : ℝ} (hR : 2 ≤ R) (hDd : 1 ≤ Dd) (hH : 19 ≤ H)
    (hD2 : 2048 * Real.log 2 ≤ D) :
    Real.log 2 ≤ 0.016 * R * Dd * H * D := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : 0 < R := by linarith
  have hd0 : 0 < Dd := by linarith
  have hh0 : 0 < H := by linarith
  have s1 : 19 * (2048 * Real.log 2) ≤ H * D := by
    have h := mul_le_mul hH hD2 (by positivity) (le_of_lt hh0)
    linarith [h]
  have s2 : 1 * (19 * (2048 * Real.log 2)) ≤ Dd * (H * D) := by
    have h := mul_le_mul hDd s1 (by positivity) (le_of_lt hd0)
    linarith [h]
  have s3 : 2 * (1 * (19 * (2048 * Real.log 2))) ≤ R * (Dd * (H * D)) := by
    have h := mul_le_mul hR s2 (by positivity) (le_of_lt hr0)
    linarith [h]
  nlinarith [s3, hl2]

/-- BW §15 and §20: the 2-adic terms. `2h(D₀+1) log 2 ≤ 0·032 SD/d` (p. 46) and `2hJ(D₀+1) log 2 ≤ {0·044 J/log(2rd)} SD` (p. 59). The true 2-adic contribution, from `2^{2Jh(D₀+1)}Θ(2^{-J}s;t) ∈ ℤ` summed over `v | 2`, is `2dJh(D₀+1) log 2`; it is `≤ 0·985` of BW's bound, which is why `kumJ` is defined as BW's right-hand side. Also `log 2 ≤ 0·001 SD` (absorbed in 1·055, 1·087, 1·133). -/
theorem num_kum {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 19 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (J : ℕ) :
    2 * (h : ℝ) * (pD0 r d σ + 1) * Real.log 2 ≤ 0.032 * (pS r d h : ℝ) * pD r d σ / d ∧
      2 * (d : ℝ) * J * h * (pD0 r d σ + 1) * Real.log 2 ≤
        0.044 * J / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ ∧
      Real.log 2 ≤ 0.001 * (pS r d h : ℝ) * pD r d σ := by
  have hR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hDd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hH : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hhpos : (0:ℝ) < (h:ℝ) := by linarith
  have hLpos : 0 < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hD_low : 2 * (r:ℝ) ^ r * 32 ^ (r + 1) * (d:ℝ) * Real.log (2 * r * d) ≤ pD r d σ :=
    pD_low hr hd σ hσ
  have h2048 : (2048:ℝ) ≤ 2 * (r:ℝ) ^ r * 32 ^ (r + 1) * (d:ℝ) := by
    have h1 : (1:ℝ) ≤ (r:ℝ) ^ r := one_le_pow₀ (by linarith : (1:ℝ) ≤ (r:ℝ))
    have h2 : (1024:ℝ) ≤ 32 ^ (r + 1) := by
      have h3 : (2:ℕ) ≤ r + 1 := by omega
      calc (1024:ℝ) = 32 ^ 2 := by norm_num
        _ ≤ 32 ^ (r + 1) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) h3
    have hA : (1024:ℝ) ≤ (r:ℝ) ^ r * 32 ^ (r + 1) := by
      have h := mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1024)
        (by positivity : (0:ℝ) ≤ (r:ℝ) ^ r)
      linarith [h]
    have hB : (1024:ℝ) ≤ (r:ℝ) ^ r * 32 ^ (r + 1) * (d:ℝ) := by
      have h := mul_le_mul hA hDd (by norm_num : (0:ℝ) ≤ 1)
        (by linarith : (0:ℝ) ≤ (r:ℝ) ^ r * 32 ^ (r + 1))
      linarith [h]
    linarith [hB]
  have hDlow : 2048 * Real.log (2 * r * d) ≤ pD r d σ := by
    have h4 : 2048 * Real.log (2 * r * d) ≤
        2 * (r:ℝ) ^ r * 32 ^ (r + 1) * (d:ℝ) * Real.log (2 * r * d) := by
      nlinarith [h2048, hLpos.le]
    linarith
  have hDlog2 : 2048 * Real.log 2 ≤ pD r d σ := by
    nlinarith [hDlow, bwLocal381_log2_le_log_2rd hr hd]
  have hx : (pD0 r d σ : ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) := by
    have h := Nat.floor_le (show (0:ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * r * d)) by
      have hp := pD_pos hr hd σ hσ
      positivity)
    simpa [pD0] using h
  refine ⟨?_, ?_, ?_⟩
  · have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by simp [pS]
    have hmain := bwLocal381_core1 hR hhpos (bwLocal381_log2_le_half_log hr hd) hLpos hDlow hx
    have heq : 0.032 * (pS r d h : ℝ) * pD r d σ / (d:ℝ) =
        0.512 * (r:ℝ) * (h:ℝ) * pD r d σ := by
      rw [hS]
      field_simp
      ring
    rw [heq]
    push_cast
    exact hmain
  · have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by simp [pS]
    have hmain := bwLocal381_core2 hR hdpos hhpos (Nat.cast_nonneg J) (bwLocal381_log2_le_half_log hr hd) hLpos
      (by linarith [Real.log_two_lt_d9]) hDlow hx
    have heq : 0.044 * (J:ℝ) / Real.log (2 * r * d) * (pS r d h : ℝ) * pD r d σ =
        0.704 * (J:ℝ) * (r:ℝ) * (d:ℝ) * (h:ℝ) * pD r d σ / Real.log (2 * r * d) := by
      rw [hS]
      field_simp
      ring
    rw [heq]
    push_cast
    exact hmain
  · have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by simp [pS]
    have heq : 0.001 * (pS r d h : ℝ) * pD r d σ =
        0.016 * (r:ℝ) * (d:ℝ) * (h:ℝ) * pD r d σ := by
      rw [hS]
      ring
    rw [heq]
    exact bwLocal381_core3 hR hDd hH hDlog2


end Work.BW

end

/- SOURCE: Submission.Work.BW.num_est15_slacks -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The remaining numerical inputs of BW (15) at level `J` (with `h = acH K b v`, `d = dK K`, `D = acD K σ`, `D_j = pDj r d σ j`, `D₀ = pD0 r d σ`): `d·σ_j·D_j ≤ D`; `∑_j D_j·logHeight₁(α'_j) ≤ D` (uses `logHeight₁(α'_j) ≤ dσ_j` from `BH`); `(D₀+1) ≤ 0.007·D·(57rd)/d`; and the Kummer term dominates, `2·J·h·(D₀+1)·d·log 2 ≤ kumJ K b v σ J`. Siblings `sigma_ge`, `acH_lower`, `one_le_dK`, `num_kum`, `pD0_succ_mul_log_le`, `one_le_pDj` supply the ingredients. -/
theorem num_est15_slacks {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) :
    (∀ j : Fin r, (dK K : ℝ) * σ j * (pDj r (dK K) σ j : ℝ) ≤ acD K σ) ∧
      (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Height.logHeight₁ (α' j) ≤ acD K σ) ∧
      (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) ≤ 0.007 * acD K σ * (57 * r * (dK K : ℝ)) / (dK K : ℝ) ∧
      (2 * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (dK K : ℝ) * Real.log 2
        ≤ kumJ K b v σ J) := by
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := Module.finrank_pos
  have hdpos : (0 : ℝ) < (dK K : ℝ) := by exact_mod_cast hd
  have hrR : (0 : ℝ) < (r : ℝ) := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  obtain ⟨-, -, -, -, hσpos, hσbound, -⟩ := H.hBH
  have hlogH : ∀ j : Fin r, Height.logHeight₁ (α' j) ≤ (dK K : ℝ) * σ j := by
    intro j
    have h := hσbound j
    rw [hmod] at h
    have h1 : Height.logHeight₁ (α' j) / (dK K : ℝ) ≤ σ j :=
      le_trans (le_max_left _ _) h
    rw [div_le_iff₀ hdpos] at h1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `d·σ_j·D_j ≤ D`
    intro j
    have hle := pDj_le hr hd σ hσ j
    have hrdσ : (0 : ℝ) < (r : ℝ) * (dK K : ℝ) * σ j :=
      mul_pos (mul_pos hrR hdpos) (hσpos j)
    have h1 : (pDj r (dK K) σ j : ℝ) * ((r : ℝ) * (dK K : ℝ) * σ j) ≤ pD r (dK K) σ := by
      rwa [le_div_iff₀ hrdσ] at hle
    have hP : (0 : ℝ) ≤ (pDj r (dK K) σ j : ℝ) := Nat.cast_nonneg _
    have hmnn : (0 : ℝ) ≤ (dK K : ℝ) * σ j * (pDj r (dK K) σ j : ℝ) :=
      mul_nonneg (mul_nonneg (le_of_lt hdpos) (le_of_lt (hσpos j))) hP
    calc (dK K : ℝ) * σ j * (pDj r (dK K) σ j : ℝ)
        = 1 * ((dK K : ℝ) * σ j * (pDj r (dK K) σ j : ℝ)) := by ring
      _ ≤ (r : ℝ) * ((dK K : ℝ) * σ j * (pDj r (dK K) σ j : ℝ)) :=
            mul_le_mul_of_nonneg_right hr1 hmnn
      _ = (pDj r (dK K) σ j : ℝ) * ((r : ℝ) * (dK K : ℝ) * σ j) := by ring
      _ ≤ pD r (dK K) σ := h1
  · -- `∑_j D_j·logHeight₁(α'_j) ≤ D`
    have hterm : ∀ j : Fin r, (pDj r (dK K) σ j : ℝ) * Height.logHeight₁ (α' j)
        ≤ pD r (dK K) σ / (r : ℝ) := by
      intro j
      have hle := pDj_le hr hd σ hσ j
      have hrdσ : (0 : ℝ) < (r : ℝ) * (dK K : ℝ) * σ j :=
        mul_pos (mul_pos hrR hdpos) (hσpos j)
      have h1 : (pDj r (dK K) σ j : ℝ) * ((r : ℝ) * (dK K : ℝ) * σ j) ≤ pD r (dK K) σ := by
        rwa [le_div_iff₀ hrdσ] at hle
      have hP : (0 : ℝ) ≤ (pDj r (dK K) σ j : ℝ) := Nat.cast_nonneg _
      calc (pDj r (dK K) σ j : ℝ) * Height.logHeight₁ (α' j)
          ≤ (pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j) :=
              mul_le_mul_of_nonneg_left (hlogH j) hP
        _ ≤ pD r (dK K) σ / (r : ℝ) := by
              rw [le_div_iff₀ hrR]
              have heq : (pDj r (dK K) σ j : ℝ) * ((dK K : ℝ) * σ j) * (r : ℝ)
                  = (pDj r (dK K) σ j : ℝ) * ((r : ℝ) * (dK K : ℝ) * σ j) := by ring
              rw [heq]
              exact h1
    calc (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Height.logHeight₁ (α' j))
        ≤ ∑ j : Fin r, pD r (dK K) σ / (r : ℝ) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = pD r (dK K) σ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
  · -- `(D₀ + 1) ≤ 0.007·D·(57·r·d)/d`
    have hL43 : (4 : ℝ)/3 ≤ Real.log (2 * (r:ℝ) * (dK K : ℝ)) := log_2rd_ge hr hd
    have hD0 := pD0_le hr hd σ hσ
    have hDlow := pD_low hr hd σ hσ
    have hd1 : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
    have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
      have h1 : (2:ℝ)^(2:ℕ) ≤ (r:ℝ)^(2:ℕ) := pow_le_pow_left₀ (by norm_num) hr2 2
      have h2 : (r:ℝ)^(2:ℕ) ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) hr
      calc (4:ℝ) = (2:ℝ)^(2:ℕ) := by norm_num
        _ ≤ (r:ℝ)^(2:ℕ) := h1
        _ ≤ (r:ℝ)^r := h2
    have h32 : (32:ℝ) ≤ (32:ℝ)^(r+1) := by
      have h3 : 1 ≤ r + 1 := by omega
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) h3
      simpa using hh
    have hDge : (341:ℝ) ≤ pD r (dK K) σ := by
      have hA : (8:ℝ) ≤ 2 * (r:ℝ)^r := by linarith
      have hB : (256:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) := by
        have h := mul_le_mul hA h32 (by norm_num) (by positivity)
        linarith
      have hC : (256:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (dK K : ℝ) := by
        have h := mul_le_mul hB hd1 (by norm_num) (by positivity)
        linarith
      have hE : (341:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (dK K : ℝ)
          * Real.log (2 * (r:ℝ) * (dK K : ℝ)) := by
        have h := mul_le_mul hC hL43 (by norm_num) (by positivity)
        linarith
      linarith
    have hRD : (42:ℝ) ≤ (r:ℝ) * pD r (dK K) σ := by
      have h := mul_le_mul hr2 hDge (by norm_num) (by positivity)
      linarith
    have hup : (pD0 r (dK K) σ : ℝ) ≤ 0.375 * ((r:ℝ) * pD r (dK K) σ) := by
      have hAnn : (0:ℝ) ≤ (r:ℝ) * pD r (dK K) σ := by positivity
      have hstep : (r:ℝ) * pD r (dK K) σ / (2 * Real.log (2 * (r:ℝ) * (dK K : ℝ)))
          ≤ (r:ℝ) * pD r (dK K) σ / (2 * (4/3)) :=
        div_le_div_of_nonneg_left hAnn (by norm_num) (by linarith)
      calc (pD0 r (dK K) σ : ℝ)
          ≤ (r:ℝ) * pD r (dK K) σ / (2 * Real.log (2 * (r:ℝ) * (dK K : ℝ))) := hD0
        _ ≤ (r:ℝ) * pD r (dK K) σ / (2 * (4/3)) := hstep
        _ = 0.375 * ((r:ℝ) * pD r (dK K) σ) := by norm_num; ring
    have h2 : (1:ℝ) ≤ 0.024 * ((r:ℝ) * pD r (dK K) σ) := by linarith
    have hfin : ((pD0 r (dK K) σ : ℝ) + 1) ≤ 0.399 * ((r:ℝ) * pD r (dK K) σ) := by linarith
    have heq : 0.007 * pD r (dK K) σ * (57 * (r : ℝ) * (dK K : ℝ)) / (dK K : ℝ)
        = 0.399 * ((r : ℝ) * pD r (dK K) σ) := by
      field_simp
      ring
    rw [heq]
    exact hfin
  · -- the `2`-adic (Kummer) term
    have hh : 19 ≤ acH K b v := (acH_lower H).1
    have hnum := (num_kum hr hd hh σ hσ J).2.1
    have hnum' : 2 * (dK K : ℝ) * (J : ℝ) * (acH K b v : ℝ)
          * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * Real.log 2 ≤ kumJ K b v σ J := by
      rw [show kumJ K b v σ J
          = 0.044 * (J : ℝ) / Real.log (2 * (r : ℝ) * (dK K : ℝ))
              * (pS r (dK K) (acH K b v) : ℝ) * pD r (dK K) σ from rfl]
      exact hnum
    calc 2 * (J : ℝ) * (acH K b v : ℝ) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)
            * (dK K : ℝ) * Real.log 2
        = 2 * (dK K : ℝ) * (J : ℝ) * (acH K b v : ℝ)
            * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * Real.log 2 := by ring
      _ ≤ kumJ K b v σ J := hnum'

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_arith_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## Assembly of BW (15) at level `J`: the arithmetic core

The Archimedean accounting lemma `num_est15_arch2` bounds three weighted differences by the
three budget terms `0.018`, `0.075`, `0.1` (in the units `(d-1)·S·D/d`), and `num_est15_slacks`
bounds `(D₀+1)` by `0.007·D·(57rd)/d`.  Here these are combined into the single inequality that
`est15` uses: the whole Archimedean bound `estCi` (multiplied by `(1/m)(d-m)`) is dominated by
`(d-1)h(T'+t₀)` plus the three budgets plus the leftover `|s|`-term.

Since `estCi` is the sum of five explicit summands, each is handled separately:
* `T'(1+log(1+Λ/T'))`: `num_est15_arch2` part 1 applied at `T' = estTp t`, plus `m⁻¹(d-m) ≤ d-1`;
* `t₀ log u(h)`: `num_est15_arch2` part 4;
* `(D₀+1)h(1+log μ+1/μ) + (D₀+1)h/μ` (`μ = 57rd`): `num_est15_arch2` part 3;
* `(D₀+1)(2^{-J}|s|)/μ`: `num_est15_slacks` part 3 gives `(D₀+1)/μ ≤ 0.007·D/d`, and
  `m⁻¹(d-m) ≤ d-1 ≤ d`.
-/

/-- If `(d - m)·X ≤ B` with `m ≥ 1` and `B ≥ 0`, then `m⁻¹(d - m)X ≤ B`. -/
private lemma bwLocal383_est15_scale (d m X B : ℝ) (hm1 : 1 ≤ m) (hB : 0 ≤ B)
    (h : (d - m) * X ≤ B) : (1 / m) * (d - m) * X ≤ B := by
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  have h1 : (1 / m) * ((d - m) * X) ≤ (1 / m) * B :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (1 / m) * B ≤ B := by
    rw [one_div, inv_mul_le_iff₀ hm0]
    nlinarith [hB, hm1]
  have e : (1 / m) * ((d - m) * X) = (1 / m) * (d - m) * X := by ring
  linarith [h1, h2, e.le, e.ge]

/-- `m⁻¹(d - m) ≤ d - 1` for `1 ≤ m` and `1 ≤ d`. -/
private lemma bwLocal383_est15_hQle (d m : ℝ) (hm1 : 1 ≤ m) (hd1 : 1 ≤ d) :
    (1 / m) * (d - m) ≤ d - 1 := by
  have hdn : 0 ≤ d - 1 := by linarith
  have h2 : (1 / m) * (d - m) ≤ (1 / m) * (d - 1) :=
    mul_le_mul_of_nonneg_left (by linarith : d - m ≤ d - 1) (by positivity)
  have h3 : (1 / m) * (d - 1) ≤ d - 1 := by
    have h4 : (d - 1) / m ≤ (d - 1) / 1 :=
      div_le_div_of_nonneg_left hdn (by norm_num) hm1
    have e1 : (d - 1) / (1 : ℝ) = d - 1 := by ring
    have e2 : (d - 1) / m = (1 / m) * (d - 1) := by ring
    linarith [h4, e1.le, e1.ge, e2.le, e2.ge]
  linarith

theorem est15_arith_core {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ) (Tst : ℝ)
    (m : ℝ) (hTst : Tst ≤ acT K σ) (hTst0 : 0 ≤ Tst) (ht0 : (t0 : ℝ) ≤ Tst)
    (htp : estTp t ≤ Tst) (hm1 : 1 ≤ m) (hmd : m ≤ (dK K : ℝ)) :
    (1 / m) * ((dK K : ℝ) - m) * estCi K b v σ J t0 t s
      ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * (estTp t + (t0 : ℝ)))
        + ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ))
        + ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ))
        + ((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ))
        + 0.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ := by
  classical
  -- ## basic facts about the parameters
  have hr : 2 ≤ r := H.hr
  have hd1 : 1 ≤ dK K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
  have hdpos : (0 : ℝ) < (dK K : ℝ) := by linarith
  have hdnn : (0 : ℝ) ≤ (dK K : ℝ) - 1 := by linarith
  have hrR : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (by omega : 0 < r)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  have hdm0 : (0 : ℝ) ≤ (dK K : ℝ) - m := by linarith
  have hdle : (dK K : ℝ) - m ≤ (dK K : ℝ) - 1 := by linarith
  have hh0 : (0 : ℝ) ≤ (acH K b v : ℝ) := by positivity
  have hSnn : (0 : ℝ) ≤ acS K r b v := by simp only [acS]; positivity
  have hDpos : (0 : ℝ) < acD K σ := pD_pos hr hd1 σ (fun j => sigma_ge H j)
  have hDnn : (0 : ℝ) ≤ acD K σ := le_of_lt hDpos
  have hTp0 : (0 : ℝ) ≤ estTp t := by simp only [estTp]; positivity
  have hzz0 : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) / 2 ^ J := by positivity
  have hmu0 : (0 : ℝ) < mu57 K r := by simp only [mu57]; positivity
  have hQle : (1 / m) * ((dK K : ℝ) - m) ≤ (dK K : ℝ) - 1 :=
    bwLocal383_est15_hQle _ _ hm1 hdR
  have hD0p_nn : (0 : ℝ) ≤ ((pD0 r (dK K) σ : ℕ) : ℝ) + 1 := by positivity
  -- ## the numeric inputs
  obtain ⟨hA1, hA2, hA3, hA4⟩ := num_est15_arch2 H Tst hTst hTst0 t0 ht0 m hm1 hmd
  have hsl := (num_est15_slacks H J).2.2.1
  -- ## positivity of the budgets
  have hB1nn : (0 : ℝ) ≤ ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ)) :=
    mul_nonneg hdnn (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSnn) hDnn) (le_of_lt hdpos))
  have hB2nn : (0 : ℝ) ≤ ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)) :=
    mul_nonneg hdnn (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSnn) hDnn) (le_of_lt hdpos))
  have hB3nn : (0 : ℝ) ≤ ((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ)) :=
    mul_nonneg hdnn (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSnn) hDnn) (le_of_lt hdpos))
  -- ## piece 1: the `Π`-term
  have hP1 : (1 / m) * ((dK K : ℝ) - m) *
      (estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)))
      ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * estTp t)
        + ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ)) := by
    have hX := hA1 (estTp t) hTp0 htp
    have hkey : ((dK K : ℝ) - m) * (estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)))
        ≤ ((dK K : ℝ) - m) * ((acH K b v : ℝ) * estTp t)
          + ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ)) := by
      linarith [hX]
    have hBnn : (0 : ℝ) ≤ ((dK K : ℝ) - m) * ((acH K b v : ℝ) * estTp t)
          + ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ)) :=
      add_nonneg (mul_nonneg hdm0 (mul_nonneg hh0 hTp0)) hB1nn
    have hs := bwLocal383_est15_scale ((dK K : ℝ)) m
      (estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t)))
      (((dK K : ℝ) - m) * ((acH K b v : ℝ) * estTp t)
        + ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ)))
      hm1 hBnn hkey
    have hcm : ((dK K : ℝ) - m) * ((acH K b v : ℝ) * estTp t)
        ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * estTp t) :=
      mul_le_mul_of_nonneg_right hdle (mul_nonneg hh0 hTp0)
    linarith [hs, hcm]
  -- ## piece 2: the `u(h)^{t₀}`-term
  have hP2 : (1 / m) * ((dK K : ℝ) - m) * ((t0 : ℝ) * Real.log (ulcm (acH K b v)))
      ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * (t0 : ℝ))
        + ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)) := by
    have ht0nn : (0 : ℝ) ≤ (t0 : ℝ) := Nat.cast_nonneg _
    have hkey : ((dK K : ℝ) - m) * ((t0 : ℝ) * Real.log (ulcm (acH K b v)))
        ≤ ((dK K : ℝ) - m) * ((acH K b v : ℝ) * (t0 : ℝ))
          + ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)) := by
      linarith [hA4]
    have hBnn : (0 : ℝ) ≤ ((dK K : ℝ) - m) * ((acH K b v : ℝ) * (t0 : ℝ))
          + ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)) :=
      add_nonneg (mul_nonneg hdm0 (mul_nonneg hh0 ht0nn)) hB2nn
    have hs := bwLocal383_est15_scale ((dK K : ℝ)) m
      ((t0 : ℝ) * Real.log (ulcm (acH K b v)))
      (((dK K : ℝ) - m) * ((acH K b v : ℝ) * (t0 : ℝ))
        + ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)))
      hm1 hBnn hkey
    have hcm : ((dK K : ℝ) - m) * ((acH K b v : ℝ) * (t0 : ℝ))
        ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * (t0 : ℝ)) :=
      mul_le_mul_of_nonneg_right hdle (mul_nonneg hh0 ht0nn)
    linarith [hs, hcm]
  -- ## piece 3: the `Θ`-term
  have hP3 : (1 / m) * ((dK K : ℝ) - m) *
      ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
            (1 + Real.log (mu57 K r) + 1 / mu57 K r)
          + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / mu57 K r)
      ≤ ((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ)) := by
    have h3 := bwLocal383_est15_scale ((dK K : ℝ)) m
      ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
            (1 + Real.log (57 * (r : ℝ) * (dK K : ℝ)) + 1 / (57 * (r : ℝ) * (dK K : ℝ)))
          + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) /
              (57 * (r : ℝ) * (dK K : ℝ)))
      (((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ)))
      hm1 hB3nn hA3
    simp only [mu57] at h3 ⊢
    exact h3
  -- ## piece 4: the leftover `|s|`-term
  have hD0mu : (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) / mu57 K r ≤ 0.007 * acD K σ / (dK K : ℝ) := by
    have h57 : (0 : ℝ) < 57 * (r : ℝ) * (dK K : ℝ) := by positivity
    rw [mu57]
    rw [div_le_iff₀ h57]
    have heq : 0.007 * acD K σ / (dK K : ℝ) * (57 * (r : ℝ) * (dK K : ℝ))
        = 0.007 * acD K σ * (57 * (r : ℝ) * (dK K : ℝ)) / (dK K : ℝ) := by ring
    rw [heq]
    exact hsl
  have hP4 : (1 / m) * ((dK K : ℝ) - m) *
      ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (((|s| : ℤ) : ℝ) / 2 ^ J) / mu57 K r)
      ≤ 0.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ := by
    have h50 : (1 / m) * ((dK K : ℝ) - m) * ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) / mu57 K r)
        ≤ 0.007 * acD K σ := by
      have h2 := mul_le_mul hQle hD0mu (div_nonneg hD0p_nn (le_of_lt hmu0)) hdnn
      have h5 : (0 : ℝ) ≤ 0.007 * acD K σ := by positivity
      have h4 : ((dK K : ℝ) - 1) / (dK K : ℝ) ≤ 1 := by
        rw [div_le_one hdpos]; linarith
      have h3 : ((dK K : ℝ) - 1) * (0.007 * acD K σ / (dK K : ℝ)) ≤ 0.007 * acD K σ := by
        calc ((dK K : ℝ) - 1) * (0.007 * acD K σ / (dK K : ℝ))
            = 0.007 * acD K σ * (((dK K : ℝ) - 1) / (dK K : ℝ)) := by ring
          _ ≤ 0.007 * acD K σ * 1 := mul_le_mul_of_nonneg_left h4 h5
          _ = 0.007 * acD K σ := by ring
      linarith [h2, h3]
    have h6 : (1 / m) * ((dK K : ℝ) - m) *
          ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (((|s| : ℤ) : ℝ) / 2 ^ J) / mu57 K r)
        = ((1 / m) * ((dK K : ℝ) - m) * ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) / mu57 K r))
            * (((|s| : ℤ) : ℝ) / 2 ^ J) := by ring
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_right h50 hzz0
    linarith [h7]
  -- ## assembly
  rw [estCi]
  linarith [hP1, hP2, hP3, hP4]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15_final_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `m⁻¹(d - m) ≤ d - 1` for `1 ≤ m` and `1 ≤ d`. -/
private lemma bwLocal384_est15_hQle' (d m : ℝ) (hm1 : 1 ≤ m) (hd1 : 1 ≤ d) :
    (1 / m) * (d - m) ≤ d - 1 := by
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have h2 : d * 1 ≤ d * m := mul_le_mul_of_nonneg_left hm1 hd0
  have h3 : (1 / m) * (d - m) = (d - m) / m := by ring
  rw [h3, div_le_iff₀ hm0]
  linarith [h2]

/-- The pure real-arithmetic assembly of BW (15) at level `J`: from the Archimedean core bound
`(1/m)(d-m)·Ci ≤ (d-1)hT* + (d-1)(0.193·S·D/d) + 0.007·(|s|/2^J)·D` together with the three slack
bounds `LNN ≤ 0.001·S·D/d`, `MonS ≤ (|s|/2^J)·D`, `E ≤ kum_J` and `1 ≤ m`, `1 ≤ d`, `Hp ≥ 0`, gets
the final shape of the estimate: the `Ci`-budget `0.193 + 0.001 = 0.194 ≤ 0.204` of `(1-1/d)SD`
and the `|s|`-budget `0.007 + 1 = 1.007`. -/
private lemma bwLocal384_est15_final_assembly {d m h S D Tst Hp LNN Ci MonS E K z : ℝ}
    (hd1 : 1 ≤ d) (hm1 : 1 ≤ m) (hh : 0 ≤ h) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hHp : 0 ≤ Hp) (hLNN0 : 0 ≤ LNN) (hE0 : 0 ≤ E)
    (hLNN : LNN ≤ 0.001 * S * D / d) (hMonS : MonS ≤ z * D) (hE : E ≤ K)
    (hcore : (1 / m) * (d - m) * Ci ≤ (d - 1) * (h * Tst) + (d - 1) * (0.018 * S * D / d)
        + (d - 1) * (0.075 * S * D / d) + (d - 1) * (0.1 * S * D / d) + 0.007 * z * D) :
    (1 / m) * Hp + (1 / m) * (d - m) * (LNN + Ci) + (1 / m) * (MonS + E)
      ≤ Hp + (1 - 1 / d) * (d * h * Tst + 0.204 * S * D) + 1.007 * z * D + K := by
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd1
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  have h1m0 : (0 : ℝ) ≤ 1 / m := by positivity
  have h1m1 : 1 / m ≤ 1 := by
    rw [one_div]; exact inv_le_one_of_one_le₀ hm1
  have hd10 : (0 : ℝ) ≤ d - 1 := by linarith
  have hSD0 : (0 : ℝ) ≤ S * D := mul_nonneg hS hD
  have hcoef0 : (0 : ℝ) ≤ 1 - 1 / d := by
    rw [sub_nonneg, one_div]
    exact inv_le_one_of_one_le₀ hd1
  -- ## the `Hp` term
  have hstep1 : (1 / m) * Hp ≤ Hp := by
    have h := mul_le_mul_of_nonneg_right h1m1 hHp
    linarith [h]
  -- ## the `LNN` term
  have hQ : (1 / m) * (d - m) ≤ d - 1 := bwLocal384_est15_hQle' d m hm1 hd1
  have hLNN1 : (1 / m) * (d - m) * LNN ≤ (d - 1) * LNN :=
    mul_le_mul_of_nonneg_right hQ hLNN0
  have hLNN2 : (d - 1) * LNN ≤ (d - 1) * (0.001 * S * D / d) :=
    mul_le_mul_of_nonneg_left hLNN hd10
  have hLNN3 : (d - 1) * (0.001 * S * D / d) = (1 - 1 / d) * (0.001 * S * D) := by
    field_simp <;> ring
  -- ## the coefficient budget `0.193 + 0.001 ≤ 0.204`
  have hb1 : (d - 1) * (0.018 * S * D / d) = (1 - 1 / d) * (0.018 * S * D) := by
    field_simp <;> ring
  have hb2 : (d - 1) * (0.075 * S * D / d) = (1 - 1 / d) * (0.075 * S * D) := by
    field_simp <;> ring
  have hb3 : (d - 1) * (0.1 * S * D / d) = (1 - 1 / d) * (0.1 * S * D) := by
    field_simp <;> ring
  have hbud : (d - 1) * (0.018 * S * D / d) + (d - 1) * (0.075 * S * D / d)
        + (d - 1) * (0.1 * S * D / d) + (1 - 1 / d) * (0.001 * S * D)
      ≤ (1 - 1 / d) * (0.204 * S * D) := by
    rw [hb1, hb2, hb3]
    have he : (1 - 1 / d) * (0.018 * S * D) + (1 - 1 / d) * (0.075 * S * D)
        + (1 - 1 / d) * (0.1 * S * D) + (1 - 1 / d) * (0.001 * S * D)
        = (1 - 1 / d) * (0.194 * S * D) := by ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hcoef0
    nlinarith [hSD0]
  -- ## the `MonS` term
  have hMon1 : (1 / m) * MonS ≤ z * D := by
    rcases le_total MonS 0 with hle | hge
    · have h : (1 / m) * MonS ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1m0 hle
      have h2 : (0 : ℝ) ≤ z * D := mul_nonneg hz hD
      linarith
    · have h := mul_le_mul_of_nonneg_right h1m1 hge
      linarith [h, hMonS]
  -- ## the Kummer term
  have hE1 : (1 / m) * E ≤ K := by
    have h := mul_le_mul_of_nonneg_right h1m1 hE0
    linarith [h, hE]
  -- ## assembly
  have hsplit : (1 / m) * (d - m) * (LNN + Ci) = (1 / m) * (d - m) * LNN + (1 / m) * (d - m) * Ci :=
    by ring
  have hsplit2 : (1 / m) * (MonS + E) = (1 / m) * MonS + (1 / m) * E := by ring
  have hT : (1 - 1 / d) * (d * h * Tst) = (d - 1) * (h * Tst) := by
    field_simp <;> ring
  have hdist : (1 - 1 / d) * (d * h * Tst + 0.204 * S * D)
      = (1 - 1 / d) * (d * h * Tst) + (1 - 1 / d) * (0.204 * S * D) := by ring
  rw [hsplit, hsplit2, hdist, hT]
  linarith [hstep1, hLNN1, hLNN2, hLNN3, hbud, hMon1, hE1, hcore]

theorem est15_final_arith {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (Tst m LNN MonS : ℝ) (hTst : Tst ≤ acT K σ) (htT : estTp t + (t0 : ℝ) ≤ Tst)
    (hm1 : 1 ≤ m) (hmd : m ≤ (dK K : ℝ))
    (hLNN : LNN ≤ 0.001 * acS K r b v * acD K σ / (dK K : ℝ)) (hLNN0 : 0 ≤ LNN)
    (hMonS : MonS ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ) (hp : 0 ≤ Height.logHeight p) :
    (1 / m) * Height.logHeight p
      + (1 / m) * ((dK K : ℝ) - m) * (LNN + estCi K b v σ J t0 t s)
      + (1 / m) * (MonS + estKum K b v σ J)
      ≤ Height.logHeight p
        + (1 - 1 / (dK K : ℝ)) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst
            + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J := by
  classical
  -- ## non-degeneracy
  have hr : 2 ≤ r := H.hr
  have hd1 : 1 ≤ dK K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
  have hh0 : (0 : ℝ) ≤ (acH K b v : ℝ) := by positivity
  have hS0 : (0 : ℝ) ≤ acS K r b v := by simp only [acS]; positivity
  have hDpos : (0 : ℝ) < acD K σ := pD_pos hr hd1 σ (fun j => sigma_ge H j)
  have hD0 : (0 : ℝ) ≤ acD K σ := le_of_lt hDpos
  have hz0 : (0 : ℝ) ≤ ((|s| : ℤ) : ℝ) / 2 ^ J := by positivity
  have hTp0 : (0 : ℝ) ≤ estTp t := by simp only [estTp]; positivity
  have ht0nn : (0 : ℝ) ≤ (t0 : ℝ) := Nat.cast_nonneg _
  have hTst0 : (0 : ℝ) ≤ Tst := by linarith [htT, hTp0, ht0nn]
  have htp : estTp t ≤ Tst := by linarith [htT, ht0nn]
  have ht0 : (t0 : ℝ) ≤ Tst := by linarith [htT, hTp0]
  -- ## the Archimedean core, with `estTp t + t₀` replaced by `Tst`
  have hcore0 := est15_arith_core H J t0 t s Tst m hTst hTst0 ht0 htp hm1 hmd
  have hd1R : (0 : ℝ) ≤ (dK K : ℝ) - 1 := by linarith
  have hcore : (1 / m) * ((dK K : ℝ) - m) * estCi K b v σ J t0 t s
      ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * Tst)
        + ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ))
        + ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ))
        + ((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ))
        + 0.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ := by
    have hmono : ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * (estTp t + (t0 : ℝ)))
        ≤ ((dK K : ℝ) - 1) * ((acH K b v : ℝ) * Tst) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT hh0) hd1R
    linarith [hcore0, hmono]
  -- ## the Kummer term
  have hkum : estKum K b v σ J ≤ kumJ K b v σ J := by
    simpa only [estKum] using (num_est15_slacks H J).2.2.2
  have hE0 : (0 : ℝ) ≤ estKum K b v σ J := by simp only [estKum]; positivity
  exact bwLocal384_est15_final_assembly hdR hm1 hh0 hS0 hD0 hz0 hp hLNN0 hE0 hLNN hMonS hkum hcore

end Work.BW

end

/- SOURCE: Submission.Work.BW.one_le_pDj -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-- Arithmetic core: for `r ≥ 2`, `d ≥ 1` and `σ_i ≥ 1/d`, the auxiliary degree
`D_j = ⌊D/(rdσ_j)⌋` (`Defs.pDj`) is at least `1`. -/
private lemma bwLocal385_one_le_pDj_arith {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ i, 1 / (d : ℝ) ≤ σ i) (j : Fin r) : 1 ≤ pDj r d σ j := by
  have hr1 : 1 ≤ r := by omega
  have hrm : r - 1 + 1 = r := Nat.sub_add_cancel hr1
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show (0 : ℕ) < r by omega)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show (0 : ℕ) < d by omega)
  have hσj : (0 : ℝ) < σ j := by
    have h1 : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hdR
    linarith [hσ j]
  -- power identities
  have hpr : (r : ℝ) ^ r = (r : ℝ) ^ (r - 1) * (r : ℝ) := by
    have h := pow_succ (r : ℝ) (r - 1)
    rwa [hrm] at h
  have hpd : (d : ℝ) ^ (r + 1) = (d : ℝ) ^ (r - 1) * (d : ℝ) * (d : ℝ) := by
    have h : (d : ℝ) ^ (r + 1) = (d : ℝ) ^ r * (d : ℝ) := pow_succ _ _
    have h2 : (d : ℝ) ^ r = (d : ℝ) ^ (r - 1) * (d : ℝ) := by
      have hh := pow_succ (d : ℝ) (r - 1)
      rwa [hrm] at hh
    rw [h2] at h
    rw [h]
  -- the complementary product and the logarithm, as local notations
  set Q : ℝ := ∏ i ∈ Finset.univ.erase j, σ i with hQ
  set L : ℝ := Real.log (2 * (r : ℝ) * (d : ℝ)) with hL
  have hprod : ∏ i : Fin r, σ i = σ j * Q := by
    have h := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) σ
    rw [Finset.sdiff_singleton_eq_erase] at h
    simpa [hQ] using h
  have hcard : (Finset.univ.erase j).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hQlow : (1 / (d : ℝ)) ^ (r - 1) ≤ Q := by
    have h := prod_le_prod_of_nonneg (s := Finset.univ.erase j)
      (f := fun _ : Fin r => 1 / (d : ℝ)) (g := σ)
      (fun _ _ => le_of_lt (one_div_pos.mpr hdR)) (fun i _ => hσ i)
    rw [Finset.prod_const, hcard, ← hQ] at h
    exact h
  -- first factor
  have hfac1 : 1 ≤ 2 * (r : ℝ) ^ (r - 1) * (32 : ℝ) ^ (r + 1) * (d : ℝ) * L := by
    rw [hL]
    have hb : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ (r - 1) := one_le_pow₀ hb
    have h2 : (1 : ℝ) ≤ (32 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h4 : (4 / 3 : ℝ) ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := log_2rd_ge hr hd
    have hp1 : (1 : ℝ) ≤ 2 * (r : ℝ) ^ (r - 1) := by linarith
    have hp4 : (1 : ℝ) ≤ Real.log (2 * (r : ℝ) * (d : ℝ)) := by linarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp1 h2) h3) hp4
  -- second factor
  have hfac2 : 1 ≤ (d : ℝ) ^ (r - 1) * Q := by
    have hd_inv : (d : ℝ) * (1 / (d : ℝ)) = 1 := by
      rw [mul_one_div, div_self (ne_of_gt hdR)]
    calc (1 : ℝ) = ((d : ℝ) * (1 / (d : ℝ))) ^ (r - 1) := by rw [hd_inv, one_pow]
      _ = (d : ℝ) ^ (r - 1) * (1 / (d : ℝ)) ^ (r - 1) := by rw [mul_pow]
      _ ≤ (d : ℝ) ^ (r - 1) * Q :=
            mul_le_mul_of_nonneg_left hQlow (pow_nonneg (le_of_lt hdR) _)
  -- the algebraic identity
  have hident : pD r d σ / ((r : ℝ) * (d : ℝ) * σ j)
      = 2 * (r : ℝ) ^ (r - 1) * (32 : ℝ) ^ (r + 1) * (d : ℝ) * L
          * ((d : ℝ) ^ (r - 1) * Q) := by
    rw [div_eq_iff (ne_of_gt (mul_pos (mul_pos hrR hdR) hσj))]
    rw [pD, hprod, ← hL]
    rw [mul_pow, hpr, hpd]
    ring
  rw [pDj]
  apply Nat.le_floor
  rw [hident]
  simpa using one_le_mul_of_one_le_of_one_le hfac1 hfac2

lemma one_le_pDj {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (j : Fin r) : 1 ≤ pDj r (dK K) σ j := by
  have hd : 1 ≤ dK K := Module.finrank_pos
  exact bwLocal385_one_le_pDj_arith H.hr hd σ (fun i => sigma_ge H i) j

end Work.BW

end

/- SOURCE: Submission.Work.BW.est15 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Guidance from the project lead (the requester): BW (15) at level `J` — `est15` below.

# Proof plan (BW §15, p. 44–45; level-`J` version p. 58)

The statement is BW's Liouville-type lower bound for `g^{(J)}(s;t) = acg φ α b k L ι v σ p J μ t0 t s`.

**Putting `x ∈ K`.** `Submission.Work.BW.est15defs` defines the explicit element
`gKJ b k L ι α' h D0 Dj p J μ t0 t s ∈ K`, whose `λ`-summand is `p λ * coefKJ … λ` with
`coefKJ = coefPart * ∏_j (α' j)^{s⌊λ_j/2^J⌋}`, `coefPart = (piRat:K) * ((ulcm h):K)^t0 * (thetaJ:K)`
(`piRat = ∏_m Δ(γ_m(λ);t_m)` at `γ_m(λ) = gamInt b k L (ι m) λ ∈ ℤ`, and
`thetaJ = Θ(s/2^J + λ₋₁; h, λ₀+1, t₀) ∈ ℚ`).  The algebraic identity
`φ (gKJ …) = acg … (s:ℂ)` is **`Work.BW.phi_gKJ_eq_acg`** (proved, file
`Submission/Work/BW/phi_gKJ_eq_acg.lean`).

**Product formula.** With `hg`, `x ≠ 0`; `v₀ := InfinitePlace.mk φ` satisfies `v₀ x = ‖acg …‖`,
and `LiouvilleAux.product_formula_isolate` gives
`m₀ log(v₀ x) = -(∑_{w ≠ v₀} mult_w log(w x) + ∑ᶠ_w log(w x))`, `m₀ = v₀.mult`.

**Per-place bounds.** For every `λ` and every place `w ≠ v₀`:
* `log(w x) ≤ log(⨆_λ w (p λ)) + log(⨆_λ w (coefKJ λ))` (+ `log N` at infinite places,
  `N = Fintype.card (AuxIdx …)`), because `|x|_w ≤ N · max_λ |p λ|_w · max_λ |coefKJ λ|_w`.
* Infinite `w`: `log(w (coefPart λ)) ≤
    T'(1 + log(1 + gamBound/T')) + t₀ log u(h) + (λ₀+1)h(1 + log μ + 1/μ) + (λ₀+1)|z|/μ`
  with `T' = ∑ t_m`, `μ = 57rd`, `z = 2^{-J}s + λ₋₁`; the `Π`-part is
  `log_prod_Delta_le` + `sum_gamInt_le` (`Λ ≤ gamBound K b v σ`), the `Θ`-part is
  `thetaRatQ_log_le`.
* Finite `w`: `log(w (coefPart λ)) ≤ 2Jh(λ₀+1)·(-log(w 2))` — the Kummer/2-adic integrality
  `Work.BW.coefPart_log_finite_le` (from `tijdeman_rat` and the integrality of `deltaRat`/`ulcm`).
  Summing over the finite places with the product formula for the `α'`-monomials gives
  `≤ 2Jh(D₀+1)·d·log 2 + (|s|/2^J) ∑_j D_j logHeight₁(α'_j)`.

**Height identity.** `∑_{w ≠ v₀} mult_w log(⨆_λ w (p λ)) = logHeight p - m₀ · lnp φ p`, from
`Height.logHeight_eq_log_mulHeight`, `Height.mulHeight_eq`, `NumberField.prod_archAbsVal_eq`,
`NumberField.prod_nonarchAbsVal_eq` and `InfinitePlace.apply`.

**Numerics.** `Work.BW.num_card_AuxIdx` (`log N ≤ 0.001·S·D/d`), `Work.BW.num_est15_slacks`
(`σ_j D_j d ≤ D`, `∑_j D_j logHeight₁(α'_j) ≤ D`, `(D₀+1) ≤ 0.007 D (57rd)/d`,
`2Jh(D₀+1)d log 2 ≤ kumJ`), and `Work.BW.num_est15_arch2` (the weighted Archimedean accounting,
with the factor `(d - m₀)`; note that for `d = 1` there are no Archimedean places other than `v₀`).

Combining: `log‖g^{(J)}(s)‖ ≥ lnp - h(p) - (1-1/d)(dhT* + 0.204SD) - 1.007·2^{-J}|s|D - kumJ`;
the per-place allowances sum as `0.018 + 0.075 + 0.1 + 0.001 ≤ 0.204` (in the units of `S·D/d`),
with the `|s|`-part `(1 + 0.007) ≤ 1.007`.
-/

namespace Work.BW

/-- BW (15) at level `J` (Liouville via the product formula over `K`; p. 44–45, p. 58 "(15) remains valid with |s| replaced by 2^{-J}|s| and an extra Kummer contribution"): for an integer `s` with `g^{(J)}(s) ≠ 0`, `log|g(s)| − ln(p) ≥ −{h(p) + (1−1/d)(dhT* + 0·204SD) + 1·007·2^{-J}|s|D + kum_J}`. Uses `Qdesc_val_mem`, `NumberField.prod_abs_eq_one`-type product formula, `num_kum`. -/
theorem est15 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (hg : acg φ α b k L ι v σ p J μ t0 t (s : ℂ) ≠ 0) :
    Real.exp (lnp φ p - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
        + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)) ≤ ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd1 : 1 ≤ dK K := Module.finrank_pos
  have hdR : (0 : ℝ) < (dK K : ℝ) := by exact_mod_cast hd1
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hσpos : ∀ j : Fin r, 0 < σ j := fun j => lt_of_lt_of_le (by positivity) (hσ j)
  have hhnn : (0 : ℝ) ≤ (acH K b v : ℝ) := by positivity
  obtain ⟨-, -, hα'ne, -, -, -, -, -⟩ := H.hBH
  obtain ⟨hsl1, hsl2, hsl3, hsl4⟩ := num_est15_slacks H J
  have hX : gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s ≠ 0 := by
    intro h0
    exact hg (by rw [← phi_gKJ_eq_acg H J μ t0 t s, h0, map_zero])
  have hp0 : p ≠ 0 := by
    intro hp
    exact hX (by simp [gKJ, hp])
  set X : K := gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s with hXdef
  set m₀ : ℝ := ((NumberField.InfinitePlace.mk φ).mult : ℝ) with hm₀
  set NN : ℝ := ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ) with hNN
  set β : Fin r → K := fun j => estBeta s (α' j) with hβdef
  set Mon : NumberField.InfinitePlace K → ℝ := fun w => estMon K σ β J s w with hMon
  set Monf : NumberField.FinitePlace K → ℝ := fun w => estMon K σ β J s w with hMonf
  set Bfin : NumberField.FinitePlace K → ℝ := fun w => estCf K b v σ J w with hBfin
  have hm1 : (1 : ℝ) ≤ m₀ := by
    rw [hm₀]
    have : 1 ≤ (NumberField.InfinitePlace.mk φ).mult := NumberField.InfinitePlace.mult_pos
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m₀ := lt_of_lt_of_le one_pos hm1
  have hm0ne : m₀ ≠ 0 := hmpos.ne'
  have hmd : m₀ ≤ (dK K : ℝ) := by
    rw [hm₀, dK]
    have hsum : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K :=
      NumberField.InfinitePlace.sum_mult_eq
    have hle : (NumberField.InfinitePlace.mk φ).mult ≤ ∑ w : NumberField.InfinitePlace K, w.mult :=
      Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [hsum] at hle
    exact_mod_cast hle
  have hlogh : 0 ≤ Height.logHeight p := Height.logHeight_nonneg p
  have htT : estTp t + (t0 : ℝ) ≤ Tst := by
    have h1 : estTp t + (t0 : ℝ) = ((t0 + ∑ m, t m : ℕ) : ℝ) := by
      rw [show estTp t = (((∑ m : Fin (r - 1), t m) : ℕ) : ℝ) by simp [estTp]]
      push_cast
      ring
    rw [h1]
    exact ht
  have hLNN0 : 0 ≤ Real.log NN := by
    rw [hNN]
    by_cases hc : Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) = 0
    · rw [hc]; simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc)
  have hLNN : Real.log NN ≤ 0.001 * acS K r b v * acD K σ / (dK K : ℝ) := by
    rw [hNN]
    exact num_card_AuxIdx H
  have hβne : ∀ j : Fin r, β j ≠ 0 := by
    intro j
    have hbj : β j = (if 0 ≤ s then α' j else (α' j)⁻¹) := rfl
    rw [hbj]
    split_ifs with hs
    · exact (hα'ne j).1
    · exact inv_ne_zero (hα'ne j).1
  have hβlog : ∀ j : Fin r, Height.logHeight₁ (β j) = Height.logHeight₁ (α' j) := by
    intro j
    have hbj : β j = (if 0 ≤ s then α' j else (α' j)⁻¹) := rfl
    rw [hbj]
    split_ifs with hs
    · rfl
    · exact Height.logHeight₁_inv (α' j)
  have hmon1 : ∀ j : Fin r,
      (∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ),
          ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))
        + (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j)))
      ≤ Height.logHeight₁ (α' j) := by
    intro j
    refine le_trans (est15_mon1 (NumberField.InfinitePlace.mk φ) (β j)) ?_
    rw [hβlog j]
  have hmonhyp : (∑ j : Fin r, (pDj r (dK K) σ j : ℝ) *
      ((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ),
          ((w.mult : ℕ) : ℝ) * Real.posLog (w (β j)))
        + (∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w (β j))))) ≤ acD K σ :=
    le_trans (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hmon1 j) (Nat.cast_nonneg _))) hsl2
  have hmonbnd : (∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w)
      + (∑ᶠ w : NumberField.FinitePlace K, Monf w)
      ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ := by
    rw [hMon, hMonf]
    exact est15_mon_bound (NumberField.InfinitePlace.mk φ) β J s hmonhyp
  have hBfinsupp : Function.HasFiniteSupport Bfin := by
    rw [hBfin]
    refine (NumberField.FinitePlace.hasFiniteMulSupport (K := K)
      (by norm_num : (2 : K) ≠ 0)).subset ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [estCf, h1, Real.log_one]; ring)
  have hMfsupp : Function.HasFiniteSupport Monf := by
    rw [hMonf]
    have hbase : ∀ j : Fin r,
        (Function.mulSupport (fun w : NumberField.FinitePlace K => w (β j))).Finite :=
      fun j => NumberField.FinitePlace.hasFiniteMulSupport (hβne j)
    have hU : (⋃ j : Fin r, Function.mulSupport (fun w : NumberField.FinitePlace K => w (β j))).Finite := by
      have h := Set.Finite.biUnion (Set.finite_univ (α := Fin r))
        (fun j (_ : j ∈ (Set.univ : Set (Fin r))) => hbase j)
      simpa using h
    refine hU.subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Function.mem_mulSupport]
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (by
      change (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Real.posLog (w (β j)) = 0
      have hone : ∀ j : Fin r, Real.posLog (w (β j)) = 0 := fun j => by
        rw [h j, Real.posLog, Real.log_one, max_self]
      simp [hone])
  have hinf : ∀ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), Real.log (w X)
      ≤ Real.log (⨆ lm, w (p lm))
        + Real.log ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ)
        + estCi K b v σ J t0 t s + Mon w := by
    intro w _
    have h := est15_place_inf (φ := φ) (α := α) (c := c) (w := w) (hXdef ▸ hX)
      (fun lm => est15_coefKJ_infl H J t0 t s w (fun lm' => est15_pi_bound H t w lm') lm)
    simp only [hXdef, hMon, hβdef] at h ⊢
    linarith [h]
  have hfin : ∀ w : NumberField.FinitePlace K, Real.log (w X)
      ≤ Real.log (⨆ lm, w (p lm)) + Bfin w + Monf w := by
    intro w
    have hcf : ∀ lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ),
        Real.log (w (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
          ≤ estCf K b v σ J w := by
      intro lm
      have h1 := coefPart_log_finite_le H J t0 t s lm w
      have hv : IsNonarchimedean (fun x : K => w x) := NumberField.FinitePlace.add_le w
      have hw2 : w (2 : K) ≤ 1 := by
        have h2 := hv.apply_intCast_le_one (n := 2)
        simpa using h2
      have h2 : (0 : ℝ) ≤ - Real.log (w 2) := by
        have h3 : Real.log (w 2) ≤ 0 := Real.log_nonpos (by positivity) hw2
        linarith
      have hlt := lm.2.1.isLt
      have hle : ((lm.2.1 : ℕ) : ℝ) + 1 ≤ ((pD0 r (dK K) σ : ℕ) : ℝ) + 1 := by
        have : (lm.2.1 : ℕ) ≤ pD0 r (dK K) σ := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      have h4 : (0 : ℝ) ≤ (2 : ℝ) * J * (acH K b v) := by positivity
      have h5 : ((2 : ℝ) * J * (acH K b v) * (((lm.2.1 : ℕ) : ℝ) + 1))
          ≤ ((2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)) := by
        nlinarith [hle, h4]
      exact le_trans h1 (by rw [estCf]; exact mul_le_mul_of_nonneg_right h5 h2)
    have h := est15_place_fin (φ := φ) (α := α) (c := c) (w := w) (hXdef ▸ hX)
      (fun lm => est15_coefKJ_fin H J t0 t s w hcf lm)
    simp only [hXdef, hBfin, hMonf, hβdef] at h ⊢
    linarith [h]
  have hbr := est15_bracket (NumberField.InfinitePlace.mk φ) X p (hXdef ▸ hX) hp0
    (estCi K b v σ J t0 t s) Bfin Mon Monf hBfinsupp hMfsupp
    (est15_height_id p hp0) hinf hfin
  have hprod := LiouvilleAux.product_formula_isolate (NumberField.InfinitePlace.mk φ) (hXdef ▸ hX)
  have hva : (NumberField.InfinitePlace.mk φ) X = ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
    rw [hXdef, NumberField.InfinitePlace.apply, phi_gKJ_eq_acg H J μ t0 t s]
  have hpos : 0 < ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
    rw [← hva]
    exact NumberField.InfinitePlace.pos_iff.mpr hX
  have hlnp : Real.log (⨆ i, (NumberField.InfinitePlace.mk φ) (p i)) = lnp φ p := rfl
  have hCsum : (∑ᶠ w : NumberField.FinitePlace K, Bfin w) = estKum K b v σ J := by
    rw [hBfin, estKum]
    calc (∑ᶠ w : NumberField.FinitePlace K, estCf K b v σ J w)
        = (∑ᶠ w : NumberField.FinitePlace K,
            ((2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)) * (- Real.log (w 2))) := by
          simp only [estCf]
      _ = ((2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)) *
            (∑ᶠ w : NumberField.FinitePlace K, - Real.log (w (2 : K))) :=
          (mul_finsum (fun w : NumberField.FinitePlace K => - Real.log (w (2 : K))) _).symm
      _ = ((2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)) *
            ((dK K : ℝ) * Real.log 2) := by rw [est15_kummer_sum]
      _ = (2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (dK K : ℝ) * Real.log 2 := by
          ring
  have hmonS : ((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w)
      + (∑ᶠ w : NumberField.FinitePlace K, Monf w)) ≤ (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ := hmonbnd
  have hfina := est15_final_arith (K := K) (n := n) H J t0 t s Tst m₀ (Real.log NN)
    ((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w)
      + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
    hTst htT hm1 hmd hLNN hLNN0 hmonS hlogh
  have hlog : Real.log ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖
      ≥ lnp φ p - (Height.logHeight p
          + (1 - 1 / (dK K : ℝ)) * ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ)
          + 1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J) := by
    rw [← hva]
    have hbracket : (∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ),
          ((w.mult : ℕ) : ℝ) * Real.log (w X))
        + (∑ᶠ w : NumberField.FinitePlace K, Real.log (w X))
        ≤ Height.logHeight p - m₀ * lnp φ p
          + ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + estKum K b v σ J := by
      have hb := hbr
      rw [hlnp] at hb
      rw [hCsum] at hb
      rw [hNN, hm₀]
      linarith [hb]
    have hmul : m₀ * Real.log ((NumberField.InfinitePlace.mk φ) X) ≥
        -(Height.logHeight p - m₀ * lnp φ p
          + ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + estKum K b v σ J) := by
      have hp2 : m₀ * Real.log ((NumberField.InfinitePlace.mk φ) X)
          = -((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ),
                ((w.mult : ℕ) : ℝ) * Real.log (w X))
              + (∑ᶠ w : NumberField.FinitePlace K, Real.log (w X))) := by
        rw [hm₀]
        exact hprod
      rw [hp2]
      linarith [hbracket]
    have h2 : -(1 / m₀) * (Height.logHeight p - m₀ * lnp φ p
          + ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + estKum K b v σ J)
          = -(Height.logHeight p - m₀ * lnp φ p
          + ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + estKum K b v σ J) / m₀ := by
      field_simp
    have hL : Real.log ((NumberField.InfinitePlace.mk φ) X) ≥
        -(1 / m₀) * (Height.logHeight p - m₀ * lnp φ p
          + ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + estKum K b v σ J) := by
      rw [h2]
      exact (div_le_iff₀' hmpos).mpr (by linarith [hmul])
    have hexp : -(1 / m₀) * (Height.logHeight p - m₀ * lnp φ p
          + ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + estKum K b v σ J)
        = lnp φ p - ((1 / m₀) * Height.logHeight p
          + (1 / m₀) * ((dK K : ℝ) - m₀) * (Real.log NN + estCi K b v σ J t0 t s)
          + (1 / m₀) * (((∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk φ), ((w.mult : ℕ) : ℝ) * Mon w))
              + (∑ᶠ w : NumberField.FinitePlace K, Monf w))
          + (1 / m₀) * estKum K b v σ J) := by
      field_simp
      ring
    rw [hexp] at hL
    linarith [hL, hfina]
  exact (Real.le_log_iff_exp_le hpos).mp hlog

end Work.BW

end

/- SOURCE: Submission.Work.BW.est13p -/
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
lemma eval_aeval_scaled {r : ℕ} (ℓ : Fin r → ℂ) (z a b : ℂ) (q : Polynomial ℚ) :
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
lemma bwDuplicate387_eval_prod_X_succ_ptC {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ) (lam : Fin r → ℕ) :
    MvPolynomial.eval (ptC ℓ z) (∏ j : Fin r, MvPolynomial.X j.succ ^ lam j)
      = ∏ j, (Complex.exp (z * ℓ j)) ^ lam j := by
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]; rfl)

/-- The value of the `Qdesc` summand at `ptC ℓ z`. -/
lemma eval_Qdesc_summand {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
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
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_aeval_scaled, bwDuplicate387_eval_prod_X_succ_ptC,
      Theta]
  · rw [if_neg hc, if_neg hc, map_zero]


/-! ### The Cauchy bound for `Θ`

BW's (13) needs `‖Θ(2^{-J}z + λ_{-1}; h, λ₀+1, t₀)‖ ≤ (e(2 + |z|/(2^J h)))^{h(λ₀+1)}` (p. 43:
`|Θ(z;t)| ≤ …(e(2+|z|/h))^{h(D₀+1)}`).  We obtain the base `2 + |z|/k` from Cauchy's estimate at
radius `1` (whence `|w| ≤ |z| + 1` on the circle) and `norm_Delta_le`. -/

/-- The `m`-th analytic derivative of the polynomial function of `P` is the formal `m`-th
derivative of `P`, evaluated at the point. -/
private lemma bwLocal387_iteratedDeriv_poly_eval (P : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => P.eval w) = fun w => (Polynomial.derivative^[m] P).eval w := by
  induction m with
  | zero => ext w; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext w
    simp

/-- **Cauchy's estimate at radius `1`.** Every Taylor coefficient of `P` at `z` is bounded by `C`,
provided `‖P‖ ≤ C` on the circle `‖w - z‖ = 1`. In particular the bound is uniform in `m`. -/
private lemma bwLocal387_norm_taylor_coeff_le (P : Polynomial ℂ) (m : ℕ) (z : ℂ) (C : ℝ)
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
      congr_fun (bwLocal387_iteratedDeriv_poly_eval P m) z, h3, norm_mul, Complex.norm_natCast, one_pow,
      div_one] at h
    have hm1 : (1:ℝ) ≤ (m.factorial : ℝ) := by
      have := Nat.factorial_pos m
      exact_mod_cast this
    nlinarith [h, hm1]
  exact le_of_mul_le_mul_left hkey (by positivity : (0:ℝ) < (m.factorial : ℝ))

/-- `‖Θ(z;k,l,m)‖ ≤ (e(2 + |z|/k))^{kl}` for `k ≥ 1` (BW §12, p. 43). -/
theorem Theta_bound (z : ℂ) (k l m : ℕ) (hk : 1 ≤ k) :
    ‖Theta z k l m‖ ≤ (Real.exp 1 * (2 + ‖z‖ / (k : ℝ))) ^ (k * l) := by
  rw [Theta_eq_taylor_coeff z k l m]
  refine bwLocal387_norm_taylor_coeff_le ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)) m z _ ?_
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
lemma est13_corr {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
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
theorem ellM_sum_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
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

private lemma bwLocal387_syl_pos' (i : ℕ) : 0 < syl i := by
  have := syl_two_le i; omega

/-- `2 * syl j ≤ syl (j+1)` for `j ≥ 1`, hence `2 ^ i ≤ syl i`. -/
private lemma bwLocal387_two_mul_syl_le (j : ℕ) (hj : 1 ≤ j) : 2 * syl j ≤ syl (j + 1) := by
  have h3 : 3 ≤ syl j := by
    have h := syl_mono hj
    have h1 : syl 1 = 3 := by decide
    omega
  obtain ⟨m, hm⟩ : ∃ m, syl j = m + 3 := ⟨syl j - 3, by omega⟩
  rw [syl_succ, hm]
  have h1 : m + 3 - 1 = m + 2 := by omega
  rw [h1]
  nlinarith [Nat.zero_le m]

private lemma bwLocal387_two_pow_le_syl_c (i : ℕ) : 2 ^ i ≤ syl i := by
  rcases i with _ | k
  · simp [syl_zero]
  · have h : ∀ k, 3 * 2 ^ k ≤ syl (k + 1) := by
      intro k
      induction k with
      | zero => simpa using (by decide : (3:ℕ) ≤ syl 1)
      | succ k ih =>
        have h1 : 2 * syl (k + 1) ≤ syl ((k + 1) + 1) := bwLocal387_two_mul_syl_le (k + 1) (by omega)
        calc 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ]; ring
          _ ≤ 2 * syl (k + 1) := by linarith [ih]
          _ ≤ syl ((k + 1) + 1) := h1
    have hk := h k
    have h2 : 2 ^ (k + 1) ≤ 3 * 2 ^ k := by
      calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        _ ≤ 3 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 3)
    exact le_trans h2 hk

/-- The Egyptian-fraction identity for `syl`, over `ℝ`. -/
private lemma bwLocal387_syl_sum_inv_real (n : ℕ) :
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
private lemma bwLocal387_log4096_le' : Real.log (4096 : ℝ) ≤ 8.32 := by
  have h : (4096 : ℝ) = 2 ^ 12 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  nlinarith [Real.log_two_lt_d9]

/-- Arithmetic for the range `4096 ≤ k < syl 5`: `6 log k + log (k+1) - 5 ≤ 0.0174 k`. -/
private lemma bwLocal387_hanson_mid_arith (k : ℕ) (hk : 4096 ≤ k) :
    6 * Real.log (k : ℝ) + Real.log ((k : ℝ) + 1) - 5 ≤ 0.0174 * (k : ℝ) := by
  refine Nat.le_induction ?base ?step k hk
  case base =>
    have h1 : Real.log ((4096 : ℕ) : ℝ) ≤ 8.32 := bwLocal387_log4096_le'
    have h2 : Real.log ((4096 : ℝ) + 1) ≤ 8.3203 := by
      have h3 : (4096 : ℝ) + 1 ≤ (4096 : ℝ) * (1 + 1 / 4096) := by norm_num
      have h4 : Real.log ((4096 : ℝ) + 1) ≤ Real.log ((4096 : ℝ) * (1 + 1 / 4096)) :=
        Real.log_le_log (by norm_num) h3
      rw [Real.log_mul (by norm_num) (by norm_num)] at h4
      have h5 : Real.log (4096 : ℝ) ≤ 8.32 := bwLocal387_log4096_le'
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
private lemma bwLocal387_sylActRange (k : ℕ) :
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
private theorem bwLocal387_log_multinomial_bound (k : ℕ) (hk : 4096 ≤ k) :
    Real.log ((k.factorial : ℝ) / (sylBlocks k : ℝ)) ≤ 1.1 * (k : ℝ) := by
  classical
  set I : Finset ℕ := (Finset.range (k + 1)).filter (fun i => syl i ≤ k) with hIdef
  set n : ℕ := I.card with hndef
  have hIrange : I = Finset.range n := by
    have h : I = Finset.range I.card := by rw [hIdef]; exact bwLocal387_sylActRange k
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
    rw [Nat.le_div_iff_mul_le (bwLocal387_syl_pos' i)]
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
    have hs : 0 < syl i := bwLocal387_syl_pos' i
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
      have hsi : (0 : ℝ) < (syl i : ℝ) := by have h := bwLocal387_syl_pos' i; exact_mod_cast h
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
    have hsi : (0 : ℝ) < (syl i : ℝ) := by have h := bwLocal387_syl_pos' i; exact_mod_cast h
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
      exact bwLocal387_syl_sum_inv_real n
    have hX : ∑ i ∈ I, ((k : ℝ) / (syl i : ℝ)) = (k : ℝ) - (k : ℝ) / ((syl n : ℝ) - 1) := by
      have hA1 : ∑ i ∈ I, ((k : ℝ) / (syl i : ℝ))
          = (k : ℝ) * ∑ i ∈ I, (1 : ℝ) / (syl i : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [div_eq_mul_one_div]
      rw [hA1, hsum_inv]
      ring
    have hdiv1 : ∀ i ∈ I, ((k : ℝ) / (syl i : ℝ)) - 1 ≤ ((k / syl i : ℕ) : ℝ) := by
      intro i hi
      have hs : 0 < syl i := bwLocal387_syl_pos' i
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
      have harith := bwLocal387_hanson_mid_arith k hk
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
        have hpow : 2 ^ (n - 1) ≤ syl (n - 1) := bwLocal387_two_pow_le_syl_c _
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
theorem hanson_ulcm_log_le (k : ℕ) : Real.log (ulcm k) ≤ 1.1 * (k : ℝ) := by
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
    exact le_trans hlog1 (bwLocal387_log_multinomial_bound k hk)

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
private helpers (`bwLocal387_log_multinomial_bound`, `est13_corr`, `bwLocal387_norm_taylor_coeff_le`, ...). -/
theorem est13p {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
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
      have h := hanson_ulcm_log_le (acH K b v)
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
      eval_Qdesc_summand φ b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t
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
      have h4a := Theta_bound (((2 : ℂ) ^ J)⁻¹ * z + ((lm.1 : ℕ) : ℂ)) (acH K b v)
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
        have hS := ellM_sum_le H J (fun j => (lm.2.2 j : ℕ) / 2 ^ J)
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
      est13_corr hr hd σ hσ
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

/- SOURCE: Submission.Work.BW.est16_half_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Arithmetic core of the half-step estimate `est16_half_arith` (BW §19, half-integer
points).  The exponential inequality is reduced — by taking logarithms, i.e. multiplying
`Real.exp u` by `2 = Real.exp (Real.log 2)` — to the linear inequality
`u + log 2 ≤ v`, which is then closed by explicitly expanding the two composite factors
and combining the six stated bounds with the elementary `2^r ≥ 4`.  The margin is
`(4.195 - 6.983 · 2^r) SD ≤ -23.7 SD ≤ 0`. -/
theorem est16_half_arith {d h S D Tst Hp kumJ ss A : ℝ} {r J : ℕ}
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hS : 0 < S) (hD : 0 ≤ D) (hss0 : 0 ≤ ss)
    (hTs : d * h * Tst ≤ 0.735 * S * D)
    (hHp : Hp ≤ 0.85 * S * D)
    (hss : ss / 2 ^ J ≤ 2 ^ r * S)
    (hkum : kumJ ≤ 2.2 * S * D)
    (hSD : Real.log 2 ≤ 0.001 * S * D) :
    Real.exp (A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 ^ J) / S - 9 * 2 ^ r) * S * D) * 2
      ≤ Real.exp (A - (Hp + (1 - 1 / d) * (d * h * Tst + 0.204 * S * D) + 1.007 * (ss / 2 ^ J) * D + kumJ)) := by
  have hdpos : (0:ℝ) < d := by linarith
  have hdne : d ≠ 0 := ne_of_gt hdpos
  have hSne : S ≠ 0 := ne_of_gt hS
  have h2r4 : (4:ℝ) ≤ (2:ℝ)^r := by
    have h : (2:ℝ)^2 ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
    norm_num at h; exact h
  have h1dle : 1/d ≤ 1 := by rw [div_le_iff₀ hdpos]; linarith
  have hSD0 : (0:ℝ) ≤ S * D := mul_nonneg (le_of_lt hS) hD
  have h1dSD : (1/d) * (S*D) ≤ S*D := by
    have h := mul_le_mul_of_nonneg_right h1dle hSD0
    simpa using h
  have hssD : (ss/2^J) * D ≤ (2^r * S) * D := mul_le_mul_of_nonneg_right hss hD
  -- Expand the coefficient product, cancelling the `S` against the division by `S`.
  have hterm : (0.205 * (1 / d) + 1.01 * (ss / 2 ^ J) / S - 9 * 2 ^ r) * S * D
      = 0.205 * (1/d) * (S*D) + 1.01 * (ss/2^J) * D - 9 * 2^r * (S*D) := by
    have hSdiv : 1.01 * ((ss / 2^J) / S) * S * D = 1.01 * (ss/2^J) * D := by
      field_simp
    calc (0.205 * (1 / d) + 1.01 * (ss / 2 ^ J) / S - 9 * 2 ^ r) * S * D
        = 0.205 * (1/d) * S * D + 1.01 * ((ss/2^J)/S) * S * D - 9 * 2^r * S * D := by ring
      _ = 0.205 * (1/d) * (S*D) + 1.01 * (ss/2^J) * D - 9 * 2^r * (S*D) := by rw [hSdiv]; ring
  -- Expand `(1 - 1/d) * (...)`, using `(1/d) * d = 1` so that `d * h * Tst` reappears.
  have hb : (1 - 1/d) * (d * h * Tst + 0.204 * S * D)
      = (d * h * Tst - h * Tst) + (0.204 * (S*D) - 0.204 * ((1/d) * (S*D))) := by
    have hdm : (1/d) * d = 1 := by rw [one_div, inv_mul_cancel₀ hdne]
    have h1 : (1 - 1/d) * d = d - 1 := by rw [sub_mul, one_mul, hdm]
    calc (1 - 1/d) * (d * h * Tst + 0.204 * S * D)
        = (1 - 1/d) * (d * h * Tst) + (1 - 1/d) * (0.204 * S * D) := by ring
      _ = ((1 - 1/d) * d) * (h * Tst) + (0.204 * (S*D) - (1/d) * (0.204 * S*D)) := by ring
      _ = (d - 1) * (h * Tst) + (0.204 * (S*D) - 0.204 * ((1/d) * (S*D))) := by rw [h1]; ring
      _ = (d * h * Tst - h * Tst) + (0.204 * (S*D) - 0.204 * ((1/d) * (S*D))) := by ring
  have hmain : A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 ^ J) / S - 9 * 2 ^ r) * S * D
        + Real.log 2
      ≤ A - (Hp + (1 - 1 / d) * (d * h * Tst + 0.204 * S * D) + 1.007 * (ss / 2 ^ J) * D + kumJ) := by
    rw [hterm, hb]
    nlinarith [hTs, hHp, hkum, hSD, h1dSD, hssD, h2r4, hSD0]
  calc Real.exp (A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 ^ J) / S - 9 * 2 ^ r) * S * D) * 2
      = Real.exp (A + h * Tst + (0.205 * (1 / d) + 1.01 * (ss / 2 ^ J) / S - 9 * 2 ^ r) * S * D
          + Real.log 2) := by
        conv_rhs => rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ Real.exp (A - (Hp + (1 - 1 / d) * (d * h * Tst + 0.204 * S * D)
          + 1.007 * (ss / 2 ^ J) * D + kumJ)) := Real.exp_le_exp.mpr hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.est16_main_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem est16_main_arith {d h S D Tst Hp kumJ ss nz : ℝ} {J : ℕ}
    (hd : 1 ≤ d) (hS : 0 < S) (hD : 0 ≤ D) (hss0 : 0 ≤ ss)
    (hHp : Hp ≤ 0.85 * S * D)
    (hSD : Real.log 2 ≤ 0.001 * S * D) :
    h * Tst + 0.204 * (1 / d) * S * D + 1.008 * (nz / 2 ^ J) * D
        + (Hp + (1 - 1 / d) * (d * h * Tst + 0.204 * S * D) + 1.007 * (ss / 2 ^ J) * D + kumJ)
        + Real.log 2
      ≤ d * h * Tst + 1.055 * S * D + 1.008 * ((nz + ss) / 2 ^ J) * D + kumJ := by
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd
  have hdne : d ≠ 0 := ne_of_gt hdpos
  -- The `h·Tst` and `0.204·S·D` terms combine exactly into `d·h·Tst + 0.204·S·D`.
  have hkey1 : h * Tst + 0.204 * (1 / d) * S * D + (1 - 1 / d) * (d * h * Tst + 0.204 * S * D)
      = d * h * Tst + 0.204 * S * D := by
    field_simp
    ring
  -- The `nz` and `ss` contributions: the `ss` coefficient drops from 1.008 to 1.007.
  have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hkey2 : 1.008 * (nz / 2 ^ J) * D + 1.007 * (ss / 2 ^ J) * D
      ≤ 1.008 * ((nz + ss) / 2 ^ J) * D := by
    rw [add_div]
    have hnn : 0 ≤ 0.001 * (ss / 2 ^ J) * D := by
      have : 0 ≤ ss / 2 ^ J := div_nonneg hss0 (le_of_lt hpos)
      nlinarith [hD]
    linarith
  -- `Hp + log 2 ≤ 0.85·S·D + 0.001·S·D`, so `0.204 + Hp + log 2 ≤ 1.055·S·D`.
  have h3 : Hp + Real.log 2 ≤ 0.85 * S * D + 0.001 * S * D := add_le_add hHp hSD
  linarith [hkey1, hkey2, h3]

end Work.BW

end

/- SOURCE: Submission.Work.BW.est16 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester): BW analytic_core split, node `est16`
(BW (16) at descent level `J`, p. 45 and p. 58). -/

namespace Work.BW

/-! ## `est16`: BW (16) at descent level `J`

BW (16) is assembled here from the three estimates of BW §14–15 at level `J`:
`est13p` (13) bounds `f(z)` from above, `est14` (14) bounds `f(s) − g(s)`, and `est15` (15) bounds
`g(s)` from below (Liouville).  The bridge is the argument of BW p. 44–45:

* `est15` at `s` and `est14` at `s`, together with the arithmetic margin between the two
  (the `−9·2^r SD` of (14) against the `+2·2^r SD` of (15)), give `‖g(s)‖ ≤ 2‖f(s)‖`;
* `est13` at `z` against `est15` at `s` then gives the claim, the `log 2` produced by the
  factor `2` being absorbed by `log 2 ≤ 0·001 SD` (`num_kum`).

The two real-arithmetic bookkeeping lemmas are the sibling modules `est16_half_arith` and
`est16_main_arith`; `est16_glue` below is the analytic `exp`/norm shuffling. -/

/-- Norm-and-`exp` glue: from `‖u‖ ≤ e^{A+C}`, `‖v−w‖ ≤ e^{A+X}`, `e^{A−Z} ≤ ‖w‖` and the two
exponent inequalities `e^{A+X}·2 ≤ e^{A−Z}`, `C+Z+log 2 ≤ G`, deduce `‖u‖ ≤ ‖v‖ e^G`. -/
theorem est16_glue {A X Z C G : ℝ} {u v w : ℂ}
    (h13 : ‖u‖ ≤ Real.exp (A + C)) (h14 : ‖v - w‖ ≤ Real.exp (A + X))
    (h15 : Real.exp (A - Z) ≤ ‖w‖) (hα : Real.exp (A + X) * 2 ≤ Real.exp (A - Z))
    (hβ : C + Z + Real.log 2 ≤ G) :
    ‖u‖ ≤ ‖v‖ * Real.exp G := by
  have h2log : (2:ℝ) = Real.exp (Real.log 2) := by rw [Real.exp_log]; norm_num
  -- (14) at `s` against (15) at `s`: `‖g(s)‖ ≤ 2‖f(s)‖`
  have h2 : Real.exp (A - Z) ≤ ‖v‖ * 2 := by
    have hwv : (w - v) + v = w := by ring
    have hw : ‖w‖ ≤ Real.exp (A + X) + ‖v‖ := by
      calc ‖w‖ = ‖(w - v) + v‖ := by rw [hwv]
        _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
        _ = ‖v - w‖ + ‖v‖ := by rw [norm_sub_rev]
        _ ≤ Real.exp (A + X) + ‖v‖ := by linarith [h14]
    have hE : Real.exp (A - Z) ≤ Real.exp (A + X) + ‖v‖ := le_trans h15 hw
    have h3 : Real.exp (A + X) ≤ Real.exp (A - Z) / 2 := by linarith [hα]
    linarith
  have h4 : Real.exp (A - Z) / 2 ≤ ‖v‖ := by linarith [h2]
  -- (13) at `z` against (15) at `s`, the `log 2` being absorbed
  have h5 : Real.exp (A + C) * 2 ≤ Real.exp (A - Z) * Real.exp G := by
    have e1 : Real.exp (A + C) * 2 = Real.exp (A + C + Real.log 2) := by
      conv_lhs => rw [h2log]
      rw [← Real.exp_add]
    rw [e1, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc ‖u‖ ≤ Real.exp (A + C) := h13
    _ ≤ ‖v‖ * Real.exp G := by nlinarith [h5, h4, Real.exp_pos G]

/-- BW (16) at level `J` (p. 45, p. 58): for integer `s`, `2^{-J}|s| ≤ 2^r S`, `g(s) ≠ 0`: `log|f(z)/f(s)| ≤ dhT* + 1·055SD + 1·008·2^{-J}(|z|+|s|)D + kum_J`. First `|f(s) − g(s)| < ½|g(s)|` ((14) ≤ ln(p) − 7·2^rSD against (15) ≥ −2·2^rSD); then (12), (13), (15). -/
theorem est16 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (hJ : J ≤ pI r (dK K)) (μ : Fin r → ℕ) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (ht : ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ Tst) (s : ℤ)
    (hs : ((|s| : ℤ) : ℝ) / 2 ^ J ≤ 2 ^ r * acS K r b v) (hg : acg φ α b k L ι v σ p J μ t0 t (s : ℂ) ≠ 0) (z : ℂ) :
    ‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤ ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ *
      Real.exp ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.055 * acS K r b v * acD K σ +
        1.008 * ((‖z‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J) := by
  classical
  -- the parameters are non-degenerate
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := by
    have hpos : 0 < dK K := by
      haveI : Nontrivial K := inferInstance
      exact Module.finrank_pos (R := ℚ) (M := K)
    omega
  have hdR : (1:ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd
  have hh : 19 ≤ acH K b v := (acH_lower H).1
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hlog2rd : 0 < Real.log (2 * r * (dK K : ℝ)) := log_2rd_pos hr hd
  have hDpos : 0 < acD K σ := pD_pos hr hd σ hσ
  have hSpos : 0 < acS K r b v := by
    have h1 : 0 < pS r (dK K) (acH K b v) := by
      rw [pS]
      have : 0 < acH K b v := by omega
      positivity
    exact_mod_cast h1
  have hss0 : (0:ℝ) ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg s
  -- `Tst ≤ T`, so `dhT* ≤ 0·735 SD` (`num_T`)
  have hTs : (dK K : ℝ) * (acH K b v : ℝ) * Tst ≤ 0.735 * acS K r b v * acD K σ := by
    have h1 := (num_T hr hd hh σ hσ).2.2.1
    have h2 : Tst ≤ (pT r (dK K) σ : ℝ) := hTst
    have h3 : (0:ℝ) ≤ (dK K : ℝ) * (acH K b v : ℝ) := by positivity
    calc (dK K : ℝ) * (acH K b v : ℝ) * Tst
        ≤ (dK K : ℝ) * (acH K b v : ℝ) * (pT r (dK K) σ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ ≤ 0.735 * acS K r b v * acD K σ := h1
  have hHp : Height.logHeight p ≤ 0.85 * acS K r b v * acD K σ := H.hp12
  have hSD : Real.log 2 ≤ 0.001 * acS K r b v * acD K σ := (num_kum hr hd hh σ hσ J).2.2
  -- the Kummer contribution stays below `2·2 SD` (BW p. 58: `0·044 J ≤ 2·2 log(2rd)`)
  have hkum : kumJ K b v σ J ≤ 2.2 * acS K r b v * acD K σ := by
    rw [kumJ]
    have hJle : (J : ℝ) ≤ 50 * Real.log (2 * r * (dK K : ℝ)) := by
      have h1 : (pI r (dK K) : ℝ) ≤ 50 * Real.log (2 * r * (dK K : ℝ)) := by
        simpa only [pI] using
          Nat.floor_le (show (0:ℝ) ≤ 50 * Real.log (2 * r * (dK K : ℝ)) by positivity)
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
  -- the three estimates of BW §14–15 at level `J`
  have h13 := est13p H J μ Tst hTst t0 t ht z
  have h14 := est14 H J hJ μ Tst hTst t0 t ht (s : ℂ)
  have h15 := est15 H J μ Tst hTst t0 t ht s hg
  have hnrm : ‖((s : ℤ) : ℂ)‖ = ((|s| : ℤ) : ℝ) := by simp
  rw [hnrm] at h14
  -- abbreviations matching the three exponents and the target exponent
  set A : ℝ := lnp φ p with hA
  set G : ℝ := (dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.055 * acS K r b v * acD K σ +
        1.008 * ((‖z‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J with hG
  set X : ℝ := (acH K b v : ℝ) * Tst +
    (0.205 * (1 / (dK K : ℝ)) + 1.01 * (((|s| : ℤ) : ℝ) / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
      acS K r b v * acD K σ with hX
  set Z : ℝ := Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
      ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J with hZ
  set C : ℝ := (acH K b v : ℝ) * Tst + 0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ +
    1.008 * (‖z‖ / 2 ^ J) * acD K σ with hC
  have h13' : ‖acf φ α b k L ι v σ p J μ t0 t z‖ ≤ Real.exp (A + C) := by
    convert h13 using 2 <;> ring
  have h14' : ‖acf φ α b k L ι v σ p J μ t0 t (s : ℂ) - acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ ≤
      Real.exp (A + X) := by
    convert h14 using 2 <;> ring
  have h15' : Real.exp (A - Z) ≤ ‖acg φ α b k L ι v σ p J μ t0 t (s : ℂ)‖ := by
    convert h15 using 2 <;> ring
  -- the two arithmetic margins
  have hα0 := est16_half_arith (A := A) (h := (acH K b v : ℝ)) (d := (dK K : ℝ))
    (ss := ((|s| : ℤ) : ℝ)) (S := acS K r b v) (D := acD K σ) (Tst := Tst)
    (Hp := Height.logHeight p) (kumJ := kumJ K b v σ J) (J := J) (r := r)
    hr hdR hSpos (le_of_lt hDpos) hss0 hTs hHp hs hkum hSD
  have hα : Real.exp (A + X) * 2 ≤ Real.exp (A - Z) := by
    rw [show A + X = (A + (acH K b v : ℝ) * Tst +
        (0.205 * (1 / (dK K : ℝ)) + 1.01 * (((|s| : ℤ) : ℝ) / 2 ^ J) / acS K r b v - 9 * 2 ^ r) *
          acS K r b v * acD K σ) from by rw [hX]; ring,
      show A - Z = (A - (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
        ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
        1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J)) from by rw [hZ]]
    exact hα0
  have hβ0 := est16_main_arith (h := (acH K b v : ℝ)) (d := (dK K : ℝ))
    (ss := ((|s| : ℤ) : ℝ)) (S := acS K r b v) (D := acD K σ) (Tst := Tst)
    (Hp := Height.logHeight p) (kumJ := kumJ K b v σ J) (nz := ‖z‖) (J := J)
    hdR hSpos (le_of_lt hDpos) hss0 hHp hSD
  have hβ : C + Z + Real.log 2 ≤ G := by
    rw [show C + Z + Real.log 2 = ((acH K b v : ℝ) * Tst +
        0.204 * (1 / (dK K : ℝ)) * acS K r b v * acD K σ + 1.008 * (‖z‖ / 2 ^ J) * acD K σ +
        (Height.logHeight p + (1 - 1 / (dK K : ℝ)) *
          ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 0.204 * acS K r b v * acD K σ) +
          1.007 * (((|s| : ℤ) : ℝ) / 2 ^ J) * acD K σ + kumJ K b v σ J) +
        Real.log 2) from by rw [hC, hZ],
      show G = ((dK K : ℝ) * (acH K b v : ℝ) * Tst + 1.055 * acS K r b v * acD K σ +
        1.008 * ((‖z‖ + ((|s| : ℤ) : ℝ)) / 2 ^ J) * acD K σ + kumJ K b v σ J) from by rw [hG]]
    exact hβ0
  exact est16_glue h13' h14' h15' hα hβ

end Work.BW

end

/- SOURCE: Submission.Work.BW.taylorC_acf_expand_clean -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Self-contained port of `Submission.Work.BW.taylorC_acf_expand` (`Work.BW.taylorC_acf_expand`).
The auxiliary development of `Submission.Work.BW.taylorC_aux` (together with the two
lemmas `iteratedDeriv_fAt` and `ellM_eq_sum_derVec` it depends on) is inlined below in the
fresh namespace `Work.BW.TC`, so that this module imports `DefsAC` only and can be imported
alongside `Submission.Work.BW.est21_l_vanish_n`. -/

namespace Work.BW.TC

/-- The operator `D_ℓ = ∂/∂Y₀ + Σᵢ ℓᵢ Yᵢ ∂/∂Yᵢ` of the BW §17 chain rule, as a plain function. -/
private noncomputable def bwLocal391_idfD {r : ℕ} (ℓ : Fin r → ℂ) :
    MvPolynomial (Fin (r + 1)) ℂ → MvPolynomial (Fin (r + 1)) ℂ :=
  fun Q => MvPolynomial.pderiv 0 Q +
    ∑ i : Fin r, MvPolynomial.C (ℓ i) * MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ Q

/-- The same operator bundled as a `Derivation`, which gives the Leibniz rule for free. -/
private noncomputable def bwLocal391_idfDd {r : ℕ} (ℓ : Fin r → ℂ) :
    Derivation ℂ (MvPolynomial (Fin (r + 1)) ℂ) (MvPolynomial (Fin (r + 1)) ℂ) :=
  MvPolynomial.pderiv 0 +
    ∑ i : Fin r, (MvPolynomial.C (ℓ i) * MvPolynomial.X i.succ) • MvPolynomial.pderiv i.succ

private lemma bwLocal391_idfDd_apply {r : ℕ} (ℓ : Fin r → ℂ) (Q : MvPolynomial (Fin (r + 1)) ℂ) :
    bwLocal391_idfDd ℓ Q = bwLocal391_idfD ℓ Q := by
  simp [bwLocal391_idfDd, bwLocal391_idfD, smul_eq_mul]

/-- The chain rule on the curve: `deriv (z ↦ P(z, e^{zℓ})) = (D_ℓ P)(z, e^{zℓ})`. -/
private lemma bwLocal391_hasDerivAt_fAt {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (z : ℂ) :
    HasDerivAt (fAt ℓ P) (fAt ℓ (bwLocal391_idfD ℓ P) z) z := by
  have hX : ∀ n : Fin (r + 1),
      HasDerivAt (fAt ℓ (MvPolynomial.X n)) (fAt ℓ (bwLocal391_idfD ℓ (MvPolynomial.X n)) z) z := by
    intro n
    refine Fin.cases ?h0 ?hs n
    · have hD : fAt ℓ (bwLocal391_idfD ℓ (MvPolynomial.X 0)) z = 1 := by
        simp [bwLocal391_idfD, fAt, MvPolynomial.pderiv_X, Fin.succ_ne_zero]
      rw [hD]
      have hfun : fAt ℓ (MvPolynomial.X 0) = fun w => w := by
        funext w; simp [fAt, ptC, Fin.cons_zero]
      rw [hfun]
      exact hasDerivAt_id z
    · intro i
      have hp : bwLocal391_idfD ℓ (MvPolynomial.X i.succ) = MvPolynomial.C (ℓ i) * MvPolynomial.X i.succ := by
        simp only [bwLocal391_idfD]
        rw [MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i)]
        rw [zero_add, Finset.sum_eq_single i]
        · rw [MvPolynomial.pderiv_X_self]; simp
        · intro j _ hj
          rw [MvPolynomial.pderiv_X_of_ne (fun h => hj (Fin.succ_inj.mp h).symm)]
          simp
        · intro h; exact absurd (Finset.mem_univ i) h
      have hD : fAt ℓ (bwLocal391_idfD ℓ (MvPolynomial.X i.succ)) z = ℓ i * Complex.exp (z * ℓ i) := by
        rw [hp]
        simp [fAt, ptC, MvPolynomial.eval_mul, Fin.cons_succ]
      rw [hD]
      have hfun : fAt ℓ (MvPolynomial.X i.succ) = fun w => Complex.exp (w * ℓ i) := by
        funext w; simp [fAt, ptC, Fin.cons_succ]
      rw [hfun]
      have hg : HasDerivAt (fun w : ℂ => w * ℓ i) (ℓ i) z := by
        simpa using (hasDerivAt_id z).mul_const (ℓ i)
      have hthis : HasDerivAt (fun w : ℂ => Complex.exp (w * ℓ i))
          (Complex.exp (z * ℓ i) * ℓ i) z :=
        (Complex.hasDerivAt_exp (z * ℓ i)).comp z hg
      convert hthis using 1
      ring
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hD : bwLocal391_idfD ℓ (MvPolynomial.C a) = 0 := by
      simp only [← bwLocal391_idfDd_apply]
      simp [bwLocal391_idfDd]
    have hfun : fAt ℓ (MvPolynomial.C a) = fun _ => a := by
      funext w; simp [fAt]
    rw [hfun, hD]
    simpa [fAt] using hasDerivAt_const z a
  | add p q hp hq =>
    have hfun : fAt ℓ (p + q) = fAt ℓ p + fAt ℓ q := by
      funext w; simp [fAt]
    rw [hfun]
    have hD : bwLocal391_idfD ℓ (p + q) = bwLocal391_idfD ℓ p + bwLocal391_idfD ℓ q := by
      simp only [← bwLocal391_idfDd_apply, map_add]
    rw [hD]
    have hval : fAt ℓ (bwLocal391_idfD ℓ p + bwLocal391_idfD ℓ q) z = fAt ℓ (bwLocal391_idfD ℓ p) z + fAt ℓ (bwLocal391_idfD ℓ q) z := by
      simp [fAt]
    rw [hval]
    exact hp.add hq
  | mul_X p n hp =>
    have hfun : fAt ℓ (p * MvPolynomial.X n) = fAt ℓ p * fAt ℓ (MvPolynomial.X n) := by
      funext w; simp [fAt, MvPolynomial.eval_mul]
    rw [hfun]
    have hpoly : bwLocal391_idfD ℓ (p * MvPolynomial.X n) =
        p * bwLocal391_idfD ℓ (MvPolynomial.X n) + MvPolynomial.X n * bwLocal391_idfD ℓ p := by
      simp only [← bwLocal391_idfDd_apply, Derivation.leibniz, smul_eq_mul]
    rw [hpoly]
    have hval : fAt ℓ (p * bwLocal391_idfD ℓ (MvPolynomial.X n) + MvPolynomial.X n * bwLocal391_idfD ℓ p) z =
        fAt ℓ (bwLocal391_idfD ℓ p) z * fAt ℓ (MvPolynomial.X n) z +
          fAt ℓ p z * fAt ℓ (bwLocal391_idfD ℓ (MvPolynomial.X n)) z := by
      simp only [fAt, map_add, map_mul]
      ring
    rw [hval]
    exact hp.mul (hX n)


/-- Chain rule on the curve (BW §17 first display): `(d/dz)^m P(z, e^{zℓ}) = (D_ℓ^m P)(z, e^{zℓ})` with `D_ℓ = ∂/∂Y₀ + Σ ℓ_i Y_i ∂/∂Y_i`. -/
theorem iteratedDeriv_fAt {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) (m : ℕ)
    (z : ℂ) :
    iteratedDeriv m (fAt ℓ P) z =
      fAt ℓ ((fun Q => MvPolynomial.pderiv 0 Q + ∑ i : Fin r, MvPolynomial.C (ℓ i) *
          MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ Q)^[m] P) z := by
  have key : ∀ P : MvPolynomial (Fin (r + 1)) ℂ,
      iteratedDeriv m (fAt ℓ P) = fAt ℓ ((bwLocal391_idfD ℓ)^[m] P) := by
    intro P
    induction m with
    | zero => simp [iteratedDeriv_zero]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext w
      rw [Function.iterate_succ_apply']
      exact (bwLocal391_hasDerivAt_fAt ℓ ((bwLocal391_idfD ℓ)^[m] P) w).deriv
  exact congrFun (key P) z

/-- BW §17: `M_j = Σ_i (2^{-v} log α_i / b_k)·(b_k ∂L_j/∂z_i − b_i ∂L_j/∂z_k)`, i.e. `D_{ellM} = ∂₀ + Σ_i a_i ∂*_i` with `a_i = 2^{-v} log α_i / b_k` (BW's `a(t')`). -/
theorem ellM_eq_sum_derVec {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (hbk : b k ≠ 0) (j : Fin r) :
    ellM φ α b k v L j = ∑ i : Fin n, ((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ) *
      ((derVec b k L i j : ℤ) : ℂ) := by
  -- `ellM j = lamP j − (L_{jk}/b_k)·2^{-v}·Λ` and `derVec b k L i j = b_k L_{ji} − b_i L_{jk}`,
  -- so the right-hand side equals `2^{-v}∑_i L_{ji} log α_i − (L_{jk}/b_k)2^{-v}∑_i b_i log α_i`.
  simp only [ellM, lamP, lam, derVec]
  have hB : (b k : ℂ) ≠ 0 := by exact_mod_cast hbk
  have key : ∀ i : Fin n,
      ((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ) * ((b k * L j i - b i * L j k : ℤ) : ℂ)
      = ((2 : ℂ) ^ v)⁻¹ * (((L j i : ℂ) * Complex.log (φ (α i)))
          - ((b i : ℂ) * Complex.log (φ (α i))) * ((L j k : ℂ) / (b k : ℂ))) := by
    intro i; push_cast; field_simp; try ring
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  -- distribute `2^{-v}` over the difference and pull the constants out of the sums
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  field_simp
  try ring

open MvPolynomial

noncomputable section

variable {r : ℕ}

/-- `ℂ[Y₀,…,Y_r]`. -/
abbrev Acy (r : ℕ) := MvPolynomial (Fin (r + 1)) ℂ

/-! ### Multiplication and the elementary operators -/

/-- Multiplication by `p`, as a `ℂ`-linear endomorphism of `ℂ[Y₀,…,Y_r]`. -/
def mulEnd (p : Acy r) : Module.End ℂ (Acy r) := p • 1

@[simp] lemma mulEnd_apply (p Q : Acy r) : mulEnd p Q = p * Q := by
  simp [mulEnd, smul_eq_mul]

lemma mulEnd_add (p q : Acy r) : mulEnd (p + q) = mulEnd p + mulEnd q := by
  apply LinearMap.ext
  intro Q
  rw [mulEnd_apply, LinearMap.add_apply, mulEnd_apply, mulEnd_apply, add_mul]

lemma mulEnd_mul (p q : Acy r) : mulEnd (p * q) = mulEnd p * mulEnd q := by
  apply LinearMap.ext
  intro Q
  rw [mulEnd_apply, Module.End.mul_apply, mulEnd_apply, mulEnd_apply, mul_assoc]

lemma mulEnd_smul (s : ℂ) (p : Acy r) : mulEnd (s • p) = s • mulEnd p := by
  apply LinearMap.ext
  intro Q
  rw [mulEnd_apply, LinearMap.smul_apply, mulEnd_apply, smul_mul_assoc]

lemma mulEnd_sum {ι : Type*} (s : Finset ι) (f : ι → Acy r) :
    mulEnd (∑ i ∈ s, f i) = ∑ i ∈ s, mulEnd (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mulEnd]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulEnd_add, ih]

/-- `∂/∂Y₀` as an endomorphism. -/
def d0 : Module.End ℂ (Acy r) := (MvPolynomial.pderiv (0 : Fin (r + 1))).toLinearMap

lemma d0_apply (Q : Acy r) : d0 Q = MvPolynomial.pderiv 0 Q := rfl

/-- The Euler derivation `Σ_j c_j Y_{j+1} ∂_{j+1}`. -/
def eulerD (c : Fin r → ℂ) : Derivation ℂ (Acy r) (Acy r) :=
  ∑ j : Fin r, (MvPolynomial.C (c j) * MvPolynomial.X j.succ) • MvPolynomial.pderiv j.succ

/-- `eulerD` as an endomorphism. -/
def eulerEnd (c : Fin r → ℂ) : Module.End ℂ (Acy r) := (eulerD c).toLinearMap

/-! ### Rewriting lemmas for sums of derivations / endomorphisms -/

lemma Derivation_sum_apply {ι : Type*} (s : Finset ι)
    (D : ι → Derivation ℂ (Acy r) (Acy r)) (Q : Acy r) :
    (∑ i ∈ s, D i) Q = ∑ i ∈ s, D i Q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

lemma End_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Module.End ℂ (Acy r)) (Q : Acy r) :
    (∑ i ∈ s, f i) Q = ∑ i ∈ s, f i Q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ih]

/-! ### The operators on generators and in expanded form -/

lemma eulerD_X_zero (c : Fin r → ℂ) : eulerD c (MvPolynomial.X (0 : Fin (r + 1))) = 0 := by
  rw [eulerD, Derivation_sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.smul_apply, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm, smul_zero]

lemma eulerD_X_succ (c : Fin r → ℂ) (j : Fin r) :
    eulerD c (MvPolynomial.X j.succ) = MvPolynomial.C (c j) * MvPolynomial.X j.succ := by
  rw [eulerD, Derivation_sum_apply, Finset.sum_eq_single j]
  · simp [Derivation.smul_apply]
  · intro m _ hm
    have hne : j.succ ≠ m.succ := fun h => hm (Fin.succ_inj.mp h).symm
    have hz : (MvPolynomial.pderiv m.succ (MvPolynomial.X j.succ) : Acy r) = 0 :=
      MvPolynomial.pderiv_X_of_ne hne
    rw [Derivation.smul_apply, hz, smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma eulerEnd_apply (c : Fin r → ℂ) (Q : Acy r) :
    eulerEnd c Q =
      ∑ j : Fin r, MvPolynomial.C (c j) * MvPolynomial.X j.succ * MvPolynomial.pderiv j.succ Q := by
  show (eulerD c) Q = _
  rw [eulerD, Derivation_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.smul_apply]
  rfl

lemma eulerEnd_expand (c : Fin r → ℂ) :
    eulerEnd c = ∑ j : Fin r,
      mulEnd (MvPolynomial.C (c j) * MvPolynomial.X j.succ) *
        (MvPolynomial.pderiv j.succ).toLinearMap := by
  apply LinearMap.ext
  intro Q
  rw [eulerEnd_apply, End_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, mulEnd_apply]
  rfl

/-- The chain-rule operator `D_ℓ = ∂₀ + Σ_j ℓ_j Y_{j+1} ∂_{j+1}` of `iteratedDeriv_fAt`. -/
def idfEnd (ℓ : Fin r → ℂ) : Module.End ℂ (Acy r) := d0 + eulerEnd ℓ

lemma idfEnd_apply (ℓ : Fin r → ℂ) (Q : Acy r) :
    idfEnd ℓ Q = MvPolynomial.pderiv 0 Q +
      ∑ j : Fin r, MvPolynomial.C (ℓ j) * MvPolynomial.X j.succ * MvPolynomial.pderiv j.succ Q := by
  rw [idfEnd, LinearMap.add_apply, d0_apply, eulerEnd_apply]

/-- `fAt` is `ℂ`-linear in the polynomial. -/
lemma fAt_smul (ℓ : Fin r → ℂ) (c : ℂ) (Q : Acy r) (z : ℂ) :
    fAt ℓ (c • Q) z = c * fAt ℓ Q z := by
  show MvPolynomial.eval (ptC ℓ z) (c • Q) = c * MvPolynomial.eval (ptC ℓ z) Q
  rw [show c • Q = MvPolynomial.C c * Q from by
        rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]]
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]

/-- `fAt` is additive in the polynomial. -/
lemma fAt_add (ℓ : Fin r → ℂ) (Q Q' : Acy r) (z : ℂ) :
    fAt ℓ (Q + Q') z = fAt ℓ Q z + fAt ℓ Q' z :=
  map_add (MvPolynomial.eval (ptC ℓ z)) Q Q'

/-- `fAt` of a sum is the sum of the `fAt`s. -/
lemma fAt_sum {ι : Type*} (ℓ : Fin r → ℂ) (s : Finset ι) (g : ι → Acy r) (z : ℂ) :
    fAt ℓ (∑ i ∈ s, g i) z = ∑ i ∈ s, fAt ℓ (g i) z :=
  map_sum (MvPolynomial.eval (ptC ℓ z)) g s

/-- The chain rule of BW §17: `(d/dz)^m P(z, e^{zℓ}) = (D_ℓ^m P)(z, e^{zℓ})`. -/
lemma iteratedDeriv_acf (ℓ : Fin r → ℂ) (P : Acy r) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fAt ℓ P) z = fAt ℓ (((idfEnd ℓ) ^ m) P) z := by
  rw [iteratedDeriv_fAt]
  have hfun : (fun Q : Acy r => MvPolynomial.pderiv 0 Q +
        ∑ i : Fin r, MvPolynomial.C (ℓ i) * MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ Q)
      = ⇑(idfEnd ℓ) := by
    funext Q; rw [idfEnd_apply]
  rw [hfun, ← Module.End.coe_pow]

/-! ### Commutation of the operators -/

/-- Derivations that commute on the generators commute everywhere. -/
lemma Derivation.commute_of_commute_X {D E : Derivation ℂ (Acy r) (Acy r)}
    (h : ∀ i : Fin (r + 1), D (E (MvPolynomial.X i)) = E (D (MvPolynomial.X i))) :
    ∀ Q : Acy r, D (E Q) = E (D Q) := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
      have hD : ∀ a b : Acy r, D (a * b) = a * D b + b * D a := fun a b => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hE : ∀ a b : Acy r, E (a * b) = a * E b + b * E a := fun a b => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      simp only [hE, hD, map_add]
      rw [h i, hp]
      ring

lemma commute_deriv {D E : Derivation ℂ (Acy r) (Acy r)}
    (h : ∀ i : Fin (r + 1), D (E (MvPolynomial.X i)) = E (D (MvPolynomial.X i))) :
    Commute (D.toLinearMap) (E.toLinearMap) := by
  rw [Commute]
  apply LinearMap.ext
  intro Q
  rw [Module.End.mul_apply, Module.End.mul_apply]
  exact Derivation.commute_of_commute_X h Q

lemma commute_pderiv (i j : Fin (r + 1)) :
    Commute ((MvPolynomial.pderiv i : Derivation ℂ (Acy r) (Acy r)).toLinearMap)
      ((MvPolynomial.pderiv j : Derivation ℂ (Acy r) (Acy r)).toLinearMap) := by
  refine commute_deriv fun k => ?_
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne k j with rfl | hkj
    · simp
    · rw [MvPolynomial.pderiv_X_of_ne hkj]
      simp
  · rcases eq_or_ne k j with rfl | hkj
    · rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hki]
      simp
    · rw [MvPolynomial.pderiv_X_of_ne hkj, MvPolynomial.pderiv_X_of_ne hki]
      simp

lemma commute_d0_euler (c : Fin r → ℂ) : Commute d0 (eulerEnd c) := by
  show Commute ((MvPolynomial.pderiv (0 : Fin (r + 1)) : Derivation ℂ (Acy r) (Acy r)).toLinearMap)
    ((eulerD c).toLinearMap)
  refine commute_deriv fun k => ?_
  induction k using Fin.cases with
  | zero => simp [eulerD_X_zero]
  | succ m =>
      rw [eulerD_X_succ, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero m)]
      simp

/-- `D (C a * f) = C a * D f`. -/
lemma Derivation.map_C_mul {D : Derivation ℂ (Acy r) (Acy r)} (a : ℂ) (f : Acy r) :
    D (MvPolynomial.C a * f) = MvPolynomial.C a * D f := by
  rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero]
  rfl

lemma commute_euler (c c' : Fin r → ℂ) : Commute (eulerEnd c) (eulerEnd c') := by
  show Commute ((eulerD c).toLinearMap) ((eulerD c').toLinearMap)
  refine commute_deriv fun k => ?_
  induction k using Fin.cases with
  | zero => simp [eulerD_X_zero]
  | succ m =>
      rw [eulerD_X_succ, eulerD_X_succ, Derivation.map_C_mul, Derivation.map_C_mul,
        eulerD_X_succ, eulerD_X_succ]
      ring

/-! ### The family `(∂₀, E_1, …, E_n)` -/

/-- The operator family `(∂₀, E_1, …, E_n)`, with `E_i` the Euler operator with coefficients `c i`. -/
def Afam {n : ℕ} (c : Fin n → Fin r → ℚ) : Fin (n + 1) → Module.End ℂ (Acy r) :=
  Fin.cases d0 (fun i : Fin n => eulerEnd (fun j : Fin r => (c i j : ℂ)))

lemma Afam_zero {n : ℕ} (c : Fin n → Fin r → ℚ) : Afam (r := r) c 0 = d0 := by
  rw [Afam, Fin.cases_zero]

lemma Afam_succ {n : ℕ} (c : Fin n → Fin r → ℚ) (i : Fin n) :
    Afam (r := r) c i.succ = eulerEnd (fun j : Fin r => (c i j : ℂ)) := by
  rw [Afam, Fin.cases_succ]

/-- The coefficient family `(1, a_1, …, a_n)`. -/
def bfam {n : ℕ} (a : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.cases 1 a

lemma bfam_zero {n : ℕ} (a : Fin n → ℂ) : bfam a 0 = 1 := by
  rw [bfam, Fin.cases_zero]

lemma bfam_succ {n : ℕ} (a : Fin n → ℂ) (i : Fin n) : bfam a i.succ = a i := by
  rw [bfam, Fin.cases_succ]

lemma commute_Afam {n : ℕ} (c : Fin n → Fin r → ℚ) :
    ∀ i j : Fin (n + 1), Commute (Afam (r := r) c i) (Afam (r := r) c j) := by
  intro i j
  induction i using Fin.cases with
  | zero =>
      rw [Afam_zero]
      induction j using Fin.cases with
      | zero => exact Commute.refl _
      | succ m => rw [Afam_succ]; exact commute_d0_euler _
  | succ i' =>
      rw [Afam_succ]
      induction j using Fin.cases with
      | zero => rw [Afam_zero]; exact (commute_d0_euler _).symm
      | succ m => rw [Afam_succ]; exact commute_euler _ _

/-! ### Products over `List.finRange` -/

/-- The (ordered) product `f 0 * f 1 * ⋯ * f (q-1)`. -/
def prodEnd {q : ℕ} (f : Fin q → Module.End ℂ (Acy r)) : Module.End ℂ (Acy r) :=
  ((List.finRange q).map f).prod

lemma list_prod_apply {α : Type*} (l : List α) (f : α → Module.End ℂ (Acy r)) (P : Acy r) :
    ((l.map f).prod) P = l.foldr (fun a Q => f a Q) P := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.foldr_cons, Module.End.mul_apply, ih]

/-- `Finset.noncommProd` over `univ : Finset (Fin q)` is the product over `List.finRange q`. -/
lemma noncommProd_univ_eq {M : Type*} [Monoid M] {q : ℕ} (g : Fin q → M)
    (comm : (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)).Pairwise
      (fun x y => Commute (g x) (g y))) :
    Finset.univ.noncommProd g comm = ((List.finRange q).map g).prod := by
  calc Finset.univ.noncommProd g comm
      = (List.finRange q).toFinset.noncommProd g _ :=
        Finset.noncommProd_congr (List.toFinset_finRange q).symm (fun x _ => rfl) comm
    _ = ((List.finRange q).map g).prod :=
        Finset.noncommProd_toFinset (List.finRange q) g _ (List.nodup_finRange q)

/-- `∏ i, f i` over `Fin q` is the ordered product over `List.finRange q`. -/
lemma prod_finRange_eq {M : Type*} [CommMonoid M] {q : ℕ} (f : Fin q → M) :
    ((List.finRange q).map f).prod = ∏ i, f i := by
  rw [← List.prod_toFinset f (List.nodup_finRange q), List.toFinset_finRange]

/-! ### `applyDer` as a product of the operators -/

lemma eulerEnd_apply_eulerDer {n : ℕ} (c : Fin n → Fin r → ℚ) (i : Fin n) (Q : Acy r) :
    eulerEnd (fun j : Fin r => (c i j : ℂ)) Q = eulerDer (c i) Q := by
  rw [eulerEnd_apply]
  rfl

lemma foldr_Afam {n : ℕ} (c : Fin n → Fin r → ℚ) (k : Fin (n + 1) → ℕ) (l : List (Fin n)) :
    ∀ Q : Acy r,
      l.foldr (fun i Q => ((Afam (r := r) c i.succ) ^ (k i.succ)) Q) Q
        = l.foldr (fun i Q => ((eulerDer (c i)) ^[k i.succ]) Q) Q := by
  induction l with
  | nil => intro Q; rfl
  | cons a l ih =>
      intro Q
      rw [List.foldr_cons, List.foldr_cons, ih]
      have hfun : (⇑(eulerEnd (fun j : Fin r => (c a j : ℂ))) : Acy r → Acy r) = eulerDer (c a) :=
        funext (eulerEnd_apply_eulerDer c a)
      rw [Afam_succ, Module.End.coe_pow, hfun]

lemma prodEnd_Afam_apply {n : ℕ} (c : Fin n → Fin r → ℚ) (k : Fin (n + 1) → ℕ) (P : Acy r) :
    ((List.finRange (n + 1)).map (fun j => (Afam (r := r) c j) ^ (k j))).prod P
      = applyDer (fun i j => c i j) (k 0) (Fin.tail k) P := by
  change prodEnd (fun j : Fin (n + 1) => (Afam (r := r) c j) ^ (k j)) P = _
  have hd0 : ⇑(d0 : Module.End ℂ (Acy r)) = ⇑(MvPolynomial.pderiv (0 : Fin (r + 1))) :=
    funext d0_apply
  simp only [applyDer, Fin.tail]
  rw [prodEnd, List.finRange_succ, List.map_cons, List.prod_cons, Module.End.mul_apply,
    list_prod_apply, List.foldr_map, Afam_zero, foldr_Afam, Module.End.coe_pow, hd0]

/-! ### `D = ∂₀ + Σ_i a_i E_i` -/

lemma sum_smul_C_mul {n : ℕ} (a : Fin n → ℂ) (d : Fin n → ℂ) (j : Fin r) :
    (∑ i : Fin n, a i • (MvPolynomial.C (d i) * MvPolynomial.X j.succ))
      = MvPolynomial.C (∑ i, a i * d i) * MvPolynomial.X j.succ := by
  trans ∑ i : Fin n, (a i • MvPolynomial.C (d i)) * MvPolynomial.X j.succ
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (smul_mul_assoc (a i) (MvPolynomial.C (d i)) (MvPolynomial.X j.succ)).symm
  · rw [← Finset.sum_mul]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, ← MvPolynomial.C_mul]

lemma idfEnd_eq_sum {n : ℕ} (a : Fin n → ℂ) (c : Fin n → Fin r → ℂ) (ℓ : Fin r → ℂ)
    (h : ∀ j, ℓ j = ∑ i, a i * c i j) :
    idfEnd ℓ = d0 + ∑ i : Fin n, a i • eulerEnd (c i) := by
  have hℓ : ℓ = fun j => ∑ i, a i * c i j := funext h
  rw [hℓ, idfEnd]
  congr 1
  rw [eulerEnd_expand (fun j => ∑ i, a i * c i j)]
  have h2 : ∀ i : Fin n, a i • eulerEnd (c i) =
      ∑ j : Fin r, mulEnd (a i • (MvPolynomial.C (c i j) * MvPolynomial.X j.succ)) *
        (MvPolynomial.pderiv j.succ).toLinearMap := by
    intro i
    rw [eulerEnd_expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_mul_assoc, mulEnd_smul]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mulEnd_sum, sum_smul_C_mul]

/-! ### The multinomial expansion (scalar-free form) -/

lemma natCast_eq_smul_one {R M : Type*} [CommSemiring R] [Semiring M] [Algebra R M] (n : ℕ) :
    (n : M) = (n : R) • (1 : M) := by
  rw [Algebra.smul_def, mul_one, map_natCast]

lemma list_prod_smul {R M : Type*} [CommSemiring R] [Semiring M] [Algebra R M] {α : Type*}
    (l : List α) (c : α → R) (g : α → M) :
    (l.map (fun i => c i • g i)).prod = (l.map c).prod • (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The multinomial theorem in the shape needed for BW §17. -/
theorem op_multinomial {R M : Type*} [Field R] [CharZero R] [Semiring M] [Algebra R M]
    {q : ℕ} (A : Fin q → M) (m : ℕ) (hcomm : ∀ i j, Commute (A i) (A j)) :
    ((m.factorial : R)⁻¹) • (∑ i : Fin q, A i) ^ m =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin q)) m,
        ((∏ i, ((k i).factorial : R))⁻¹) •
          ((List.finRange q).map (fun i => (A i) ^ (k i))).prod := by
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute (Finset.univ : Finset (Fin q)) A
    (fun i _ j _ _ => hcomm i j) m, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hksum, -⟩ := Finset.mem_piAntidiag.mp hk
  rw [show (↑(Nat.multinomial (Finset.univ : Finset (Fin q)) k) : M)
        = (↑(Nat.multinomial (Finset.univ : Finset (Fin q)) k) : R) • (1 : M)
      from natCast_eq_smul_one _]
  rw [smul_mul_assoc, one_mul, noncommProd_univ_eq, smul_smul]
  congr 1
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin q)) k
  rw [hksum] at hspec
  have hM : (∏ i, ((k i).factorial : R)) *
      (Nat.multinomial (Finset.univ : Finset (Fin q)) k : R) = (m.factorial : R) := by
    exact_mod_cast hspec
  have hA : (∏ i : Fin q, ((k i).factorial : R)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  have hm : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 : (∏ i : Fin q, ((k i).factorial : R)) *
      ((m.factorial : R)⁻¹ * (Nat.multinomial (Finset.univ : Finset (Fin q)) k : R)) = 1 := by
    rw [← mul_assoc, mul_comm (∏ i : Fin q, ((k i).factorial : R)) ((m.factorial : R)⁻¹),
      mul_assoc, hM, inv_mul_cancel₀ hm]
  exact mul_left_cancel₀ hA (h1.trans (mul_inv_cancel₀ hA).symm)

/-! ### Reindexing the multinomial sum -/

/-- The sum over `piAntidiag (univ : Finset (Fin (n+1))) m` is the same as the sum over
`(a, t) : Fin (m+1) × (Fin n → Fin (m+1))` with `a + Σ_i t_i = m`, via `Fin.cases`. -/
theorem piAntidiag_sum_fin {M : Type*} [AddCommMonoid M] (m n : ℕ)
    (F : (Fin (n + 1) → ℕ) → M) :
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) m, F k =
      ∑ at' ∈ (Finset.univ.filter (fun at' : Fin (m + 1) × (Fin n → Fin (m + 1)) =>
          (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) = m)),
        F (fun j => Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) j) := by
  classical
  refine Finset.sum_bij'
    (fun (g : Fin (n + 1) → ℕ) hg =>
      (⟨g 0, Nat.lt_succ_of_le (by
          calc g 0 ≤ ∑ j : Fin (n + 1), g j :=
                Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ 0)
            _ = m := (Finset.mem_piAntidiag.mp hg).1)⟩,
       fun i => ⟨g i.succ, Nat.lt_succ_of_le (by
          calc g i.succ ≤ ∑ j : Fin (n + 1), g j :=
                Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i.succ)
            _ = m := (Finset.mem_piAntidiag.mp hg).1)⟩))
    (fun (at' : Fin (m + 1) × (Fin n → Fin (m + 1))) _ =>
      fun j => Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) j)
    ?_ ?_ ?_ ?_ ?_
  · -- `i` lands in the filtered set
    intro g hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show g 0 + ∑ i : Fin n, g i.succ = m
    rw [← Fin.sum_univ_succ]
    exact (Finset.mem_piAntidiag.mp hg).1
  · -- `j` lands in `piAntidiag`
    intro at' hat'
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    exact (Finset.mem_filter.mp hat').2
  · -- `j ∘ i = id`
    intro g hg
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · -- `i ∘ j = id`
    intro at' hat'
    apply Prod.ext
    · apply Fin.ext
      show (Fin.cases (↑at'.1) (fun i => ↑(at'.2 i)) 0 : ℕ) = ↑at'.1
      exact Fin.cases_zero
    · funext i
      apply Fin.ext
      show (Fin.cases (↑at'.1) (fun i => ↑(at'.2 i)) i.succ : ℕ) = ↑(at'.2 i)
      exact Fin.cases_succ i
  · -- the two functions agree
    intro g hg
    congr 1
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ i => rfl

end

end Work.BW.TC

namespace Work.BW

open Work.BW.TC

/-- BW (1993) p. 48, first display: the multinomial expansion of the `m`-th Taylor coefficient of
`f` along the curve: `taylorC (acf … t0 t) m z` is the sum over all pairs `(a, t') : ℕ × (Fin n → ℕ)`
with `a + Σᵢ t'_i = m` of `(1/a!)∏ᵢ(a_i^{t'_i}/t'_i!)·fAt (ellM …) (∂₀^a ∏ᵢ (∂*_i)^{t'_i}
Q^{(J)}(·;t0,t)) z`, where `a_i = 2^{-v} log φ(α_i)/b_k` are the coefficients of
`ellM_eq_sum_derVec` and `∂*_i = eulerDer (derVec b k L i ·)`.  Identical statement to
`Submission.Work.BW.taylorC_acf_expand`, restated so that the module does **not** import
`Submission.Work.BW.taylorC_aux`: that module and `Submission.Work.BW.est21_l_vanish_n` both declare
`Work.BW.fAt_sum`, so a module importing both fails to build, and the live `est21_l` assembly needs
the estimate `est21_dpoly_diff_bound`, whose closure contains `est21_l_vanish_n`.  Port
`taylorC_acf_expand.lean` verbatim, inlining under fresh names exactly the `taylorC_aux` results it
uses (`fAt_sum`, `fAt_smul`, `iteratedDeriv_acf`, `idfEnd_eq_sum`, `Afam`, `bfam`,
`prodEnd_Afam_apply`, `op_multinomial`, `piAntdiag_sum_fin`); the module must import `DefsAC` only.

-/
theorem taylorC_acf_expand_clean {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ} {α : Fin n → K}
    {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ} {α' : Fin r → K}
    {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (m : ℕ)
    (z : ℂ) :
    taylorC (acf φ α b k L ι v σ p J μ t0 t) m z =
      ∑ at' ∈ (Finset.univ.filter
          (fun at' : Fin (m + 1) × (Fin n → Fin (m + 1)) =>
            (at'.1 : ℕ) + ∑ i, (at'.2 i : ℕ) = m)),
        ((((at'.1 : ℕ).factorial : ℂ))⁻¹ *
          ∏ i, (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (at'.2 i : ℕ) /
            (((at'.2 i : ℕ).factorial : ℂ))) *
        fAt (ellM φ α b k v L)
          (applyDer (fun i j => (derVec b k L i j : ℚ)) (at'.1 : ℕ) (fun i => (at'.2 i : ℕ))
            (QJ φ b k L ι v σ p J μ t0 t)) z:= by
  classical
  set ℓ : Fin r → ℂ := ellM φ α b k v L with hℓ
  set P : Acy r := QJ φ b k L ι v σ p J μ t0 t with hP
  set a : Fin n → ℂ := fun i => ((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ) with ha
  set cc : Fin n → Fin r → ℚ := fun i j => derVec b k L i j with hcc
  have ha' : ∀ i : Fin n, a i = ((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ) := fun i => rfl
  have hcc' : ∀ (i : Fin n) (j : Fin r), cc i j = (derVec b k L i j : ℚ) := fun i j => rfl
  have hbk : b k ≠ 0 := H.hst.2.2.2.2.1
  have hellM : ∀ j : Fin r, ℓ j = ∑ i : Fin n, a i * (cc i j : ℂ) := by
    intro j
    show (ellM φ α b k v L) j = ∑ i : Fin n,
      ((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ) * ((derVec b k L i j : ℚ) : ℂ)
    rw [ellM_eq_sum_derVec φ α b k v L hbk j]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hD : idfEnd ℓ = ∑ j : Fin (n + 1), bfam a j • Afam cc j := by
    rw [Fin.sum_univ_succ, bfam_zero, Afam_zero, one_smul]
    rw [show (∑ i : Fin n, bfam a i.succ • Afam cc i.succ)
        = ∑ i : Fin n, a i • eulerEnd (fun j : Fin r => (cc i j : ℂ)) from
      Finset.sum_congr rfl fun i _ => by rw [bfam_succ, Afam_succ]]
    exact idfEnd_eq_sum a (fun i j => (cc i j : ℂ)) ℓ hellM
  have hmult := op_multinomial (R := ℂ) (fun j : Fin (n + 1) => bfam a j • Afam cc j) m
    (fun i j => ((commute_Afam cc i j).smul_left (bfam a i : ℂ)).smul_right (bfam a j : ℂ))
  have hprod : ∀ k : Fin (n + 1) → ℕ,
      ((List.finRange (n + 1)).map (fun j => (bfam a j • Afam cc j) ^ (k j))).prod
        = (∏ j : Fin (n + 1), (bfam a j) ^ (k j)) •
          ((List.finRange (n + 1)).map (fun j => (Afam cc j) ^ (k j))).prod := by
    intro k
    have h1 : ∀ j : Fin (n + 1), (bfam a j • Afam cc j) ^ (k j)
        = (bfam a j) ^ (k j) • (Afam cc j) ^ (k j) := by
      intro j
      rw [Algebra.smul_def,
        Commute.mul_pow (Algebra.commute_algebraMap_left (bfam a j) (Afam cc j)),
        ← map_pow, ← Algebra.smul_def]
    have h2 : ((List.finRange (n + 1)).map (fun j => (bfam a j • Afam cc j) ^ (k j))).prod
        = ((List.finRange (n + 1)).map
            (fun j => (bfam a j) ^ (k j) • (Afam cc j) ^ (k j))).prod := by
      simp only [h1]
    rw [h2, list_prod_smul, prod_finRange_eq]
  have hstep1 : taylorC (acf φ α b k L ι v σ p J μ t0 t) m z
      = fAt ℓ ((((m.factorial : ℂ))⁻¹) • (((idfEnd ℓ) ^ m) P)) z := by
    show iteratedDeriv m (fAt ℓ P) z / ((m.factorial : ℂ)) = _
    rw [iteratedDeriv_acf, fAt_smul, div_eq_mul_inv, mul_comm]
  have key : fAt ℓ ((((m.factorial : ℂ))⁻¹) • (((idfEnd ℓ) ^ m) P)) z
      = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) m,
          (((∏ j, ((k j).factorial : ℂ))⁻¹) * ∏ j, (bfam a j) ^ (k j)) *
            fAt ℓ (applyDer (fun i j => cc i j) (k 0) (Fin.tail k) P) z := by
    rw [← LinearMap.smul_apply, hD, hmult, End_sum_apply]
    simp only [LinearMap.smul_apply]
    rw [fAt_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fAt_smul, hprod k, LinearMap.smul_apply, fAt_smul, prodEnd_Afam_apply]
    ring
  rw [hstep1, key]
  rw [piAntidiag_sum_fin m n]
  refine Finset.sum_congr rfl fun at' hat' => ?_
  have hcoef : (∏ j : Fin (n + 1),
        ((((Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) :
            Fin (n + 1) → ℕ) j)).factorial : ℂ))
      = (((at'.1 : ℕ).factorial : ℂ)) * ∏ i : Fin n, (((at'.2 i : ℕ)).factorial : ℂ) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
  have hbf : (∏ j : Fin (n + 1),
        (bfam a j) ^ (((Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) :
            Fin (n + 1) → ℕ) j)))
      = ∏ i : Fin n,
          (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α i)) / (b k : ℂ)) ^ (at'.2 i : ℕ) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, bfam_zero, bfam_succ, one_pow, one_mul, ha']
  have hop : applyDer (fun i j => cc i j)
        ((Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) : Fin (n + 1) → ℕ) 0)
        (Fin.tail (Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) : Fin (n + 1) → ℕ)) P
      = applyDer (fun i j => (derVec b k L i j : ℚ)) (at'.1 : ℕ) (fun i => (at'.2 i : ℕ))
          (QJ φ b k L ι v σ p J μ t0 t) := by
    have htail : Fin.tail (fun i : Fin (n + 1) =>
          (Fin.cases (at'.1 : ℕ) (fun i => (at'.2 i : ℕ)) i : ℕ))
        = fun i : Fin n => (at'.2 i : ℕ) := by
      funext i
      simp only [Fin.tail, Fin.cases_succ]
    simp only [Fin.cases_zero, htail, hcc', hP]
  rw [hcoef, hbf, hop, hℓ]
  rw [Finset.prod_div_distrib, div_eq_mul_inv, mul_inv_rev]
  ring

end Work.BW

end
