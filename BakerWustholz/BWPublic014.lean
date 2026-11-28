/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic013
public import BakerWustholz.Compat014
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.NoetherNormalization
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.rayDeg_additive -/
section


/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `rayDeg_additive`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

open MvPolynomial

/-! ### Auxiliary lemmas towards `rayDeg_additive` -/

variable {N : ℕ}

theorem castF_nsmul {N : ℕ} (k : ℕ) (x : Fin (N + 1) →₀ ℕ) :
    castF (k • x) = k • castF x := by
  ext i; simp [castF_apply]

theorem castF_single {N : ℕ} (i : Fin (N + 1)) (k : ℕ) :
    castF (Finsupp.single i k) = Finsupp.single i (k : ℤ) := by
  ext j
  by_cases h : i = j
  · subst h; simp [castF_apply]
  · rw [castF_apply, Finsupp.single_eq_of_ne (Ne.symm h)]
    simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The weight of a monomial in the `ℕ^{N+1}`-grading is the cast of its weight in the
`ℤ^{N+1}`-grading. -/
theorem weight_mdeg_eq (N : ℕ) (s : Fin (N + 1) × Fin 2 →₀ ℕ) :
    castF (Finsupp.weight (mdeg N) s) = Finsupp.weight (wZ N) s := by
  induction s using Finsupp.induction with
  | zero => simp [castF_zero]
  | single_add a b f haf hb ih =>
      have h1 : Finsupp.weight (mdeg N) (Finsupp.single a b + f)
          = b • mdeg N a + Finsupp.weight (mdeg N) f := by
        rw [map_add, Finsupp.weight_single]
      have h2 : Finsupp.weight (wZ N) (Finsupp.single a b + f)
          = b • wZ N a + Finsupp.weight (wZ N) f := by
        rw [map_add, Finsupp.weight_single]
      rw [h1, h2, castF_add, castF_nsmul, ih]
      congr 1
      simp [mdeg, wZ, castF_single]

/-- The ray Hilbert function is the Hilbert function of the multigraded quotient. -/
theorem rayHilb_eq_hilbIdeal (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) (t : ℕ) :
    rayHilb N D J t = hilbIdeal N J (castF (t • D)) := by
  rw [rayHilb, hilbIdeal, homPiece_eq_pieceZ]

/-- `cbeta 2 k = k + 1` for `k ≥ -1`. -/
theorem cbeta_two (k : ℤ) (hk : -1 ≤ k) : cbeta 2 k = (k : ℚ) + 1 := by
  rcases eq_or_lt_of_le hk with h | h
  · subst h
    rw [cbeta_of_neg (by norm_num : (-1 : ℤ) < 0)]
    norm_num
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
    subst hj
    rw [cbeta_pos (by norm_num : (0 : ℕ) < 2) (by omega : (0 : ℤ) ≤ (j : ℤ))]
    rw [Int.toNat_natCast j]
    have h1 : (j + 2 - 1) = j + 1 := by omega
    rw [h1, Nat.choose_one_right]
    push_cast
    ring

/-! ### The ray models -/

/-- The univariate polynomial `t ↦ ∑_v Q_v ∏_i (D_i t - (v_i - 1))`, i.e. the multivariate
"Hilbert polynomial" of `Q` evaluated at `t • D`. -/
noncomputable def rayModel (N : ℕ) (D : Fin (N + 1) →₀ ℕ)
    (Q : MvPolynomial (Fin (N + 1)) ℚ) : Polynomial ℚ :=
  ∑ v ∈ Q.support, Polynomial.C (Q.coeff v) *
    ∏ i, (Polynomial.C ((D i : ℚ)) * Polynomial.X - Polynomial.C ((v i : ℚ) - 1))

/-- The shifted ray model `t ↦ ∑_v Q_v ∏_i (D_i t - (E_i + v_i - 1))`. -/
noncomputable def rayModelS (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (E : Fin (N + 1) →₀ ℕ)
    (Q : MvPolynomial (Fin (N + 1)) ℚ) : Polynomial ℚ :=
  ∑ v ∈ Q.support, Polynomial.C (Q.coeff v) *
    ∏ i, (Polynomial.C ((D i : ℚ)) * Polynomial.X -
      Polynomial.C ((E i : ℚ) + (v i : ℚ) - 1))

theorem rayModel_eval (N : ℕ) (D : Fin (N + 1) →₀ ℕ)
    (Q : MvPolynomial (Fin (N + 1)) ℚ) (t : ℚ) :
    (rayModel N D Q).eval t = ∑ v ∈ Q.support,
      Q.coeff v * ∏ i, ((D i : ℚ) * t - ((v i : ℚ) - 1)) := by
  rw [rayModel, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C]

theorem rayModelS_eval (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (E : Fin (N + 1) →₀ ℕ)
    (Q : MvPolynomial (Fin (N + 1)) ℚ) (t : ℚ) :
    (rayModelS N D E Q).eval t = ∑ v ∈ Q.support,
      Q.coeff v * ∏ i, ((D i : ℚ) * t - ((E i : ℚ) + (v i : ℚ) - 1)) := by
  rw [rayModelS, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C]

/-- `kFun` with all multiplicities `2` is the model sum, as soon as the argument is large
enough coordinatewise. -/
theorem kFun_two_eq (N : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℚ) (u : Fin (N + 1) →₀ ℤ)
    (h : ∀ v ∈ Q.support, ∀ i, (v i : ℤ) ≤ u i + 1) :
    kFun N (fun _ => 2) Q u
      = ∑ v ∈ Q.support, Q.coeff v * ∏ i, (((u i : ℚ) - (v i : ℚ)) + 1) := by
  rw [kFun]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cbeta_two]
  · push_cast; ring
  · have := h v hv i
    omega




/-! ### Monotonicity of the graded piece dimension -/

/- `finrank_quotient_le_of_le` and `hilbIdeal_anti` live in `Submission.Work.BW.rayDegAux`. -/

/-! ### Step C2: the ray models evaluate the `kFun` along the ray -/

theorem kFun_two_ray (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (Q : MvPolynomial (Fin (N + 1)) ℚ) :
    ∀ᶠ t : ℕ in Filter.atTop,
      kFun N (fun _ => 2) Q (castF (t • D)) = (rayModel N D Q).eval (t : ℚ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ v ∈ Q.support, ∀ i, v i ≤ T := by
    refine ⟨Q.support.sup (fun (v : Fin (N + 1) →₀ ℕ) =>
      Finset.univ.sup (fun (i : Fin (N + 1)) => v i)), fun v hv i => ?_⟩
    exact le_trans (Finset.le_sup (Finset.mem_univ i))
      (Finset.le_sup (f := fun (v : Fin (N + 1) →₀ ℕ) =>
        Finset.univ.sup (fun (i : Fin (N + 1)) => v i)) hv)
  refine Filter.eventually_atTop.mpr ⟨T + 1, fun t ht => ?_⟩
  rw [kFun_two_eq]
  · rw [rayModel_eval]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (castF (t • D)) i = ((t * D i : ℕ) : ℤ) := by simp [castF_apply]
    rw [h1]
    push_cast
    ring
  · intro v hv i
    have hvT := hT v hv i
    have hDi : 1 ≤ D i := hD i
    have h1 : (castF (t • D)) i = ((t * D i : ℕ) : ℤ) := by simp [castF_apply]
    rw [h1]
    have : v i ≤ t * D i := by
      calc v i ≤ T := hvT
        _ ≤ t := by omega
        _ ≤ t * D i := by nlinarith
    omega

theorem kFun_two_rayS (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (E : Fin (N + 1) →₀ ℕ) (Q : MvPolynomial (Fin (N + 1)) ℚ) :
    ∀ᶠ t : ℕ in Filter.atTop,
      kFun N (fun _ => 2) Q (castF (t • D - E)) = (rayModelS N D E Q).eval (t : ℚ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ v ∈ Q.support, ∀ i, v i ≤ T := by
    refine ⟨Q.support.sup (fun (v : Fin (N + 1) →₀ ℕ) =>
      Finset.univ.sup (fun (i : Fin (N + 1)) => v i)), fun v hv i => ?_⟩
    exact le_trans (Finset.le_sup (Finset.mem_univ i))
      (Finset.le_sup (f := fun (v : Fin (N + 1) →₀ ℕ) =>
        Finset.univ.sup (fun (i : Fin (N + 1)) => v i)) hv)
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℕ, ∀ i, E i ≤ T2 :=
    ⟨Finset.univ.sup E, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  refine Filter.eventually_atTop.mpr ⟨T + T2 + 1, fun t ht => ?_⟩
  have hsub : ∀ i, (t • D - E) i = t * D i - E i := by
    intro i
    rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
  have hbig : ∀ i, E i ≤ t * D i := by
    intro i
    have hDi : 1 ≤ D i := hD i
    have h1 : T2 ≤ t := by
      have : T + T2 + 1 ≤ t := ht
      omega
    have h2 : E i ≤ T2 := hT2 i
    calc E i ≤ T2 := h2
      _ ≤ t := h1
      _ ≤ t * D i := by nlinarith
  rw [kFun_two_eq]
  · rw [rayModelS_eval]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (castF (t • D - E)) i = ((t * D i - E i : ℕ) : ℤ) := by
      simp only [castF_apply, hsub i]
    rw [h1, Nat.cast_sub (hbig i)]
    push_cast
    ring
  · intro v hv i
    have hvT := hT v hv i
    have h1 : (castF (t • D - E)) i = ((t * D i - E i : ℕ) : ℤ) := by
      simp only [castF_apply, hsub i]
    rw [h1]
    have h3 : T ≤ t := by
      have : T + T2 + 1 ≤ t := ht
      omega
    have h6 : v i ≤ t * D i - E i := by
      have h4 : v i ≤ T := hvT
      have h5 : E i ≤ T2 := hT2 i
      have ht' : T + T2 + 1 ≤ t := ht
      have htD : t ≤ t * D i := by
        have hDi : 1 ≤ D i := hD i
        nlinarith
      omega
    have h7 : (v i : ℤ) ≤ ((t * D i - E i : ℕ) : ℤ) := by exact_mod_cast h6
    linarith [h7]



/-! ### Uniqueness of eventual polynomials -/

theorem eq_of_eventually_eval_eq {p q : Polynomial ℚ}
    (h : ∀ᶠ t : ℕ in Filter.atTop, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have h0 : ∀ᶠ t : ℕ in Filter.atTop, (p - q).IsRoot (t : ℚ) := by
    filter_upwards [h] with t ht
    rw [Polynomial.IsRoot, Polynomial.eval_sub, ht, sub_self]
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.mp h0
  have hfin : {x : ℚ | (p - q).IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hsub
  have hinj : Function.Injective (fun t : ℕ => ((t + N₀ : ℕ) : ℚ)) := by
    intro a b hab
    have h1 : ((a : ℚ) + N₀) = ((b : ℚ) + N₀) := by
      have hh := hab
      push_cast at hh
      exact hh
    have h2 : (a : ℚ) = (b : ℚ) := by linarith
    exact_mod_cast h2
  have hinf : {x : ℚ | (p - q).IsRoot x}.Infinite :=
    (Set.infinite_range_of_injective hinj).mono
      (Set.range_subset_iff.mpr fun t => hN _ (by omega))
  exact hinf hfin

/-! ### The three inputs (interface) -/

/-- Hilbert–Serre input: graded pieces of a quotient by a multihomogeneous ideal are given by the
binomial kernel of a single polynomial. (Provided by `Submission.Work.BW.hilb_serre_poly`.) -/
def HilbSerreInput (N : ℕ) : Prop :=
  ∀ (J : Ideal (MR N)), MultiHom N J →
    ∃ Q : MvPolynomial (Fin (N + 1)) ℚ, ∀ u : Fin (N + 1) →₀ ℤ,
      (hilbIdeal N J u : ℚ) = kFun N (fun _ => 2) Q u

/-- Prime series input. (Provided by `Submission.Work.BW.exists_graded_prime_series`.) -/
def PrimeSeriesInput (N : ℕ) : Prop :=
  ∀ (I : Ideal (MR N)), MultiHom N I →
    ∃ (k : ℕ) (P : Fin k → Ideal (MR N)) (E : Fin k → (Fin (N + 1) →₀ ℕ)),
      (∀ j, (P j).IsPrime) ∧ (∀ j, MultiHom N (P j)) ∧ (∀ j, I ≤ P j) ∧
      (∀ u : Fin (N + 1) →₀ ℤ,
        hilbIdeal N I u = ∑ j, hilbIdeal N (P j) (u - castF (E j))) ∧
      (∀ q ∈ I.minimalPrimes,
        (Finset.univ.filter (fun j : Fin k => P j = q)).card = (primLen I q).toNat)

/-- Eventual monotonicity of the ray function of a multihomogeneous prime `p` along the ray
`t • D` (`D ≥ 1`); supplied by `Submission.Work.BW.hilbIdeal_prime_ray_mono`. -/
def RayMonoAt (N : ℕ) (p : Ideal (MR N)) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) : Prop :=
  ∀ (E F : Fin (N + 1) →₀ ℕ), ∀ᶠ t : ℕ in Filter.atTop,
    hilbIdeal N p (castF (t • D) - castF E) ≤
      hilbIdeal N p (castF (t • D) - castF E + castF F)

section Main

variable {N : ℕ} (hs : HilbSerreInput N)

/-- The Hilbert–Serre polynomial of a multihomogeneous ideal. -/
noncomputable def hsPoly (J : Ideal (MR N)) (hJ : MultiHom N J) : MvPolynomial (Fin (N + 1)) ℚ :=
  Classical.choose (hs J hJ)

theorem hsPoly_spec (J : Ideal (MR N)) (hJ : MultiHom N J) (u : Fin (N + 1) →₀ ℤ) :
    (hilbIdeal N J u : ℚ) = kFun N (fun _ => 2) (hsPoly hs J hJ) u :=
  Classical.choose_spec (hs J hJ) u

theorem rayHilb_eventually_model (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (J : Ideal (MR N)) (hJ : MultiHom N J) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (rayHilb N D J t : ℚ) = (rayModel N D (hsPoly hs J hJ)).eval (t : ℚ) := by
  filter_upwards [kFun_two_ray N D hD (hsPoly hs J hJ)] with t ht
  rw [rayHilb_eq_hilbIdeal, hsPoly_spec hs J hJ (castF (t • D)), ht]

theorem rayPoly_eq_model (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (J : Ideal (MR N)) (hJ : MultiHom N J) :
    rayPoly N D J = rayModel N D (hsPoly hs J hJ) := by
  have h := rayHilb_eventually_model hs D hD J hJ
  have hex : ∃ q, IsRayPoly N D J q := ⟨_, h⟩
  have hspec : IsRayPoly N D J (rayPoly N D J) := by
    rw [rayPoly, dif_pos hex]
    exact Classical.choose_spec hex
  refine eq_of_eventually_eval_eq ?_
  filter_upwards [hspec, h] with t ht1 ht2
  rw [← ht1, ht2]

end Main

/-- The ray Hilbert polynomial of a multihomogeneous ideal is the eventual polynomial of its ray
Hilbert function. -/
theorem isRayPoly_rayPoly {N : ℕ} (hs : HilbSerreInput N) (D : Fin (N + 1) →₀ ℕ)
    (hD : ∀ i, 1 ≤ D i) (J : Ideal (MR N)) (hJ : MultiHom N J) :
    IsRayPoly N D J (rayPoly N D J) := by
  rw [rayPoly_eq_model hs D hD J hJ]
  exact rayHilb_eventually_model hs D hD J hJ

/-! ### `finsum` over a proposition-indexed family -/

theorem finsum_over_prop {M : Type*} [AddCommMonoid M] {P : Prop} [Decidable P] (g : M) :
    (∑ᶠ (_ : P), g) = if P then g else 0 := by
  classical
  by_cases h : P
  · rw [if_pos h]
    exact finsum_eq_single (fun _ : P => g) h fun x hx => absurd (Subsingleton.elim x h) hx
  · rw [if_neg h]
    haveI : IsEmpty P := ⟨fun hp => h hp⟩
    exact finsum_of_isEmpty _

theorem finsum_cond_eq_sum {α : Type*} {M : Type*} [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (S : Finset α) (hS : ∀ a, P a → a ∈ S) (g : α → M) :
    (∑ᶠ (a : α) (_ : P a), g a) = ∑ a ∈ S, (if P a then g a else 0) := by
  classical
  have hsub : Function.support (fun a : α => ∑ᶠ (_ : P a), g a) ⊆ ↑S := by
    intro a ha
    by_contra hna
    have hPa : ¬ P a := fun hpa => hna (hS a hpa)
    simp only [Function.mem_support] at ha
    exact ha (by rw [finsum_over_prop, if_neg hPa])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finsum_over_prop]

/-! ### Shift invariance of the ray model -/

theorem castF_sub {N : ℕ} (D E : Fin (N + 1) →₀ ℕ) (t : ℕ) (h : ∀ i, E i ≤ (t • D) i) :
    castF (t • D - E) = castF (t • D) - castF E := by
  ext i
  rw [castF_apply, Finsupp.tsub_apply, Finsupp.sub_apply, castF_apply, castF_apply,
    Nat.cast_sub (h i)]

theorem model_shift_degree {N : ℕ} (hs : HilbSerreInput N)
    (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    {p : Ideal (MR N)} (hpm : MultiHom N p) (hm : RayMonoAt N p D hD)
    (E : Fin (N + 1) →₀ ℕ) :
    (rayModelS N D E (hsPoly hs p hpm)).natDegree = (rayModel N D (hsPoly hs p hpm)).natDegree ∧
    (rayModelS N D E (hsPoly hs p hpm)).leadingCoeff =
      (rayModel N D (hsPoly hs p hpm)).leadingCoeff := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, E i ≤ k * D i := by
    refine ⟨∑ i, E i, fun i => ?_⟩
    have h1 : E i ≤ ∑ j, E j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (∑ j, E j) * 1 ≤ (∑ j, E j) * D i := Nat.mul_le_mul_left _ (hD i)
    rw [Nat.mul_one] at h2
    exact le_trans h1 h2
  refine sandwich_poly (p := rayModelS N D E (hsPoly hs p hpm))
    (q := rayModel N D (hsPoly hs p hpm)) (k := k) ?_ ?_ ?_
  · filter_upwards [kFun_two_rayS N D hD E (hsPoly hs p hpm)] with t ht
    rw [← ht, ← hsPoly_spec hs p hpm (castF (t • D - E))]
    positivity
  · have hsub : ∀ᶠ t : ℕ in Filter.atTop,
        castF (t • D - E) = castF (t • D) - castF E :=
      Filter.eventually_atTop.mpr ⟨k, fun t ht => castF_sub D E t (fun i => by
        have h1 : E i ≤ k * D i := hk i
        have h2 : k * D i ≤ t * D i := Nat.mul_le_mul_right _ ht
        have h3 : (t • D) i = t * D i := by simp [Finsupp.smul_apply, smul_eq_mul]
        rw [h3]; exact le_trans h1 h2)⟩
    have hee : ∀ᶠ t : ℕ in Filter.atTop,
        castF (t • D) - castF E + castF E = castF (t • D) := by
      filter_upwards with t
      ext i
      simp only [Finsupp.add_apply, Finsupp.sub_apply]
      ring
    filter_upwards [kFun_two_rayS N D hD E (hsPoly hs p hpm),
      kFun_two_ray N D hD (hsPoly hs p hpm), hsub, hee, hm E E] with t h1t h2t hsub' hee' hmono
    rw [← h1t, ← h2t, hsub', ← hsPoly_spec hs p hpm (castF (t • D) - castF E),
      ← hsPoly_spec hs p hpm (castF (t • D))]
    rw [hee'] at hmono
    exact Nat.cast_le.mpr hmono
  · have h2shift : ∀ᶠ t : ℕ in Filter.atTop,
        kFun N (fun _ => 2) (hsPoly hs p hpm) (castF ((t + k) • D - E))
          = (rayModelS N D E (hsPoly hs p hpm)).eval ((t + k : ℕ) : ℚ) := by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (kFun_two_rayS N D hD E (hsPoly hs p hpm))
      exact Filter.eventually_atTop.mpr ⟨M, fun t ht => hM (t + k) (by omega)⟩
    have hkey : ∀ᶠ t : ℕ in Filter.atTop,
        castF (t • D) + castF (k • D - E) = castF ((t + k) • D - E) := by
      filter_upwards with t
      rw [← castF_add]
      congr 1
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
      have h1 : E i ≤ k * D i := hk i
      rw [Nat.add_mul]
      omega
    filter_upwards [kFun_two_ray N D hD (hsPoly hs p hpm), h2shift, hm 0 (k • D - E), hkey]
      with t h1t h2t hmono hkey'
    rw [← h1t, ← h2t, ← hsPoly_spec hs p hpm (castF (t • D)),
      ← hsPoly_spec hs p hpm (castF ((t + k) • D - E))]
    rw [castF_zero, sub_zero] at hmono
    rw [hkey'] at hmono
    exact Nat.cast_le.mpr hmono

/-! ### The filtration identity for the ray Hilbert polynomial -/

theorem rayPoly_eq_sum_series {N : ℕ} (hs : HilbSerreInput N) (D : Fin (N + 1) →₀ ℕ)
    (hD : ∀ i, 1 ≤ D i) (I : Ideal (MR N)) (hI : MultiHom N I)
    (k : ℕ) (P : Fin k → Ideal (MR N)) (E : Fin k → (Fin (N + 1) →₀ ℕ))
    (hPmh : ∀ j, MultiHom N (P j))
    (hvect : ∀ u : Fin (N + 1) →₀ ℤ,
      hilbIdeal N I u = ∑ j, hilbIdeal N (P j) (u - castF (E j))) :
    rayPoly N D I = ∑ j, rayModelS N D (E j) (hsPoly hs (P j) (hPmh j)) := by
  rw [rayPoly_eq_model hs D hD I hI]
  refine eq_of_eventually_eval_eq ?_
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j i, E j i ≤ K * D i := by
    refine ⟨∑ j, ∑ i, E j i, fun j i => ?_⟩
    have h1 : E j i ≤ ∑ i, E j i :=
      Finset.single_le_sum (s := Finset.univ) (f := E j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ i, E j i ≤ ∑ j, ∑ i, E j i :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j => ∑ i, E j i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h3 : 1 ≤ D i := hD i
    have h4 : (∑ j, ∑ i, E j i) * 1 ≤ (∑ j, ∑ i, E j i) * D i := Nat.mul_le_mul_left _ h3
    rw [Nat.mul_one] at h4
    exact le_trans (le_trans h1 h2) h4
  have hcast : ∀ᶠ t : ℕ in Filter.atTop, ∀ j,
      castF (t • D) - castF (E j) = castF (t • D - E j) := by
    filter_upwards [Filter.eventually_ge_atTop K] with t ht
    intro j
    exact (castF_sub D (E j) t (fun i => by
      have h1 : E j i ≤ K * D i := hK j i
      have h2 : K * D i ≤ t * D i := Nat.mul_le_mul_right _ ht
      have h3 : (t • D) i = t * D i := by simp [Finsupp.smul_apply, smul_eq_mul]
      rw [h3]; exact le_trans h1 h2)).symm
  have hS : ∀ᶠ t : ℕ in Filter.atTop, ∀ j,
      kFun N (fun _ => 2) (hsPoly hs (P j) (hPmh j)) (castF (t • D - E j))
        = (rayModelS N D (E j) (hsPoly hs (P j) (hPmh j))).eval (t : ℚ) := by
    rw [Filter.eventually_all]
    intro j
    exact kFun_two_rayS N D hD (E j) (hsPoly hs (P j) (hPmh j))
  filter_upwards [rayHilb_eventually_model hs D hD I hI, hcast, hS] with t hpoly hcast' hS'
  rw [← hpoly, rayHilb_eq_hilbIdeal, hvect (castF (t • D))]
  push_cast
  rw [Polynomial.eval_finsetSum Finset.univ
    (fun j => rayModelS N D (E j) (hsPoly hs (P j) (hPmh j))) (t : ℚ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcast' j, hsPoly_spec hs (P j) (hPmh j) (castF (t • D - E j)), hS' j]

/-! ### `rayDim` is antitone in the ideal -/

theorem rayDim_le_of_le {N : ℕ} (hs : HilbSerreInput N) (D : Fin (N + 1) →₀ ℕ)
    (hD : ∀ i, 1 ≤ D i) {I J : Ideal (MR N)} (hI : MultiHom N I) (hJ : MultiHom N J)
    (h : I ≤ J) : rayDim N D J ≤ rayDim N D I := by
  have hJ' : ∀ᶠ t : ℕ in Filter.atTop,
      ((rayHilb N D J t : ℕ) : ℚ) = (rayPoly N D J).eval (t : ℚ) :=
    isRayPoly_rayPoly hs D hD J hJ
  have hI' : ∀ᶠ t : ℕ in Filter.atTop,
      ((rayHilb N D I t : ℕ) : ℚ) = (rayPoly N D I).eval (t : ℚ) :=
    isRayPoly_rayPoly hs D hD I hI
  have h1 : ∀ᶠ t : ℕ in Filter.atTop,
      (rayPoly N D J).eval (t : ℚ) ≤ (rayPoly N D I).eval (t : ℚ) := by
    filter_upwards [hJ', hI'] with t htJ htI
    rw [← htJ, ← htI, rayHilb_eq_hilbIdeal, rayHilb_eq_hilbIdeal]
    exact Nat.cast_le.mpr (hilbIdeal_anti N h (castF (t • D)))
  have h2 : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ (rayPoly N D J).eval (t : ℚ) := by
    filter_upwards [hJ'] with t ht
    rw [← ht]
    exact Nat.cast_nonneg _
  have := poly_natDegree_eventually_le h1 h2
  simpa only [rayDim] using this

/-! ### Finset bookkeeping -/

theorem sum_comp_eq_sum_image {α β : Type*} {M : Type*} [AddCommMonoid M] [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → M) :
    ∑ a ∈ s, f (g a) = ∑ b ∈ s.image g, (s.filter (fun a => g a = b)).card • f b := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image g)
    (fun a ha => Finset.mem_image_of_mem g ha) (f := fun a => f (g a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∑ a ∈ s.filter (fun a => g a = b), f (g a)
      = ∑ a ∈ s.filter (fun a => g a = b), f b :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [h1, Finset.sum_const]

/-! ### Non-minimal primes contribute nothing in the top degree -/

theorem rayPoly_eq_zero_or_rayDim_lt_of_not_minimal {N : ℕ} (hs : HilbSerreInput N)
    (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) {I p : Ideal (MR N)} (hI : MultiHom N I)
    (hp : p.IsPrime) (hpm : MultiHom N p) (hIp : I ≤ p) (hnotmin : p ∉ I.minimalPrimes) :
    rayPoly N D p = 0 ∨ rayDim N D p < rayDim N D I := by
  classical
  haveI : p.IsPrime := hp
  obtain ⟨q, hqmem, hqp⟩ := Ideal.exists_minimalPrimes_le hIp
  have hql : q < p := lt_of_le_of_ne hqp (fun h => hnotmin (h ▸ hqmem))
  have hqprime : q.IsPrime := Ideal.IsMinimalPrime.isPrime hqmem
  have hqmh : MultiHom N q := by
    have hann : Module.annihilator (MR N) (MR N ⧸ I) = I := Ideal.annihilator_quotient
    have hqmem' : q ∈ (Module.annihilator (MR N) (MR N ⧸ I)).minimalPrimes := by
      rw [hann]
      exact hqmem
    exact multiHom_assPrime I hI q
      (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
        (MR N) (MR N ⧸ I) hqmem')
  rcases rayPoly_prime_drop D hD q p hqprime hp hqmh hpm hql (rayPoly N D q)
      (isRayPoly_rayPoly hs D hD q hqmh) with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_lt_of_le hlt (rayDim_le_of_le hs D hD hI hqmh (Ideal.IsMinimalPrime.le hqmem)))

/-! ### The leading coefficient of the ray Hilbert polynomial, additively over the series -/

theorem leadingCoeff_rayPoly_eq {N : ℕ} (hs : HilbSerreInput N) (D : Fin (N + 1) →₀ ℕ)
    (hD : ∀ i, 1 ≤ D i) (I : Ideal (MR N)) (hI : MultiHom N I)
    (k : ℕ) (P : Fin k → Ideal (MR N)) (E : Fin k → (Fin (N + 1) →₀ ℕ))
    (hPprime : ∀ j, (P j).IsPrime) (hPmh : ∀ j, MultiHom N (P j)) (hIP : ∀ j, I ≤ P j)
    (hvect : ∀ u : Fin (N + 1) →₀ ℤ,
      hilbIdeal N I u = ∑ j, hilbIdeal N (P j) (u - castF (E j)))
    (hmono : ∀ j, RayMonoAt N (P j) D hD)
    (S : Finset (Ideal (MR N))) (hS : ∀ p, p ∈ S ↔ p ∈ I.minimalPrimes)
    (hcount : ∀ p ∈ I.minimalPrimes,
      (Finset.univ.filter (fun j : Fin k => P j = p)).card = (primLen I p).toNat) :
    (rayPoly N D I).leadingCoeff =
      ∑ p ∈ S, (if rayDim N D p = rayDim N D I then ((primLen I p).toNat : ℚ) *
        (rayPoly N D p).leadingCoeff else 0) := by
  classical
  have hshift : ∀ j, (rayModelS N D (E j) (hsPoly hs (P j) (hPmh j))).natDegree =
        (rayModel N D (hsPoly hs (P j) (hPmh j))).natDegree ∧
      (rayModelS N D (E j) (hsPoly hs (P j) (hPmh j))).leadingCoeff =
        (rayModel N D (hsPoly hs (P j) (hPmh j))).leadingCoeff :=
    fun j => model_shift_degree hs D hD (hPmh j) (hmono j) (E j)
  have hgd : ∀ j, (rayPoly N D (P j)).natDegree =
      (rayModel N D (hsPoly hs (P j) (hPmh j))).natDegree := by
    intro j
    rw [rayPoly_eq_model hs D hD (P j) (hPmh j)]
  have hle : ∀ j, rayDim N D (P j) ≤ rayDim N D I :=
    fun j => rayDim_le_of_le hs D hD hI (hPmh j) (hIP j)
  have hcoeff : (rayPoly N D I).leadingCoeff =
      ∑ j, (if rayDim N D (P j) = rayDim N D I then (rayPoly N D (P j)).leadingCoeff
        else 0) := by
    have hnat : (rayPoly N D I).natDegree = rayDim N D I := rfl
    rw [show (rayPoly N D I).leadingCoeff = (rayPoly N D I).coeff (rayDim N D I) from by
      rw [← Polynomial.coeff_natDegree, hnat]]
    rw [rayPoly_eq_sum_series hs D hD I hI k P E hPmh hvect, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hdj : rayDim N D (P j) = rayDim N D I
    · rw [if_pos hdj]
      have h2 : (rayModelS N D (E j) (hsPoly hs (P j) (hPmh j))).coeff (rayDim N D I) =
          (rayModelS N D (E j) (hsPoly hs (P j) (hPmh j))).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree]
        congr 1
        rw [(hshift j).1, ← hgd j]
        exact hdj.symm
      rw [h2, (hshift j).2, ← rayPoly_eq_model hs D hD (P j) (hPmh j)]
    · rw [if_neg hdj]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [(hshift j).1, ← hgd j]
      exact lt_of_le_of_ne (hle j) hdj
  have hgroup : ∑ j, (if rayDim N D (P j) = rayDim N D I then (rayPoly N D (P j)).leadingCoeff
        else 0)
      = ∑ p ∈ Finset.univ.image P,
          (Finset.univ.filter (fun j : Fin k => P j = p)).card •
            (if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0) :=
    sum_comp_eq_sum_image Finset.univ P
      (fun p => if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0)
  have hkill : ∑ p ∈ Finset.univ.image P,
        (Finset.univ.filter (fun j : Fin k => P j = p)).card •
          (if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0)
      = ∑ p ∈ Finset.univ.image P ∩ S,
          ((primLen I p).toNat : ℚ) *
            (if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0) := by
    refine (Finset.sum_subset (s₁ := Finset.univ.image P ∩ S) (s₂ := Finset.univ.image P)
      Finset.inter_subset_left ?_).symm.trans ?_
    · intro p hpH hpNot
      have hpNotS : p ∉ S := fun hpS => hpNot (Finset.mem_inter.mpr ⟨hpH, hpS⟩)
      have hnotmin : p ∉ I.minimalPrimes := fun hmin => hpNotS ((hS p).mpr hmin)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hpH
      have hpprime : p.IsPrime := hj ▸ hPprime j
      have hpmh : MultiHom N p := hj ▸ hPmh j
      have hIp : I ≤ p := hj ▸ hIP j
      have hψ : (if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0) = 0 := by
        rcases rayPoly_eq_zero_or_rayDim_lt_of_not_minimal hs D hD hI hpprime hpmh hIp hnotmin
          with h0 | hlt
        · by_cases hd : rayDim N D p = rayDim N D I
          · rw [if_pos hd]
            exact Polynomial.leadingCoeff_eq_zero.mpr h0
          · rw [if_neg hd]
        · rw [if_neg (ne_of_lt hlt)]
      rw [hψ, smul_zero]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpMin : p ∈ I.minimalPrimes := (hS p).mp (Finset.mem_inter.mp hp).2
      rw [nsmul_eq_mul, hcount p hpMin]
  have hpass : ∑ p ∈ Finset.univ.image P ∩ S,
        ((primLen I p).toNat : ℚ) *
          (if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0)
      = ∑ p ∈ S, (if rayDim N D p = rayDim N D I then ((primLen I p).toNat : ℚ) *
          (rayPoly N D p).leadingCoeff else 0) := by
    have h1 : ∑ p ∈ Finset.univ.image P ∩ S,
          ((primLen I p).toNat : ℚ) *
            (if rayDim N D p = rayDim N D I then (rayPoly N D p).leadingCoeff else 0)
        = ∑ p ∈ Finset.univ.image P ∩ S,
            (if rayDim N D p = rayDim N D I then ((primLen I p).toNat : ℚ) *
              (rayPoly N D p).leadingCoeff else 0) :=
      Finset.sum_congr rfl fun p _ => by
        by_cases hd : rayDim N D p = rayDim N D I
        · rw [if_pos hd, if_pos hd]
        · rw [if_neg hd, if_neg hd, mul_zero]
    rw [h1]
    refine Finset.sum_subset (s₁ := Finset.univ.image P ∩ S) (s₂ := S)
      Finset.inter_subset_right ?_
    intro p hpS hpNot
    have hpMin : p ∈ I.minimalPrimes := (hS p).mp hpS
    have hnotH : p ∉ Finset.univ.image P := fun hH =>
      hpNot (Finset.mem_inter.mpr ⟨hH, hpS⟩)
    have hzf : (Finset.univ.filter (fun j : Fin k => P j = p)).card = 0 := by
      rw [Finset.card_eq_zero]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hjp => hnotH (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hjp⟩)
    have hpz : (primLen I p).toNat = 0 := by
      rw [← hcount p hpMin, hzf]
    by_cases hd : rayDim N D p = rayDim N D I
    · rw [if_pos hd, hpz]
      simp
    · rw [if_neg hd]
  rw [hcoeff, hgroup, hkill, hpass]


/-! ### Ray monotonicity (self-contained; the module `hilbIdeal_prime_ray_mono` clashes with
`quotient_isGrading`, so this proof is inlined here) -/

namespace RayMonoAux

theorem wZ_apply (v : Fin (N + 1) × Fin 2) (i : Fin (N + 1)) :
    (wZ N v : Fin (N + 1) →₀ ℤ) i = if v.1 = i then 1 else 0 := by
  rw [wZ, Finsupp.single_apply]

theorem weight_wZ_apply (m : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    Finsupp.weight (wZ N) m i
      = ∑ v ∈ Finset.univ.filter (fun v : Fin (N + 1) × Fin 2 => v.1 = i), (m v : ℤ) := by
  rw [Finsupp.weight_eq_sum, Finset.sum_apply']
  simp only [Finsupp.smul_apply, wZ_apply, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

theorem exists_pos_of_weight_pos {m : Fin (N + 1) × Fin 2 →₀ ℕ} {i : Fin (N + 1)}
    (h : 0 < Finsupp.weight (wZ N) m i) : ∃ j : Fin 2, 0 < m (i, j) := by
  classical
  by_contra hc
  push_neg at hc
  have h0 : Finsupp.weight (wZ N) m i = 0 := by
    rw [weight_wZ_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mem_filter] at hv
    have hv' : v = (i, v.2) := by ext <;> simp [hv.2]
    have h1 : m (i, v.2) = 0 := by have := hc v.2; omega
    rw [hv', h1, Nat.cast_zero]
  omega

theorem pieceZ_le_of_both_X_mem {I : Ideal (MR N)} {i : Fin (N + 1)}
    (h0 : MvPolynomial.X (i, 0) ∈ I) (h1 : MvPolynomial.X (i, 1) ∈ I)
    {u : Fin (N + 1) →₀ ℤ} (hu : 1 ≤ u i) : pieceZ N u ≤ I.restrictScalars ℂ := by
  have hspan : pieceZ N u = Submodule.span ℂ
      ((fun x => MvPolynomial.monomial x (1 : ℂ)) ''
        {d : Fin (N + 1) × Fin 2 →₀ ℕ | Finsupp.weight (wZ N) d = u}) := by
    rw [pieceZ, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
    exact MvPolynomial.restrictSupport_eq_span ℂ _
  rw [hspan, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  rw [Set.mem_setOf_eq] at hm
  have hpos : 0 < Finsupp.weight (wZ N) m i := by rw [hm]; omega
  obtain ⟨j, hj⟩ := exists_pos_of_weight_pos hpos
  have hX : MvPolynomial.X (i, j) ∈ I := by
    fin_cases j
    · exact h0
    · exact h1
  have hdvd : MvPolynomial.X (i, j) ∣ MvPolynomial.monomial m (1 : ℂ) :=
    MvPolynomial.X_dvd_monomial.mpr (Or.inr (ne_of_gt hj))
  obtain ⟨c, hc⟩ := hdvd
  change MvPolynomial.monomial m (1 : ℂ) ∈ I
  rw [hc]
  exact Ideal.mul_mem_right c I hX

theorem hilbIdeal_eq_sub (p : Ideal (MR N)) (u : Fin (N + 1) →₀ ℤ) :
    hilbIdeal N p u = Module.finrank ℂ ↥(pieceZ N u) -
      Module.finrank ℂ ↥(Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ)) := by
  haveI := moduleFinite_pieceZ N u
  unfold hilbIdeal
  have h := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ))
  omega

theorem hilbIdeal_le_add {p : Ideal (MR N)} (hp : p.IsPrime)
    (hW : ∀ i : Fin (N + 1), ¬ (MvPolynomial.X (i, 0) ∈ p ∧ MvPolynomial.X (i, 1) ∈ p))
    (u : Fin (N + 1) →₀ ℤ) (F : Fin (N + 1) →₀ ℕ) :
    hilbIdeal N p u ≤ hilbIdeal N p (u + castF F) := by
  classical
  have hchoice : ∀ i : Fin (N + 1), ∃ j : Fin 2, MvPolynomial.X (i, j) ∉ p := by
    intro i
    by_contra hc
    push_neg at hc
    exact hW i ⟨hc 0, hc 1⟩
  choose c hc using hchoice
  set m : MR N := ∏ i : Fin (N + 1), (MvPolynomial.X (i, c i)) ^ (F i) with hmdef
  have hm_notp : m ∉ p := by
    rw [hmdef]
    refine Finset.prod_induction _ (fun x : MR N => x ∉ p) ?_ ?_ ?_
    · intro a b ha hb hab
      exact (hp.mem_or_mem hab).elim ha hb
    · intro h1
      exact (Ideal.ne_top_iff_one p).mp hp.ne_top h1
    · intro i _
      exact fun hpow => hc i (hp.mem_of_pow_mem _ hpow)
  have hm_ne : m ≠ 0 := fun h => hm_notp (h ▸ p.zero_mem)
  have hm_hom : MvPolynomial.IsWeightedHomogeneous (wZ N) m (castF F) := by
    rw [hmdef]
    have h := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
      (fun i : Fin (N + 1) => (MvPolynomial.X (i, c i)) ^ (F i))
      (fun i => (F i) • wZ N (i, c i))
      (fun i _ => (MvPolynomial.isWeightedHomogeneous_X ℂ (wZ N) (i, c i)).pow (F i))
    have hsum : (∑ i : Fin (N + 1), (F i) • wZ N (i, c i)) = castF F := by
      ext j
      rw [Finset.sum_apply']
      simp only [Finsupp.smul_apply, wZ_apply, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
        castF_apply]
      simp
    rwa [hsum] at h
  have hm_piece : m ∈ pieceZ N (castF F) := by
    rw [mem_pieceZ]
    exact hm_hom
  have hmem1 : ∀ x ∈ pieceZ N u, m * x ∈ pieceZ N (u + castF F) := by
    intro x hx
    rw [mem_pieceZ] at hx ⊢
    have h4 := MvPolynomial.IsWeightedHomogeneous.mul hm_hom hx
    convert h4 using 1
    exact add_comm _ _
  let φ : ↥(pieceZ N u) →ₗ[ℂ] ↥(pieceZ N (u + castF F)) :=
    { toFun := fun x => ⟨m * (x : MR N), hmem1 x x.2⟩
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun r x => by ext; simp [mul_left_comm] }
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have h1 : m * (x : MR N) = m * (y : MR N) := by
      have := congrArg (fun z : ↥(pieceZ N (u + castF F)) => (z : MR N)) hxy
      simpa [φ] using this
    exact Subtype.ext (mul_left_cancel₀ hm_ne h1)
  have hle1 : Module.finrank ℂ ↥(pieceZ N u) ≤
      Module.finrank ℂ ↥(pieceZ N (u + castF F)) := by
    haveI : Module.Finite ℂ ↥(pieceZ N (u + castF F)) := moduleFinite_pieceZ N _
    exact LinearMap.finrank_le_finrank_of_injective hφinj
  have hkernel : Submodule.comap φ (Submodule.comap (pieceZ N (u + castF F)).subtype
      (p.restrictScalars ℂ)) =
      Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hxm : m * (x : MR N) ∈ p := hx
      rcases hp.mem_or_mem hxm with h | h
      · exact absurd h hm_notp
      · exact h
    · intro x hx
      change ((φ x : ↥(pieceZ N (u + castF F))) : MR N) ∈ p
      rw [show ((φ x : ↥(pieceZ N (u + castF F))) : MR N) = m * (x : MR N) from rfl]
      exact Ideal.mul_mem_left p m hx
  have hle : Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ) ≤
      Submodule.comap φ (Submodule.comap (pieceZ N (u + castF F)).subtype
        (p.restrictScalars ℂ)) := le_of_eq hkernel.symm
  have hker : LinearMap.ker (Submodule.mapQ
      (Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ))
      (Submodule.comap (pieceZ N (u + castF F)).subtype (p.restrictScalars ℂ)) φ hle) = ⊥ := by
    rw [Submodule.ker_mapQ, hkernel]
    refine le_antisymm ?_ bot_le
    rintro x ⟨y, hy, rfl⟩
    show (Submodule.mkQ (Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ))) y = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hy
  have hinj : Function.Injective (Submodule.mapQ
      (Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ))
      (Submodule.comap (pieceZ N (u + castF F)).subtype (p.restrictScalars ℂ)) φ hle) :=
    LinearMap.ker_eq_bot.mp hker
  haveI : Module.Finite ℂ ↥(pieceZ N (u + castF F)) := moduleFinite_pieceZ N _
  haveI : Module.Finite ℂ (↥(pieceZ N (u + castF F)) ⧸
      Submodule.comap (pieceZ N (u + castF F)).subtype (p.restrictScalars ℂ)) :=
    Module.Finite.quotient ℂ _
  exact LinearMap.finrank_le_finrank_of_injective hinj


theorem hilbIdeal_eq_zero_of_pos {p : Ideal (MR N)} {i : Fin (N + 1)}
    (h0 : MvPolynomial.X (i, 0) ∈ p) (h1 : MvPolynomial.X (i, 1) ∈ p)
    {u : Fin (N + 1) →₀ ℤ} (hu : 1 ≤ u i) : hilbIdeal N p u = 0 := by
  haveI := moduleFinite_pieceZ N u
  unfold hilbIdeal
  have hle := pieceZ_le_of_both_X_mem (I := p) h0 h1 hu
  have htop : Submodule.comap (pieceZ N u).subtype (p.restrictScalars ℂ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hle x.2
  rw [htop]
  haveI : Module.Finite ℂ (↥(pieceZ N u) ⧸ (⊤ : Submodule ℂ ↥(pieceZ N u))) :=
    Module.Finite.quotient ℂ _
  haveI : Subsingleton (↥(pieceZ N u) ⧸ (⊤ : Submodule ℂ ↥(pieceZ N u))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

theorem hilbIdeal_prime_ray_mono_self (p : Ideal (MR N)) (hp : p.IsPrime) (hpH : MultiHom N p)
    (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (E F : Fin (N + 1) →₀ ℕ) :
    ∀ᶠ t : ℕ in Filter.atTop,
      hilbIdeal N p (castF (t • D) - castF E) ≤
        hilbIdeal N p (castF (t • D) - castF E + castF F) := by
  classical
  by_cases hW : ∃ i : Fin (N + 1), MvPolynomial.X (i, 0) ∈ p ∧ MvPolynomial.X (i, 1) ∈ p
  · obtain ⟨i₀, hX0, hX1⟩ := hW
    refine Filter.eventually_atTop.mpr ⟨E i₀ + 1, fun t ht => ?_⟩
    have hDi : 1 ≤ D i₀ := hD i₀
    have hlt : E i₀ < t * D i₀ := by
      have h1 : t ≤ t * D i₀ := Nat.le_mul_of_pos_right t (by omega)
      omega
    have hu1 : 1 ≤ (castF (t • D) - castF E) i₀ := by
      rw [Finsupp.sub_apply, castF_apply, castF_apply, Finsupp.smul_apply, smul_eq_mul]
      have h2 : ((E i₀ : ℕ) : ℤ) < ((t * D i₀ : ℕ) : ℤ) := by exact_mod_cast hlt
      omega
    have hu2 : 1 ≤ (castF (t • D) - castF E + castF F) i₀ := by
      rw [Finsupp.add_apply]
      have h3 : 0 ≤ (castF F) i₀ := Int.natCast_nonneg _
      omega
    rw [hilbIdeal_eq_zero_of_pos hX0 hX1 hu1, hilbIdeal_eq_zero_of_pos hX0 hX1 hu2]
  · push_neg at hW
    exact Filter.Eventually.of_forall fun t => hilbIdeal_le_add hp (fun i h => hW i h.1 h.2) _ _


end RayMonoAux

/-! ### Block A3b (Philippon 1986, 3.2) -/

theorem rayDeg_additive {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) (hne : rayPoly N D I ≠ 0) :
    rayDeg N D I =
      ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧
          rayDim N D p = rayDim N D I),
        ((primLen I p).toNat : ℚ) * rayDeg N D p := by
  classical
  have hs : HilbSerreInput N := hilb_serre_input N
  obtain ⟨k, P, E, hPprime, hPmh, hIP, hvect, hcount⟩ := exists_graded_prime_series N I hI
  have hmono : ∀ j, RayMonoAt N (P j) D hD :=
    fun j E' F => RayMonoAux.hilbIdeal_prime_ray_mono_self (P j) (hPprime j) (hPmh j) D hD E' F
  obtain ⟨S, hS⟩ : ∃ S : Finset (Ideal (MR N)), (∀ p, p ∈ S ↔ p ∈ I.minimalPrimes) :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) I).toFinset,
      fun _ => Set.Finite.mem_toFinset
        (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) I)⟩
  have hlc := leadingCoeff_rayPoly_eq hs D hD I hI k P E hPprime hPmh hIP hvect hmono S hS hcount
  have hfinsum : (∑ᶠ (p : Ideal (MR N))
        (_ : p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧ rayDim N D p = rayDim N D I),
        ((primLen I p).toNat : ℚ) * rayDeg N D p)
      = ∑ p ∈ S, (if (p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧ rayDim N D p = rayDim N D I)
          then ((primLen I p).toNat : ℚ) * rayDeg N D p else 0) :=
    finsum_cond_eq_sum (fun p : Ideal (MR N) =>
        p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧ rayDim N D p = rayDim N D I)
      S (fun p hp => (hS p).mpr hp.1) (fun p => ((primLen I p).toNat : ℚ) * rayDeg N D p)
  have key : ∑ p ∈ S, (if (p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧ rayDim N D p = rayDim N D I)
        then ((primLen I p).toNat : ℚ) * rayDeg N D p else 0)
      = ((rayDim N D I).factorial : ℚ) * ∑ p ∈ S,
          (if rayDim N D p = rayDim N D I then ((primLen I p).toNat : ℚ) *
            (rayPoly N D p).leadingCoeff else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpMin : p ∈ I.minimalPrimes := (hS p).mp hp
    by_cases hd : rayDim N D p = rayDim N D I
    · by_cases hp0 : rayPoly N D p = 0
      · rw [if_neg (by simp [hp0]), if_pos hd, Polynomial.leadingCoeff_eq_zero.mpr hp0]
        ring
      · rw [if_pos ⟨hpMin, hp0, hd⟩, if_pos hd]
        simp only [rayDeg, rayDim]
        rw [show (rayPoly N D p).natDegree = (rayPoly N D I).natDegree from hd]
        ring
    · rw [if_neg (by simp [hd]), if_neg hd, mul_zero]
  calc rayDeg N D I
      = ((rayDim N D I).factorial : ℚ) * (rayPoly N D I).leadingCoeff := rfl
    _ = ((rayDim N D I).factorial : ℚ) * ∑ p ∈ S,
          (if rayDim N D p = rayDim N D I then ((primLen I p).toNat : ℚ) *
            (rayPoly N D p).leadingCoeff else 0) := by rw [hlc]
    _ = ∑ p ∈ S, (if (p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧ rayDim N D p = rayDim N D I)
          then ((primLen I p).toNat : ℚ) * rayDeg N D p else 0) := key.symm
    _ = ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ I.minimalPrimes ∧ rayPoly N D p ≠ 0 ∧
          rayDim N D p = rayDim N D I),
        ((primLen I p).toNat : ℚ) * rayDeg N D p := hfinsum.symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayDeg_mono -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `rayDeg_mono`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-! ## Auxiliary lemmas for `rayDeg_mono` (block A3d)

The proof of `rayDeg_mono` has three ingredients:

* `rayHilb` is antitone in the ideal (`bwLocal636_rayHilb_mono`): the quotient of the degree-`tD` piece by
  `I` surjects onto the quotient by `J` when `I ≤ J`;
* if two polynomials of the **same** `natDegree` satisfy `p(n) ≤ q(n)` for all large naturals `n`,
  then `p.leadingCoeff ≤ q.leadingCoeff` (`bwLocal636_leadingCoeff_le_of_eventually_le`);
* the eventual polynomial representing `rayHilb N D I` exists (block A2).  For `J` the existence is
  *derived* from the hypothesis `rayPoly N D J ≠ 0`, which forces the `if` in the definition of
  `rayPoly` to take the positive branch. -/

/-- The multihomogeneous piece `homPiece N d` is finite-dimensional: it is contained in the
(total-)homogeneous piece of degree `∑ i, d i`, which is spanned by finitely many monomials. -/
private theorem bwLocal636_homPiece_finite (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    Module.Finite ℂ ↥(homPiece N d) := by
  rw [Module.Finite.iff_fg]
  refine Submodule.FG.of_le
    (MvPolynomial.homogeneousSubmodule_fg (Fin (N + 1) × Fin 2) ℂ (∑ i, d i)) ?_
  intro p hp
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.IsHomogeneous]
  intro a ha
  -- `Finsupp.weight (mdeg N) a = d → Finsupp.degree a = ∑ i, d i`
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

/-- `rayHilb` is antitone in the ideal: for `I ≤ J` the degree-`tD` pieces satisfy
`(R/I)_{tD} ↠ (R/J)_{tD}`, so `dim (R/J)_{tD} ≤ dim (R/I)_{tD}`. -/
private theorem bwLocal636_rayHilb_mono {N : ℕ} (D : Fin (N + 1) →₀ ℕ) {I J : Ideal (MR N)}
    (hIJ : I ≤ J) (t : ℕ) : rayHilb N D J t ≤ rayHilb N D I t := by
  haveI := bwLocal636_homPiece_finite N (t • D)
  unfold rayHilb
  have hp : Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ) ≤
      Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ) :=
    Submodule.comap_mono fun _ hx => hIJ hx
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ))
  have h2 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ))
  have h3 : Module.finrank ℂ
        ↥(Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) ≤
      Module.finrank ℂ
        ↥(Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ)) :=
    Submodule.finrank_mono hp
  omega

/-- A polynomial which is nonnegative at all large natural arguments has nonnegative leading
coefficient. -/
private theorem bwLocal636_leadingCoeff_nonneg_of_eventually (P : Polynomial ℚ)
    (h : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ P.eval (n : ℚ)) : 0 ≤ P.leadingCoeff := by
  by_contra hc
  push Not at hc
  rcases eq_or_ne P 0 with h0 | h0
  · rw [h0] at hc; simp at hc
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · -- `P` is a constant
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hval : ∀ n : ℕ, P.eval (n : ℚ) = P.coeff 0 := by
      intro n
      conv_lhs => rw [hC]
      rw [Polynomial.eval_C]
    have hlc : P.leadingCoeff = P.coeff 0 := by
      conv_lhs => rw [hC]
      rw [Polynomial.leadingCoeff_C]
    rw [hlc] at hc
    obtain ⟨n, hn⟩ := h.exists
    rw [hval n] at hn
    linarith
  · -- `P` has positive degree and negative leading coefficient: it tends to `-∞`.
    have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hd
    have hT : Filter.Tendsto (fun n : ℕ => P.eval (n : ℚ)) Filter.atTop Filter.atBot :=
      (P.tendsto_atBot_of_leadingCoeff_nonpos hdeg (le_of_lt hc)).comp
        tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, P.eval (n : ℚ) ≤ (-1 : ℚ) :=
      (Filter.tendsto_atBot.mp hT) (-1)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h).exists
    linarith

/-- If `p` and `q` have the same `natDegree` and `p(n) ≤ q(n)` for all large naturals `n`, then
`leadingCoeff p ≤ leadingCoeff q`. -/
private theorem bwLocal636_leadingCoeff_le_of_eventually_le {p q : Polynomial ℚ}
    (hd : p.natDegree = q.natDegree)
    (h : ∀ᶠ n : ℕ in Filter.atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ)) :
    p.leadingCoeff ≤ q.leadingCoeff := by
  have hle : (q - p).natDegree ≤ p.natDegree := by
    simpa [← hd] using Polynomial.natDegree_sub_le q p
  have hnonneg : 0 ≤ (q - p).coeff p.natDegree := by
    rcases hle.lt_or_eq with hlt | heq
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · rw [← heq]
      exact bwLocal636_leadingCoeff_nonneg_of_eventually (q - p) (by
        filter_upwards [h] with n hn
        rw [Polynomial.eval_sub]
        linarith)
  have hkey : q.coeff p.natDegree = p.coeff p.natDegree + (q - p).coeff p.natDegree := by
    conv_lhs => rw [show q = p + (q - p) by ring]
    rw [Polynomial.coeff_add]
  have hq : q.coeff p.natDegree = q.leadingCoeff := by
    rw [hd, Polynomial.coeff_natDegree]
  rw [hq, Polynomial.coeff_natDegree] at hkey
  linarith

/-! ## From a multigraded Hilbert polynomial to the ray Hilbert polynomial

`graded_hilbert` (route `Work.RB`) produces a polynomial `P` in the multidegrees `d` giving
`dim (R/I)_d` for all `d` with all coordinates large.  Along the ray `d = t • D` this is a polynomial
function of `t`, which is exactly what `IsRayPoly N D I` asks for. -/

/-- Evaluation of a substituted polynomial: substituting `X i ↦ C (D i) * X` and evaluating at `t`
is evaluating the original polynomial at the point `i ↦ t * D i`. -/
private lemma bwLocal636_aeval_eval (N : ℕ) (P : MvPolynomial (Fin (N + 1)) ℚ)
    (D : Fin (N + 1) →₀ ℕ) (t : ℚ) :
    (MvPolynomial.aeval (fun i : Fin (N + 1) => Polynomial.C ((D i : ℚ)) * Polynomial.X) P).eval t
      = P.eval (fun i => t * (D i : ℚ)) := by
  rw [MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom t]
  rw [MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t)]
  have h1 : (Polynomial.evalRingHom t).comp (algebraMap ℚ (Polynomial ℚ)) = RingHom.id ℚ := by
    ext a; simp
  have h2 : (⇑(Polynomial.evalRingHom t) ∘ fun i => Polynomial.C (D i : ℚ) * Polynomial.X)
      = (fun i => t * (D i : ℚ)) := by
    funext i; simp [mul_comm]
  rw [h1, h2, MvPolynomial.eval₂_id]

/-- A multigraded Hilbert polynomial for `R/I` (in the form produced by `graded_hilbert`)
specialises to a ray Hilbert polynomial: restrict it to the ray `d = t • D`. -/
private theorem bwLocal636_exists_isRayPoly_of_hilbert {N : ℕ} (D : Fin (N + 1) →₀ ℕ)
    (hD : ∀ i, 1 ≤ D i) (I : Ideal (MR N)) (hI : MultiHom N I)
    (h : ∃ (P : MvPolynomial (Fin (N + 1)) ℚ) (N₀ : ℕ), ∀ d : Fin (N + 1) →₀ ℕ,
      (∀ i, N₀ ≤ d i) →
      ((Module.finrank ℂ (homPiece N d ⧸
        Submodule.comap (homPiece N d).subtype (I.restrictScalars ℂ)) : ℕ) : ℚ)
        = P.eval (fun i => (d i : ℚ))) :
    ∃ q : Polynomial ℚ, IsRayPoly N D I q := by
  obtain ⟨P, N₀, hP⟩ := h
  refine ⟨MvPolynomial.aeval (fun i : Fin (N + 1) => Polynomial.C ((D i : ℚ)) * Polynomial.X) P, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N₀] with t ht
  have hd : ∀ i, N₀ ≤ (t • D) i := by
    intro i
    have h1 : t * 1 ≤ t * D i := Nat.mul_le_mul_left t (hD i)
    have h2 : (t • D) i = t * D i := by
      rw [Finsupp.smul_apply, smul_eq_mul]
    rw [h2]; exact le_trans ht (by simpa using h1)
  have hmain := hP (t • D) hd
  have hfun : (fun i : Fin (N + 1) => (((t • D) i : ℕ) : ℚ))
      = (fun i : Fin (N + 1) => (t : ℚ) * (D i : ℚ)) := by
    funext i
    rw [Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [rayHilb, hmain, bwLocal636_aeval_eval, hfun]

/-- Block A2: the ray Hilbert polynomial of a multihomogeneous ideal exists.

(Obtained here from the multigraded Hilbert polynomial theorem `Work.RB.graded_hilbert` of the
`Work.RB` route: `mdeg N` is a basis-vector weight, and `MultiHom N I` is exactly the
`w`-homogeneity hypothesis.) -/
private theorem bwLocal636_rayPoly_exists_local {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) : ∃ q : Polynomial ℚ, IsRayPoly N D I q :=
  bwLocal636_exists_isRayPoly_of_hilbert D hD I hI <|
    Work.RB.graded_hilbert (mdeg N) (fun v => ⟨v.1, rfl⟩) I hI

/-- Block A3d. `I ≤ J` of the same ray dimension gives `H(J; D) ≤ H(I; D)`. -/
theorem rayDeg_mono {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I J : Ideal (MR N)) (hI : MultiHom N I) (hJ : MultiHom N J) (hIJ : I ≤ J)
    (hJ0 : rayPoly N D J ≠ 0) (hdim : rayDim N D J = rayDim N D I) :
    rayDeg N D J ≤ rayDeg N D I := by
  -- existence of the ray Hilbert polynomial on the `J` side, from `rayPoly N D J ≠ 0`
  have hJex : ∃ q : Polynomial ℚ, IsRayPoly N D J q := by
    by_contra h
    exact hJ0 (by rw [rayPoly, dif_neg h])
  have hJis : IsRayPoly N D J (rayPoly N D J) := by
    rw [rayPoly, dif_pos hJex]; exact Classical.choose_spec hJex
  -- existence on the `I` side: block A2
  have hIis : IsRayPoly N D I (rayPoly N D I) := by
    rw [rayPoly, dif_pos (bwLocal636_rayPoly_exists_local D hD I hI)]
    exact Classical.choose_spec (bwLocal636_rayPoly_exists_local D hD I hI)
  -- pointwise comparison of the two ray Hilbert polynomials
  have hmono : ∀ᶠ t : ℕ in Filter.atTop,
      (rayPoly N D J).eval (t : ℚ) ≤ (rayPoly N D I).eval (t : ℚ) := by
    filter_upwards [hIis, hJis] with t hIt hJt
    rw [← hJt, ← hIt]
    exact_mod_cast bwLocal636_rayHilb_mono D hIJ t
  have hnat : (rayPoly N D J).natDegree = (rayPoly N D I).natDegree := hdim
  have hlc := bwLocal636_leadingCoeff_le_of_eventually_le hnat hmono
  have hfac : ((rayPoly N D J).natDegree.factorial : ℚ) =
      ((rayPoly N D I).natDegree.factorial : ℚ) :=
    congrArg (fun n : ℕ => (n.factorial : ℚ)) hnat
  show ((rayPoly N D J).natDegree.factorial : ℚ) * (rayPoly N D J).leadingCoeff ≤
    ((rayPoly N D I).natDegree.factorial : ℚ) * (rayPoly N D I).leadingCoeff
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hlc (by positivity)

end Work.BW

end

/- SOURCE: Submission.Work.BW.OnGPrime_iff -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- The product of all the cone coordinates: `∏_i X_{i,0} · ∏_i X_{i+1,1}`.  Its non-vanishing
at a point is exactly `OnG N` at that point. -/
noncomputable def coneProd (N : ℕ) : MR N :=
  (∏ i : Fin (N + 1), MvPolynomial.X (i, 0)) * (∏ i : Fin N, MvPolynomial.X (i.succ, 1))

lemma aeval_coneProd {N : ℕ} (x : Fin (N + 1) × Fin 2 → ℂ) :
    MvPolynomial.aeval x (coneProd N) =
      (∏ i : Fin (N + 1), x (i, 0)) * (∏ i : Fin N, x (i.succ, 1)) := by
  simp [coneProd]

/-- For a prime `p`, meeting the cone over `G = G_a × G_m^N` is the same as avoiding all the
cone coordinates `X_{i,0}` (`i : Fin (N+1)`) and `X_{i,1}` (`i ≥ 1`, i.e. `i = j.succ`).

The forward implication is immediate: if `X_{i,j} ∈ p ≤ ptIdeal x` then `X_{i,j}(x) = 0`, contrary
to `OnG N x`.  For the converse, note that `V(p)` is an irreducible closed subset of the affine
space which is not contained in `V(∏ X_{ij} ∩ cone coords)` (otherwise `p` would contain the product
and hence one factor, as `p` is prime); hence `V(p)` meets the open set of points with all cone
coordinates nonzero, and such a point `x` satisfies `p ≤ vanishingIdeal {x} = ptIdeal x` by the
Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, using `p` prime). -/
theorem OnGPrime_iff {N : ℕ} (p : Ideal (MR N)) (hp : p.IsPrime) :
    OnGPrime N p ↔
      (∀ i : Fin (N + 1), MvPolynomial.X (i, 0) ∉ p) ∧
        (∀ i : Fin N, MvPolynomial.X (i.succ, 1) ∉ p) := by
  constructor
  · rintro ⟨x, hx, hle⟩
    -- every cone coordinate vanishing on `V(p)` forces a zero coordinate of `x`
    have key : ∀ v : Fin (N + 1) × Fin 2, MvPolynomial.X v ∈ p → x v = 0 := by
      intro v hv
      have h1 : MvPolynomial.X v ∈ ptIdeal N x := hle hv
      have h2 : MvPolynomial.eval x (MvPolynomial.X v) = 0 := by
        simpa [ptIdeal] using h1
      simpa using h2
    constructor
    · intro i hi
      have hxi : x (i, 0) = 0 := key (i, 0) hi
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
      · rw [h] at hxi
        exact hx.1 hxi
      · rw [h] at hxi
        exact (hx.2 j).1 hxi
    · intro i hi
      exact (hx.2 i).2 (key (i.succ, 1) hi)
  · rintro ⟨hX0, hX1⟩
    haveI := hp
    -- the product of the cone coordinates is not in the prime ideal `p`
    have hF : coneProd N ∉ p := by
      intro hc
      have hc' : (∏ i : Fin (N + 1), MvPolynomial.X (i, 0)) *
          (∏ i : Fin N, MvPolynomial.X (i.succ, 1)) ∈ p := by
        simpa [coneProd] using hc
      rcases hp.mem_or_mem hc' with h1 | h2
      · rw [Ideal.IsPrime.prod_mem_iff] at h1
        obtain ⟨i, -, hi⟩ := h1
        exact hX0 i hi
      · rw [Ideal.IsPrime.prod_mem_iff] at h2
        obtain ⟨i, -, hi⟩ := h2
        exact hX1 i hi
    -- Nullstellensatz: if the whole of `V(p)` were a zero of that product, the product would
    -- lie in `p`; hence some point of `V(p)` has all cone coordinates nonzero
    have hex : ∃ x ∈ MvPolynomial.zeroLocus ℂ p, MvPolynomial.aeval x (coneProd N) ≠ 0 := by
      by_contra hcon
      have hmem : coneProd N ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        by_contra hxne
        exact hcon ⟨x, hx, hxne⟩
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := ℂ) (K := ℂ) p] at hmem
      exact hF hmem
    obtain ⟨x, hx, hFx⟩ := hex
    have hFx' : (∏ i : Fin (N + 1), x (i, 0)) * (∏ i : Fin N, x (i.succ, 1)) ≠ 0 := by
      rw [← aeval_coneProd x]
      exact hFx
    obtain ⟨hne1, hne2⟩ := mul_ne_zero_iff.mp hFx'
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro h
      exact hne1 (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (N + 1))) h)
    · intro i
      exact ⟨fun h => hne1 (Finset.prod_eq_zero (Finset.mem_univ i.succ) h),
        fun h => hne2 (Finset.prod_eq_zero (Finset.mem_univ i) h)⟩
    · intro f hf
      have h1 : MvPolynomial.eval x f = 0 := by
        have := (MvPolynomial.mem_zeroLocus_iff.mp hx) f hf
        simpa using this
      simpa [ptIdeal] using h1

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.finite_extension_domain_height -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Heights, quotient dimensions and Krull dimension for a finite (integral) extension of domains

Let `C ⊆ S` be an extension of commutative rings such that `S` is a finite `C`-module (hence
integral over `C`), `C → S` is injective (`FaithfulSMul`), `C` and `S` are domains and `C` is
integrally closed.  Then:

* `ht J = ht (J ∩ C)` for every prime `J` of `S`;
* `dim (S ⧸ J) = dim (C ⧸ (J ∩ C))` for every prime `J` of `S`;
* `dim S = dim C`.

The size of the primes is controlled by the two Cohen–Seidenberg properties of the integral
extension `C → S`.  Incomparability (`Ideal.IsIntegral.comap_lt_comap`) says that
`Spec S → Spec C`, `J ↦ J ∩ C`, is strictly monotone; this immediately gives
`ht J ≤ ht (J ∩ C)`, and (with `Order.krullDim_le_of_strictMono`) half of the dimension formula.
The reverse inequalities come from lying over together with going up (which hold for *every*
integral extension, `Ideal.exists_ltSeries_of_hasGoingUp`) and from going down, which for an
integral extension of domains requires the base to be integrally closed
(`Ideal.exists_ltSeries_of_hasGoingDown`, Matsumura 13.B Th. 19).

The general auxiliary statements are isolated below since they are the reusable content:
`ringKrullDim_eq_of_isIntegral_of_injective` (an injective integral extension preserves the Krull
dimension, no openness/normality assumption), and `Ideal.height_eq_height_under_of_hasGoingDown`
(heights of primes are preserved under an integral extension with going down).
-/

set_option linter.style.haveILetI false

namespace Work.BW.RB

open Order

/-! ### An injective integral extension preserves the Krull dimension

Incomparability gives `dim S ≤ dim C`, while lying over and going up lift any chain of primes of
`C` to a chain of the same length in `S`, giving `dim C ≤ dim S`. -/
theorem ringKrullDim_eq_of_isIntegral_of_injective {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim B = ringKrullDim A := by
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim, ringKrullDim]
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
      (fun p q h => Ideal.IsIntegral.comap_lt_comap h)
  · rw [ringKrullDim, ringKrullDim]
    apply iSup_le
    intro p
    -- lying over: produce a prime of `B` above the first element of the chain
    have hker : Ideal.under A (⊥ : Ideal B) ≤ p.head.asIdeal := by
      show RingHom.ker (algebraMap A B) ≤ _
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap A B)).mp hinj]
      exact bot_le
    obtain ⟨Q, -, hQprime, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B)
        p.head.asIdeal (⊥ : Ideal B) hker
    haveI : Q.IsPrime := hQprime
    haveI : Q.LiesOver p.head.asIdeal := ⟨hQu.symm⟩
    -- going up lifts the whole chain
    obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp p Q
    calc (↑p.length : WithBot ℕ∞) = ↑L.length := by rw [hlen]
      _ ≤ krullDim (PrimeSpectrum B) :=
        le_iSup (fun q : LTSeries (PrimeSpectrum B) => (↑q.length : WithBot ℕ∞)) L

/-! ### Primes have the same height as their contraction

Incomparability gives `ht J ≤ ht (J ∩ C)`; going down lifts a chain of primes below `J ∩ C` to a
chain of primes below `J` of the same length, giving the reverse inequality. -/
theorem Ideal.height_eq_height_under_of_hasGoingDown {C S : Type*} [CommRing C] [CommRing S]
    [Algebra C S] [Algebra.IsIntegral C S] [Algebra.HasGoingDown C S] (J : Ideal S)
    [hJ : J.IsPrime] : J.height = (J.under C).height := by
  have hsm : StrictMono (PrimeSpectrum.comap (algebraMap C S)) :=
    fun p q h => Ideal.IsIntegral.comap_lt_comap h
  have hJh : J.height = Order.height (⟨J, hJ⟩ : PrimeSpectrum S) :=
    PrimeSpectrum.height_eq_orderHeight (⟨J, hJ⟩ : PrimeSpectrum S)
  have hJuh : (J.under C).height =
      Order.height (PrimeSpectrum.comap (algebraMap C S) ⟨J, hJ⟩) :=
    PrimeSpectrum.height_eq_orderHeight (PrimeSpectrum.comap (algebraMap C S) ⟨J, hJ⟩)
  refine le_antisymm ?_ ?_
  · rw [hJh, hJuh]
    exact Order.height_le_height_apply_of_strictMono _ hsm _
  · rw [hJh, hJuh]
    refine Order.height_le ?_
    intro p hp
    have hlast : p.last.asIdeal = J.under C := congrArg PrimeSpectrum.asIdeal hp
    haveI : J.LiesOver p.last.asIdeal := by rw [hlast]; exact Ideal.over_under J
    obtain ⟨L, hLlen, hLlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown p J
    calc (p.length : ℕ∞) = (L.length : ℕ∞) := by rw [hLlen]
      _ ≤ Order.height L.last := Order.length_le_height_last
      _ = Order.height (⟨J, hJ⟩ : PrimeSpectrum S) := by rw [hLlast]

/-! ### The main statement -/
theorem finite_extension_domain_height {C S : Type*} [CommRing C] [CommRing S] [Algebra C S]
    [Module.Finite C S] [FaithfulSMul C S] [IsDomain C] [IsDomain S] [IsIntegrallyClosed C] :
    (∀ (J : Ideal S) [J.IsPrime], J.height = (J.under C).height) ∧
    (∀ (J : Ideal S) [J.IsPrime], ringKrullDim (S ⧸ J) = ringKrullDim (C ⧸ J.under C)) ∧
    ringKrullDim S = ringKrullDim C := by
  -- `S` is a finite, hence integral, `C`-module.
  haveI : Algebra.IsIntegral C S := Algebra.IsIntegral.of_finite C S
  -- `C` integrally closed makes the integral extension `C ⊆ S` satisfy going down.
  haveI : Algebra.HasGoingDown C S := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · -- heights of primes
    intro J hJ
    exact Ideal.height_eq_height_under_of_hasGoingDown (C := C) (S := S) J
  · -- dimensions of the residues: `C ⧸ (J ∩ C) → S ⧸ J` is injective and integral
    intro J hJ
    have hinj : Function.Injective (algebraMap (C ⧸ J.under C) (S ⧸ J)) :=
      FaithfulSMul.algebraMap_injective _ _
    exact ringKrullDim_eq_of_isIntegral_of_injective (A := C ⧸ J.under C) (B := S ⧸ J) hinj
  · -- total dimension
    exact ringKrullDim_eq_of_isIntegral_of_injective (FaithfulSMul.algebraMap_injective C S)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.mvpoly_local_regSeq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Block A5c: a full-length regular sequence in `ℂ[σ]_𝔪`

For a maximal ideal `𝔪` of `ℂ[σ]`, the local ring `ℂ[σ]_𝔪` is a regular local ring of
dimension `|σ|`: the residue class field is `ℂ`, the maximal ideal is generated by the
`|σ|` elements `X_v - x_v` (where `x : σ → ℂ` is the point cut out by `𝔪`, so that
`𝔪 = MvPolynomial.vanishingIdeal ℂ {x}`), and these form a regular sequence.

The proof is elementary and avoids any structural theory of the quotient ring:

* `X_n - C r` is a nonzerodivisor of `MvPolynomial σ R` for any commutative ring `R`
  (monic in `X_n`, proved here directly through coefficients).
* Let `subst_A` be the `ℂ`-algebra endomorphism substituting `X_v ↦ a v` for `v ∈ A` and
  fixing the other variables.  Then `I_A := span (X_v - C (a v) : v ∈ A)` is exactly the
  kernel of `subst_A`: one inclusion is clear, and `q - subst_A q ∈ I_A` for all `q`
  (check by induction on `q`), so `subst_A q = 0 ⟹ q ∈ I_A`.
* Hence for `u ∉ A` the element `X_u - C (a u)` is a nonzerodivisor modulo `I_A`: from
  `q * (X_u - C (a u)) ∈ I_A` and `subst_A (X_u - C (a u)) = X_u - C (a u)` we get
  `subst_A q = 0`, i.e. `q ∈ I_A`.

This gives weak regularity of the translated variables in any order (for a `Nodup` list),
which localizes to a regular sequence in `ℂ[σ]_𝔪` by
`RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalization_of_mem`.

The Krull dimension bound is Krull's height theorem plus `ringKrullDim` of a polynomial ring.
-/

namespace Work.BW

open MvPolynomial

/-- The linear polynomial `X v - C (a v)`. -/
noncomputable def XsubC {σ : Type*} (a : σ → ℂ) (v : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.X v - MvPolynomial.C (a v)

@[simp] lemma XsubC_apply {σ : Type*} (a : σ → ℂ) (v : σ) :
    XsubC a v = MvPolynomial.X v - MvPolynomial.C (a v) := rfl

variable {σ : Type*}

/-- `X n - C r` is a nonzerodivisor of `MvPolynomial σ R`. -/
lemma isSMulRegular_X_sub_C {R : Type*} [CommRing R] (n : σ) (r : R) :
    IsSMulRegular (MvPolynomial σ R) (MvPolynomial.X n - MvPolynomial.C r) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro P hP
  have hP' : (MvPolynomial.X n - MvPolynomial.C r) * P = 0 := by
    simpa [smul_eq_mul] using hP
  by_contra hP0
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hP0 (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨m, hm, hmsup⟩ := Finset.exists_mem_eq_sup P.support hne (fun k => k n)
  have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hnotmem : (Finsupp.single n 1 + m) ∉ P.support := by
    intro hmem
    have hle := Finset.le_sup (f := fun k : σ →₀ ℕ => k n) hmem
    rw [hmsup] at hle
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  have hzero : P.coeff (Finsupp.single n 1 + m) = 0 := by
    rwa [MvPolynomial.notMem_support_iff] at hnotmem
  have hkey : ((MvPolynomial.X n - MvPolynomial.C r) * P).coeff (Finsupp.single n 1 + m)
      = P.coeff m := by
    rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_C_mul,
      hzero, mul_zero, sub_zero]
  rw [hP'] at hkey
  simp only [MvPolynomial.coeff_zero] at hkey
  exact hcoeff hkey.symm

/-- The `ℂ`-algebra endomorphism substituting `X_v ↦ C (a v)` for `v ∈ A` and fixing all
other variables. -/
noncomputable def substSet {σ : Type*} (A : Set σ) (a : σ → ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := by
  classical
  exact MvPolynomial.aeval fun v => if v ∈ A then MvPolynomial.C (a v) else MvPolynomial.X v

lemma substSet_X_of_mem (A : Set σ) (a : σ → ℂ) {v : σ} (hv : v ∈ A) :
    substSet A a (MvPolynomial.X v) = MvPolynomial.C (a v) := by
  classical
  simp [substSet, hv]

lemma substSet_X_of_notMem (A : Set σ) (a : σ → ℂ) {v : σ} (hv : v ∉ A) :
    substSet A a (MvPolynomial.X v) = MvPolynomial.X v := by
  classical
  simp [substSet, hv]

lemma substSet_C (A : Set σ) (a : σ → ℂ) (r : ℂ) :
    substSet A a (MvPolynomial.C r) = MvPolynomial.C r := by
  classical
  simp [substSet]

/-- `X u - C (a u)` is fixed by `subst_A` when `u ∉ A`. -/
lemma substSet_XsubC_of_notMem (A : Set σ) (a : σ → ℂ) {u : σ} (hu : u ∉ A) :
    substSet A a (XsubC a u) = XsubC a u := by
  rw [XsubC_apply, map_sub, substSet_X_of_notMem A a hu, substSet_C, ← XsubC_apply]

/-- `X u - C (a u)` is killed by `subst_A` when `u ∈ A`. -/
lemma substSet_XsubC_of_mem (A : Set σ) (a : σ → ℂ) {u : σ} (hu : u ∈ A) :
    substSet A a (XsubC a u) = 0 := by
  rw [XsubC_apply, map_sub, substSet_X_of_mem A a hu, substSet_C, sub_self]

/-- The ideal spanned by the translated variables over `A`. -/
noncomputable def transIdeal (A : Set σ) (a : σ → ℂ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (XsubC a '' A)

lemma XsubC_mem_transIdeal (A : Set σ) (a : σ → ℂ) {v : σ} (hv : v ∈ A) :
    XsubC a v ∈ transIdeal A a :=
  Ideal.subset_span ⟨v, hv, rfl⟩

/-- `q` and `subst_A q` differ by an element of the ideal `(X_v - C (a v) : v ∈ A)`. -/
lemma self_sub_substSet_mem (A : Set σ) (a : σ → ℂ) (q : MvPolynomial σ ℂ) :
    q - substSet A a q ∈ transIdeal A a := by
  classical
  refine MvPolynomial.induction_on
    (motive := fun q => q - substSet A a q ∈ transIdeal A a) q ?_ ?_ ?_
  · intro r
    rw [substSet_C, sub_self]
    exact Ideal.zero_mem _
  · intro p q hp hq
    have hsplit : p + q - substSet A a (p + q) =
        (p - substSet A a p) + (q - substSet A a q) := by
      rw [map_add]; abel
    rw [hsplit]
    exact Ideal.add_mem _ hp hq
  · intro p n hp
    have hsplit : p * MvPolynomial.X n - substSet A a (p * MvPolynomial.X n) =
        (p - substSet A a p) * MvPolynomial.X n +
          substSet A a p * (MvPolynomial.X n - substSet A a (MvPolynomial.X n)) := by
      rw [map_mul]; ring
    rw [hsplit]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    by_cases hn : n ∈ A
    · rw [substSet_X_of_mem A a hn]
      simpa [XsubC] using XsubC_mem_transIdeal A a hn
    · rw [substSet_X_of_notMem A a hn, sub_self]
      exact Ideal.zero_mem _

/-- The ideal `(X_v - C (a v) : v ∈ A)` is contained in the kernel of `subst_A`. -/
lemma transIdeal_le_ker_substSet (A : Set σ) (a : σ → ℂ) :
    transIdeal A a ≤ RingHom.ker (substSet A a).toRingHom := by
  rw [transIdeal, Ideal.span_le]
  rintro _ ⟨v, hv, rfl⟩
  simpa [RingHom.mem_ker] using substSet_XsubC_of_mem A a hv

lemma substSet_eq_zero_iff_mem (A : Set σ) (a : σ → ℂ) (q : MvPolynomial σ ℂ) :
    substSet A a q = 0 ↔ q ∈ transIdeal A a := by
  constructor
  · intro h
    have := self_sub_substSet_mem A a q
    rwa [h, sub_zero] at this
  · intro hq
    have := transIdeal_le_ker_substSet A a hq
    simpa [RingHom.mem_ker] using this

/-- **Key step.** For `u ∉ A`, the element `X_u - C (a u)` is a nonzerodivisor modulo
`(X_v - C (a v) : v ∈ A)`. -/
lemma isSMulRegular_quot_transIdeal (A : Set σ) (a : σ → ℂ) {u : σ} (hu : u ∉ A) :
    IsSMulRegular (MvPolynomial σ ℂ ⧸ transIdeal A a) (XsubC a u) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro q hq
  have hq' : XsubC a u * q ∈ transIdeal A a := by
    simpa [smul_eq_mul] using hq
  have h0 : substSet A a (XsubC a u * q) = 0 := (substSet_eq_zero_iff_mem A a _).mpr hq'
  rw [map_mul, substSet_XsubC_of_notMem A a hu] at h0
  have hq0 : substSet A a q = 0 :=
    IsSMulRegular.right_eq_zero_of_smul
      (isSMulRegular_X_sub_C (R := ℂ) u (a u)) (by simpa [XsubC, smul_eq_mul] using h0)
  exact (substSet_eq_zero_iff_mem A a q).mp hq0

/-- **Weak regularity.** For a `Nodup` list `l`, the translated variables `X_v - C (a v)`
form a weakly regular sequence in `ℂ[σ]`, in the order of `l`. -/
lemma isWeaklyRegular_list (a : σ → ℂ) (l : List σ) (hl : l.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ ℂ) (l.map (XsubC a)) := by
  classical
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  intro i
  have hi' : (i : ℕ) < l.length := by simpa using i.isLt
  set A : Set σ := {v | v ∈ l.take (i : ℕ)} with hA
  have hmem : l[i] ∉ A := by
    rw [hA]
    intro hmem
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hmem
    have hjlt : j < i := by
      have h1 : j < (l.take (i : ℕ)).length := hj
      rw [List.length_take] at h1
      omega
    have hjlen : j < l.length := lt_of_lt_of_le hjlt (le_of_lt hi')
    have hji' : l[j] = l[i] := by
      rw [← List.getElem_take (xs := l) (j := (i : ℕ)) (i := j) (h := hj)]
      exact hji
    have hji'' : j = i :=
      (List.Nodup.getElem_inj_iff (i := j) (j := i) hl (hi := hjlen) (hj := hi')).mp hji'
    omega
  have htake : List.take (i : ℕ) (l.map (XsubC a)) = (l.take (i : ℕ)).map (XsubC a) :=
    (List.map_take).symm
  have hofList : Ideal.ofList (List.take (i : ℕ) (l.map (XsubC a))) = transIdeal A a := by
    show Ideal.span {r | r ∈ List.take (i : ℕ) (l.map (XsubC a))} = transIdeal A a
    rw [htake, transIdeal, hA]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  have hquot : Ideal.ofList (List.take (i : ℕ) (l.map (XsubC a))) •
      (⊤ : Submodule (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) = transIdeal A a := by
    rw [hofList, transIdeal, Ideal.smul_eq_mul, Ideal.mul_top]
  have hget : (l.map (XsubC a))[i] = XsubC a l[i] := List.getElem_map ..
  rw [hquot, hget]
  exact isSMulRegular_quot_transIdeal A a hmem

/-- Block A5c. At a maximal ideal `𝔪` of `ℂ[σ]`, the local ring has a regular sequence of
length `|σ|` (the `X_v − x_v`, after a translation) and Krull dimension `≤ |σ|` (Krull's height
bound, `Ideal.height_le_spanRank_toENat`). -/
theorem mvpoly_local_regSeq {σ : Type*} [Fintype σ] (𝔪 : Ideal (MvPolynomial σ ℂ))
    [𝔪.IsMaximal] :
    (∃ rs : List (Localization.AtPrime 𝔪), rs.length = Fintype.card σ ∧
      (∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) rs) ∧
    ringKrullDim (Localization.AtPrime 𝔪) ≤ Fintype.card σ := by
  classical
  obtain ⟨x, hx⟩ :=
    MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (K := ℂ) (I := 𝔪) ‹𝔪.IsMaximal›
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ ℂ)
      ((Finset.univ.toList : List σ).map (XsubC x)) :=
    isWeaklyRegular_list x Finset.univ.toList (Finset.nodup_toList _)
  have hmem : ∀ r ∈ (Finset.univ.toList : List σ).map (XsubC x), r ∈ 𝔪 := by
    intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp [XsubC]
  refine ⟨⟨List.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime 𝔪))
      ((Finset.univ.toList : List σ).map (XsubC x)), ?_, ?_, ?_⟩, ?_⟩
  · simp [List.length_map, Finset.length_toList, Finset.card_univ]
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔪) 𝔪 r).mpr
      (hmem r hr)
  · exact RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalization_of_mem
      (Localization.AtPrime 𝔪) 𝔪 hreg hmem
  · have h1 : ringKrullDim (Localization.AtPrime 𝔪) = ((𝔪.height : ℕ∞) : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪)
    have h2 : ((𝔪.height : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℂ) :=
      𝔪.height_le_ringKrullDim_of_isPrime
    have h3 : ringKrullDim (MvPolynomial σ ℂ) = ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp [Nat.card_eq_fintype_card]
    calc ringKrullDim (Localization.AtPrime 𝔪) = ((𝔪.height : ℕ∞) : WithBot ℕ∞) := h1
      _ ≤ ringKrullDim (MvPolynomial σ ℂ) := h2
      _ = ((Fintype.card σ : ℕ) : WithBot ℕ∞) := h3

end Work.BW

end

/- SOURCE: Submission.Work.BW.ass_quot_reg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped Pointwise

/-- If `x` is an `M`-regular element in the maximal ideal of a Noetherian local ring `A` and `M`
is finitely generated, then every associated prime `p` of `M` lies in an associated prime `q` of
`M ⧸ xM` up to `x`: there is `q ∈ Ass(M ⧸ xM)` with `p + (x) ⊆ q`.

(State it in `namespace Work.BW`; only `Mathlib` is needed.)

Proof sketch. Take `N := (0 :_M p) = {m | ∀ a ∈ p, a • m = 0}`, a submodule of `M`. By
`isAssociatedPrime_iff` (Noetherian) `p = ann(x₀)` for some `x₀ ≠ 0`, so `N ∋ x₀` and `N ≠ 0`.
First `N ∩ xM = xN`: given `y ∈ N ∩ xM`, write `y = x • m`; for `a ∈ p`,
`x • (a • m) = a • (x • m) = a • y = 0`, hence `a • m = 0` because `IsSMulRegular M x`; so
`m ∈ N` and `y ∈ xN`. If `N = xN = Ideal.span {x} • N`, then Nakayama
(`Submodule.eq_bot_of_le_smul_of_le_jacobson_bot`, using `x ∈ m = (⊥ : Ideal A).jacobson`)
forces `N = ⊥`, contradiction. Hence there is `y ∈ N` with `y ∉ xM`, and the class
`ȳ ∈ M ⧸ xM` is nonzero and killed by `p` and by `x`. Apply
`exists_le_isAssociatedPrime_of_isNoetherianRing` to `ȳ` to get `q ∈ Ass(M ⧸ xM)` with
`(⊥ : Submodule A (M ⧸ xM)).colon {ȳ} ≤ q`; since `p ⊔ Ideal.span {x} ≤ ann(ȳ) = colon ⊥ {ȳ}`,
this is the desired `q`. -/
theorem ass_quot_reg {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) (hxreg : IsSMulRegular M x)
    (p : Ideal A) (hp : p ∈ associatedPrimes A M) :
    ∃ q ∈ associatedPrimes A (QuotSMulTop x M), p ⊔ Ideal.span {x} ≤ q := by
  -- `p = ann x₀` for some `x₀ ≠ 0` (Noetherian case of the associated prime characterization).
  obtain ⟨hpprime, x₀, hx₀p⟩ := (isAssociatedPrime_iff (R := A) (M := M)).mp hp
  have hx₀mem : ∀ a ∈ p, a • x₀ = 0 := by
    intro a ha
    have : a ∈ (⊥ : Submodule A M).colon {x₀} := hx₀p ▸ ha
    simpa using this
  have hx₀ne : x₀ ≠ 0 := by
    rintro rfl
    rw [Submodule.colon_singleton_zero] at hx₀p
    exact hpprime.ne_top hx₀p
  -- The `p`-torsion submodule `N = (0 :_M p)`.
  let N : Submodule A M :=
    { carrier := {m | ∀ a ∈ p, a • m = 0}
      zero_mem' := by intro a _; simp
      add_mem' := by intro m n hm hn a ha; rw [smul_add, hm a ha, hn a ha, add_zero]
      smul_mem' := by intro r m hm a ha; rw [smul_comm, hm a ha, smul_zero] }
  have hNmem : ∀ m : M, m ∈ N ↔ ∀ a ∈ p, a • m = 0 := fun m => Iff.rfl
  have hx₀N : x₀ ∈ N := by rw [hNmem]; exact hx₀mem
  -- Nakayama: `N` cannot satisfy `N = span {x} • N`.
  have hjac : Ideal.span {x} ≤ (⊥ : Ideal A).jacobson :=
    le_trans ((Ideal.span_singleton_le_iff_mem _).mpr hx) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have key : ¬ (N ≤ Ideal.span {x} • N) := by
    intro hle
    have hbot : N = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) N
        (IsNoetherian.noetherian N) hle hjac
    refine hx₀ne ?_
    simpa [hbot] using hx₀N
  -- Hence `N ⊄ xM`, and regular multiplication by `x` gives `N ≤ xN` from `N ≤ xM`.
  have hnotle : ¬ (N ≤ x • (⊤ : Submodule A M)) := by
    intro h
    apply key
    rw [Submodule.ideal_span_singleton_smul]
    intro y hy
    have hy' : y ∈ x • (⊤ : Submodule A M) := h hy
    obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists y x ⊤).mp hy'
    refine (Submodule.mem_smul_pointwise_iff_exists y x N).mpr ⟨b, ?_, hb⟩
    rw [hNmem]
    intro a ha
    have h1 : a • y = 0 := (hNmem y).mp hy a ha
    have h2 : x • (a • b) = 0 := by rw [← smul_comm a x b, hb]; exact h1
    exact IsSMulRegular.right_eq_zero_of_smul hxreg h2
  obtain ⟨y, hyN, hyxM⟩ := SetLike.not_le_iff_exists.mp hnotle
  -- The class of `y` in `M ⧸ xM` is nonzero, hence lies under an associated prime `q`.
  let π : M →ₗ[A] (M ⧸ x • (⊤ : Submodule A M)) := Submodule.mkQ _
  have hπy_ne : π y ≠ 0 := by
    rw [Submodule.mkQ_apply]
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    exact hyxM h
  obtain ⟨q, hq, hqle⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing A (π y) hπy_ne
  have hy_ann : ∀ a ∈ p, a • y = 0 := (hNmem y).mp hyN
  -- `p` kills the class of `y`, and so does `x`; the colon is contained in `q`.
  refine ⟨q, hq, sup_le ?_ ?_⟩
  · intro a ha
    apply hqle
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    rw [show a • π y = π (a • y) from (π.map_smul a y).symm, hy_ann a ha, π.map_zero]
  · rw [Ideal.span_le]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    rw [ha]
    apply hqle
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    rw [show x • π y = π (x • y) from (π.map_smul x y).symm]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_smul_pointwise_iff_exists (x • y) x ⊤).mpr ⟨y, trivial, rfl⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.krullDim_quot_add_one_le_of_lt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

/-- Krull dimension drops by at least one when passing to a strictly larger ideal: if `p < q`
are ideals of a commutative ring and `p` is prime, then `dim (A ⧸ q) + 1 ≤ dim (A ⧸ p)`.

(State it in `namespace Work.BW`; only `Mathlib` is needed.)

Proof sketch: choose `x ∈ q \ p`, so that `x̄ = Ideal.Quotient.mk p x ≠ 0` is a nonzerodivisor on
the domain `A ⧸ p`. The quotient map `f = Ideal.Quotient.factor (le_of_lt h) : A ⧸ p →+* A ⧸ q`
is surjective and kills `x̄`, so
`ringKrullDim_succ_le_of_surjective f hf hx̄ hfx̄ : ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim (A ⧸ p)`
applies (that is the Krull dimension version of `dim R/r + 1 ≤ dim R` for a nonzerodivisor),
giving exactly the claim. -/
theorem krullDim_quot_add_one_le_of_lt {A : Type*} [CommRing A] {p q : Ideal A}
    (hp : p.IsPrime) (h : p < q) :
    ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim (A ⧸ p) := by
  -- `A ⧸ p` is a domain, so nonzero elements are nonzerodivisors
  haveI : p.IsPrime := hp
  -- pick `x ∈ q` with `x ∉ p`
  obtain ⟨x, hxq, hxp⟩ := SetLike.exists_of_lt h
  -- the quotient map `A ⧸ p →+* A ⧸ q` is surjective and kills `x̄ = mk p x`
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor (le_of_lt h))
    (Ideal.Quotient.factor_surjective _) (r := Ideal.Quotient.mk p x) ?_ ?_
  · -- `x̄ ≠ 0` in the domain `A ⧸ p`, hence a nonzerodivisor
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hx0 => hxp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
  · -- `x ∈ q` means `f x̄ = 0`
    rw [Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hxq

end Work.BW

end

/- SOURCE: Submission.Work.BW.regSeq_le_dim_of_ass -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `regSeq_le_dim_of_ass`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-- If `x` is `M`-regular, then `x` lies in no associated prime of `M` (Noetherian case):
the union of the associated primes of `M` is exactly the set of zero-divisors of `M`. -/
theorem not_mem_associatedPrimes_of_isSMulRegular {A : Type*} [CommRing A] [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {x : A} (hx : IsSMulRegular M x)
    {p : Ideal A} (hp : p ∈ associatedPrimes A M) : x ∉ p := by
  intro hxp
  have h := biUnion_associatedPrimes_eq_compl_regular A M
  have : x ∈ (⋃ q ∈ associatedPrimes A M, (q : Set A)) := Set.mem_iUnion₂.mpr ⟨p, hp, hxp⟩
  rw [h] at this
  exact this hx

/-- The induction of `regSeq_le_dim_of_ass`, in the form in which the induction hypothesis
can be applied to the quotient module `M ⧸ xM`. -/
private theorem bwLocal642_regSeq_le_dim_of_ass_aux {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] :
    ∀ (rs : List A), (∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal A) →
    ∀ (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M],
      RingTheory.Sequence.IsRegular M rs →
      ∀ p ∈ associatedPrimes A M, ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
  intro rs
  induction rs with
  | nil =>
    intro _ M _ _ _ _ p hp
    have hp' : p.IsPrime := (AssociatedPrimes.mem_iff.mp hp).isPrime
    rw [List.length_nil]
    push_cast
    exact zero_le_ringKrullDim_iff_nontrivial.mpr
      (Ideal.Quotient.nontrivial_iff.mpr hp'.ne_top)
  | cons x rest ih =>
    intro hrs M _ _ _ hreg p hp
    have hx_mem : x ∈ IsLocalRing.maximalIdeal A := hrs x List.mem_cons_self
    have hrest_mem : ∀ y ∈ rest, y ∈ IsLocalRing.maximalIdeal A :=
      fun y hy => hrs y (List.mem_cons_of_mem x hy)
    obtain ⟨hxreg, hreg'⟩ := (RingTheory.Sequence.isRegular_cons_iff M x rest).mp hreg
    -- some associated prime `q` of `M ⧸ xM` contains `p + (x)`
    obtain ⟨q, hq_ass, hle⟩ : ∃ q ∈ associatedPrimes A (QuotSMulTop x M),
        p ⊔ Ideal.span {x} ≤ q :=
      ass_quot_reg M hx_mem hxreg p hp
    -- induction hypothesis on `M ⧸ xM` and `rest`
    have ih' : ((rest.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q) :=
      ih hrest_mem (QuotSMulTop x M) hreg' q hq_ass
    -- `x ∉ p`, hence `p < q` and the dimension drops by one
    have hxp : x ∉ p := not_mem_associatedPrimes_of_isSMulRegular hxreg hp
    have hlt : p < q := by
      refine lt_of_lt_of_le ?_ hle
      refine lt_of_le_not_ge le_sup_left (fun h => hxp (h ?_))
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)
    have hdrop : ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim (A ⧸ p) :=
      krullDim_quot_add_one_le_of_lt (AssociatedPrimes.mem_iff.mp hp).isPrime hlt
    have h1 : ((rest.length : ℕ∞) : WithBot ℕ∞) + 1 ≤ ringKrullDim (A ⧸ p) :=
      le_trans (add_le_add ih' le_rfl) hdrop
    rw [List.length_cons]
    have hgoal : (((rest.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
        = ((rest.length : ℕ∞) : WithBot ℕ∞) + 1 := by
      push_cast
      rfl
    rw [hgoal]
    exact h1

/-- Block A5a (Matsumura 17.2, depth form without depth). If `M` has a regular sequence of
length `n` in the maximal ideal, every associated prime `p` of `M` has `n ≤ dim A/p`.
Induction on `n`: for `x` regular and `p ∈ Ass M`, `N = (0 :_M p)` meets `xM` in `xN ≠ N`
(Nakayama), so some `q ∈ Ass(M/xM)` contains `p + (x)`. -/
theorem regSeq_le_dim_of_ass {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] (rs : List A)
    (hrs : ∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal A) (hreg : RingTheory.Sequence.IsRegular M rs)
    (p : Ideal A) (hp : p ∈ associatedPrimes A M) :
    ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) :=
  bwLocal642_regSeq_le_dim_of_ass_aux rs hrs M hreg p hp

end Work.BW

end

/- SOURCE: Submission.Work.BW.regSeq_quotient -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `regSeq_quotient`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

open CategoryTheory CategoryTheory.Limits

section Aux

universe u

variable {R : Type u} [CommRing R] [Small.{u} R]

/-- One step of the long exact sequence of `Ext N · -`: if `Ext N M i` and `Ext N M (i+1)`
both vanish and `x` is `M`-regular, then `Ext N (M ⧸ xM) i` vanishes.  This is the `Ext`
long exact sequence of the short exact sequence `0 → M →ˣ M → M ⧸ xM → 0`. -/
private lemma bwLocal643_ext_subsingleton_quotSMulTop {X M : ModuleCat.{u} R} {x : R}
    (hx : IsSMulRegular (↥M) x) {i : ℕ}
    (h1 : Subsingleton (CategoryTheory.Abelian.Ext X M i))
    (h2 : Subsingleton (CategoryTheory.Abelian.Ext X M (i + 1))) :
    Subsingleton (CategoryTheory.Abelian.Ext X (ModuleCat.of R (QuotSMulTop x (↥M))) i) := by
  have hS : (M.smulShortComplex x).ShortExact := hx.smulShortComplex_shortExact
  have hzero1 : IsZero (AddCommGrpCat.of (CategoryTheory.Abelian.Ext X M i) : AddCommGrpCat) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr h1
  have hzero2 : IsZero (AddCommGrpCat.of (CategoryTheory.Abelian.Ext X M (i + 1)) : AddCommGrpCat) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr h2
  have key : IsZero
      (AddCommGrpCat.of (CategoryTheory.Abelian.Ext X (M.smulShortComplex x).X₃ i) : AddCommGrpCat) :=
    ShortComplex.Exact.isZero_of_both_zeros
      (CategoryTheory.Abelian.Ext.covariant_sequence_exact₃' X hS i (i + 1) rfl)
      (hzero1.eq_zero_of_src _) (hzero2.eq_zero_of_tgt _)
  change Subsingleton (CategoryTheory.Abelian.Ext X (M.smulShortComplex x).X₃ i)
  exact AddCommGrpCat.subsingleton_of_isZero key

/-- Vanishing of `Ext N · n` is invariant under isomorphism in the second variable. -/
private lemma bwLocal643_subsingleton_ext_iso {X Y Y' : ModuleCat.{u} R} (e : Y ≅ Y') (n : ℕ) :
    Subsingleton (CategoryTheory.Abelian.Ext X Y n) ↔
      Subsingleton (CategoryTheory.Abelian.Ext X Y' n) := by
  have key : Subsingleton ↥((CategoryTheory.Abelian.extFunctorObj X n).obj Y) ↔
      Subsingleton ↥((CategoryTheory.Abelian.extFunctorObj X n).obj Y') := by
    have iso := (CategoryTheory.Abelian.extFunctorObj X n).mapIso e
    have hinj : Function.Injective (iso.hom.hom :
        ↥((CategoryTheory.Abelian.extFunctorObj X n).obj Y) →
        ↥((CategoryTheory.Abelian.extFunctorObj X n).obj Y')) :=
      AddCommGrpCat.mono_iff_injective _ |>.mp inferInstance
    have hsurj : Function.Surjective (iso.hom.hom :
        ↥((CategoryTheory.Abelian.extFunctorObj X n).obj Y) →
        ↥((CategoryTheory.Abelian.extFunctorObj X n).obj Y')) :=
      AddCommGrpCat.epi_iff_surjective _ |>.mp inferInstance
    constructor
    · intro h
      exact ⟨fun a b => by
        obtain ⟨a', rfl⟩ := hsurj a
        obtain ⟨b', rfl⟩ := hsurj b
        rw [h.allEq a' b']⟩
    · intro h
      exact ⟨fun a b => hinj (h.allEq _ _)⟩
  exact key

/-- Iterating the one-step lemma over a weakly regular sequence `f`: if `Ext N M k` vanishes
for all `k < n`, then `Ext N (M ⧸ (f)M) i` vanishes whenever `i + |f| < n`. -/
private lemma bwLocal643_ext_subsingleton_quotList (N : ModuleCat.{u} R) (f : List R) (M : ModuleCat.{u} R)
    (hwf : RingTheory.Sequence.IsWeaklyRegular ↥M f) (n : ℕ)
    (hn : ∀ k < n, Subsingleton (CategoryTheory.Abelian.Ext N M k)) :
    ∀ i, i + f.length < n →
      Subsingleton (CategoryTheory.Abelian.Ext N
        (ModuleCat.of R (↥M ⧸ (Ideal.ofList f • (⊤ : Submodule R ↥M)))) i) := by
  induction f generalizing M n with
  | nil =>
    intro i hi
    refine (bwLocal643_subsingleton_ext_iso (Submodule.quotEquivOfEqBot _ ?_).toModuleIso i).mpr ?_
    · simp
    · simpa using hn i (by simpa using hi)
  | cons a f' ih =>
    intro i hi
    rw [List.length_cons] at hi
    have hc := (RingTheory.Sequence.isWeaklyRegular_cons_iff (↥M) a f').mp hwf
    have hx : IsSMulRegular (↥M) a := hc.1
    have hwf' : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop a ↥M) f' := hc.2
    refine (bwLocal643_subsingleton_ext_iso
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner (↥M) a f').toModuleIso i).mpr ?_
    exact ih (ModuleCat.of R (QuotSMulTop a ↥M)) hwf' (n - 1)
      (fun k hk => bwLocal643_ext_subsingleton_quotSMulTop hx (hn k (by omega)) (hn (k + 1) (by omega)))
      i (by omega)

end Aux

/-- Block A5b. If `A` has a regular sequence of length `n` in `𝔪` and `f` is a regular
sequence in `𝔪`, then `A/(f)` has one of length `n − |f|`. Route: Mathlib's Rees
characterisation `ModuleCat.exists_isRegular_tfae` plus the long exact `Ext(A/𝔪, ·)` sequence
of `0 → A → A → A/xA → 0`, one element at a time. -/
theorem regSeq_quotient {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (rs f : List A) (hrs : ∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal A)
    (hreg : RingTheory.Sequence.IsRegular A rs) (hf : ∀ x ∈ f, x ∈ IsLocalRing.maximalIdeal A)
    (hfreg : RingTheory.Sequence.IsRegular A f) (hlen : f.length ≤ rs.length) :
    ∃ ss : List A, ss.length = rs.length - f.length ∧
      (∀ x ∈ ss, x ∈ IsLocalRing.maximalIdeal A) ∧
      RingTheory.Sequence.IsRegular (A ⧸ Ideal.span {x | x ∈ f}) ss := by
  set I : Ideal A := IsLocalRing.maximalIdeal A with hI
  let X : ModuleCat A := ModuleCat.of A (A ⧸ I)
  let M0 : ModuleCat A := ModuleCat.of A A
  have hsupp : Module.support A (↥X) = PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  -- Step 1: `Ext^i(A/𝔪, A) = 0` for `i < |rs|`, from Rees applied to the regular sequence `rs`.
  have hExtA : ∀ i < rs.length, Subsingleton (CategoryTheory.Abelian.Ext X M0 i) := by
    refine ModuleCat.subsingleton_ext_of_exists_isRegular I X hsupp.le M0 ?_ rs hrs ?_
    · rw [lt_top_iff_ne_top, ne_eq]
      intro h
      rw [hI] at h
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (by simpa using h)
    · exact hreg
  -- Step 2: iterate modulo `f`.
  have hwf : RingTheory.Sequence.IsWeaklyRegular ↥M0 f := hfreg.toIsWeaklyRegular
  have hExtM := bwLocal643_ext_subsingleton_quotList X f M0 hwf rs.length hExtA
  -- Step 3: identify `↥M0 ⧸ (f)·↥M0` with `A ⧸ (f)`.
  have hExtM' : ∀ i < rs.length - f.length,
      Subsingleton (CategoryTheory.Abelian.Ext X (ModuleCat.of A (A ⧸ Ideal.ofList f)) i) := by
    intro i hi
    have hi' : i + f.length < rs.length := by omega
    refine (bwLocal643_subsingleton_ext_iso (Submodule.quotEquivOfEq
      (Ideal.ofList f • (⊤ : Submodule A A)) (Ideal.ofList f) (by simp)).toModuleIso i).mp ?_
    exact hExtM i hi'
  -- Step 4: Rees, applied to `A ⧸ (f)`.
  have hJne : Ideal.ofList f ≠ ⊤ := by simpa using hfreg.top_ne_smul.symm
  have hnt : Nontrivial (A ⧸ Ideal.ofList f) :=
    Submodule.Quotient.nontrivial_iff.mpr (by simpa using hJne)
  haveI := hnt
  have hsmul : I • (⊤ : Submodule A (A ⧸ Ideal.ofList f)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    refine (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator ?_).symm
    rw [Ideal.annihilator_quotient, hI]
    exact le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal (Ideal.ofList f) hJne).symm
  obtain ⟨ss, hlen', hmem', hreg''⟩ :=
    ModuleCat.exists_isRegular_of_exists_subsingleton_ext I (rs.length - f.length)
      (ModuleCat.of A (A ⧸ Ideal.ofList f)) hsmul X hsupp hExtM'
  exact ⟨ss, hlen', fun x hx => hmem' x hx, hreg''⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.height_add_krullDim_quotient -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- In any preorder `α` and for any `x : α`, the height of `x` plus its coheight is at most the
Krull dimension of `α`. Indeed `krullDim α` is the supremum over all `a` of `height a + coheight a`
(`Order.krullDim_eq_iSup_height_add_coheight_of_nonempty`). -/
lemma height_add_coheight_le_krullDim {α : Type*} [Preorder α] (x : α) :
    ((Order.height x : ℕ∞) : WithBot ℕ∞) + ((Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤
      Order.krullDim α := by
  rw [@Order.krullDim_eq_iSup_height_add_coheight_of_nonempty α _ ⟨x⟩, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) x)

theorem height_add_krullDim_quotient {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (R ⧸ p) ≤ ringKrullDim R := by
  -- The primes of the quotient `R ⧸ p` correspond to the primes of `R` lying above `p`.
  let x : PrimeSpectrum R := ⟨p, ‹p.IsPrime›⟩
  have hset : PrimeSpectrum.zeroLocus (R := R) (p : Set R) = Set.Ici x := by
    ext q
    rw [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, SetLike.coe_subset_coe]
    exact PrimeSpectrum.asIdeal_le_asIdeal x q
  -- `dim (R ⧸ p)` is the coheight of `p` in `Spec R`.
  have hle : ringKrullDim (R ⧸ p) ≤ (↑(Order.coheight x) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici x, hset]
  -- `p.height` is the order-theoretic height of `p` in `Spec R`.
  have hpx : ((p.height : ℕ∞) : WithBot ℕ∞) = (↑(Order.height x) : WithBot ℕ∞) := by
    congr 1
    simpa [x] using (PrimeSpectrum.height_eq_orderHeight x)
  calc ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (R ⧸ p)
      ≤ ↑(Order.height x) + ↑(Order.coheight x) := add_le_add (le_of_eq hpx) hle
    _ ≤ ringKrullDim R := height_add_coheight_le_krullDim x

end Work.BW

end

/- SOURCE: Submission.Work.BW.unmixed_regSeq -/
section


/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `unmixed_regSeq`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-- `Ideal.ofList l` is the ideal generated by the entries of `l`. -/
private lemma bwLocal645_ofList_eq_span_set {R : Type*} [Semiring R] (l : List R) :
    Ideal.ofList l = Ideal.span {x | x ∈ l} := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [Ideal.ofList_cons, ih, ← Ideal.span_union]
    congr 1
    ext x
    simp [or_comm]

/-- Arithmetic: if `a + k ≤ n` in `ℕ∞` and `r + k = n`, then `a ≤ r`. -/
private lemma bwLocal645_enat_le_of_add_le {a : ℕ∞} {r k n : ℕ} (hk : r + k = n)
    (h : a + (k : ℕ∞) ≤ (n : ℕ∞)) : a ≤ (r : ℕ∞) := by
  have ha : a ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at h
    exact absurd h (not_le_of_gt (ENat.natCast_lt_top n))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ha
  rw [← hm, ← Nat.cast_add, ENat.natCast_le_natCast] at h
  rw [← hm, ENat.natCast_le_natCast]
  omega

/-- In `WithBot ℕ∞`, a natural `m` is at most `D + m` when `D ≠ ⊥`. -/
private lemma bwLocal645_natCast_le_add_of_ne_bot {D : WithBot ℕ∞} (hD : D ≠ ⊥) (m : ℕ) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ D + ((m : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hD
  rw [← hd, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_add_of_nonneg_left (zero_le : (0 : ℕ∞) ≤ d)

/-- The Krull dimension of a nontrivial quotient is not `bot`. -/
private lemma bwLocal645_ringKrullDim_quot_ne_bot {R : Type*} [CommRing R] {I : Ideal R} (h : I ≠ ⊤) :
    ringKrullDim (R ⧸ I) ≠ ⊥ := fun hbot =>
  (not_subsingleton_iff_nontrivial.mpr (Ideal.Quotient.nontrivial_iff.mpr h))
    (ringKrullDim_eq_bot_iff_subsingleton.mp hbot)

/-- Block A5d (Macaulay unmixedness at points of affine space, without Cohen–Macaulay theory).
In `ℂ[σ]_𝔪`, every associated prime of the quotient by a regular sequence `f` is minimal over
`(f)`. From A5a–A5c: `p ∈ Ass` has `ht p ≤ |f|`, while every prime containing `(f)` has height
`≥ |f|`. -/
theorem unmixed_regSeq {σ : Type*} [Fintype σ] (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (f : List (Localization.AtPrime 𝔪))
    (hf : ∀ x ∈ f, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) f)
    (p : Ideal (Localization.AtPrime 𝔪))
    (hp : p ∈ associatedPrimes (Localization.AtPrime 𝔪)
      (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f})) :
    p ∈ (Ideal.span {x | x ∈ f}).minimalPrimes := by
  haveI : IsNoetherianRing (Localization.AtPrime 𝔪) := inferInstance
  haveI : IsLocalRing (Localization.AtPrime 𝔪) := inferInstance
  haveI : Nontrivial (Localization.AtPrime 𝔪) := inferInstance
  have hp' : p.IsPrime := hp.1
  -- the ideal generated by `f` is contained in `p`
  have hle : Ideal.span {x | x ∈ f} ≤ p := by
    obtain ⟨y, hy⟩ := (isAssociatedPrime_iff (R := Localization.AtPrime 𝔪)
      (M := Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f}) (I := p)).mp hp |>.2
    rw [hy]
    intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hann : r ∈ Module.annihilator (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f}) := by
      rw [Ideal.annihilator_quotient]; exact hr
    exact (Module.mem_annihilator.mp hann) y
  -- nontriviality of the quotient
  have hIne : Ideal.span {x | x ∈ f} ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime 𝔪)).ne_top
      (Ideal.span_le.mpr hf)
  haveI hntI : Nontrivial (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f}) :=
    Ideal.Quotient.nontrivial_iff.mpr hIne
  -- A5c: a regular sequence of length `card σ`, plus the dimension bound
  obtain ⟨⟨rs, hrs_len, hrs_mem, hrs_reg⟩, hdimA⟩ := mvpoly_local_regSeq 𝔪
  -- B': dimension of the quotient by the regular sequence
  have hB : ringKrullDim (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f})
      + ((f.length : ℕ∞) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime 𝔪) := by
    simpa [bwLocal645_ofList_eq_span_set] using
      ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (R := Localization.AtPrime 𝔪) f hreg
  -- `|f| ≤ |rs|`
  have hDne : ringKrullDim (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f}) ≠ ⊥ := fun hbot =>
    (not_subsingleton_iff_nontrivial.mpr hntI) (ringKrullDim_eq_bot_iff_subsingleton.mp hbot)
  have hEne : ringKrullDim (Localization.AtPrime 𝔪) ≠ ⊥ := fun hbot =>
    (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial (Localization.AtPrime 𝔪)))
      (ringKrullDim_eq_bot_iff_subsingleton.mp hbot)
  have hrn : f.length ≤ rs.length := by
    have hstep : ((f.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime 𝔪) := by
      rw [← hB]
      exact bwLocal645_natCast_le_add_of_ne_bot hDne f.length
    have hstep' : ringKrullDim (Localization.AtPrime 𝔪)
        ≤ ((rs.length : ℕ∞) : WithBot ℕ∞) := by
      simpa [hrs_len] using hdimA
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp (hstep.trans hstep'))
  -- A5b: a regular sequence modulo `(f)`
  obtain ⟨ss, hss_len, hss_mem, hss_reg⟩ := regSeq_quotient rs f hrs_mem hrs_reg hf hreg hrn
  -- A5a: `dim A/p` is at least the length of that sequence
  have hC : ((ss.length : ℕ∞) : WithBot ℕ∞)
      ≤ ringKrullDim (Localization.AtPrime 𝔪 ⧸ p) :=
    regSeq_le_dim_of_ass (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f})
      ss hss_mem hss_reg p hp
  -- (A): height plus dimension of the quotient
  have hA : ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (Localization.AtPrime 𝔪 ⧸ p)
      ≤ ringKrullDim (Localization.AtPrime 𝔪) :=
    height_add_krullDim_quotient (R := Localization.AtPrime 𝔪) p
  -- hence `ht p ≤ |f|`
  have hpne : p ≠ ⊤ := hp'.ne_top
  haveI hntp : Nontrivial (Localization.AtPrime 𝔪 ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hpne
  have hDpne : ringKrullDim (Localization.AtPrime 𝔪 ⧸ p) ≠ ⊥ := fun hbot =>
    (not_subsingleton_iff_nontrivial.mpr hntp)
      (ringKrullDim_eq_bot_iff_subsingleton.mp hbot)
  have hple : p.height ≤ (f.length : ℕ∞) := by
    obtain ⟨dp, hdp⟩ := WithBot.ne_bot_iff_exists.mp hDpne
    obtain ⟨dI, hdI⟩ := WithBot.ne_bot_iff_exists.mp hDne
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hEne
    have hA' : p.height + dp ≤ e := by
      have h := hA
      rw [← hdp, ← he, ← WithBot.coe_add, WithBot.coe_le_coe] at h
      exact h
    have hB' : dI + (f.length : ℕ∞) = e := by
      have h := hB
      rw [← hdI, ← he, ← WithBot.coe_add, WithBot.coe_inj] at h
      exact h
    have hdim' : e ≤ (rs.length : ℕ∞) := by
      have h := hdimA
      rw [← he] at h
      have h3 : (e : WithBot ℕ∞) ≤ ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by simpa using h
      have h4 : e ≤ (Fintype.card σ : ℕ∞) := WithBot.coe_le_coe.mp h3
      rwa [← hrs_len] at h4
    have hC' : (ss.length : ℕ∞) ≤ dp := WithBot.coe_le_coe.mp (by rw [hdp]; exact hC)
    rw [hss_len] at hC'
    have hmain : p.height + ((rs.length - f.length : ℕ) : ℕ∞) ≤ (rs.length : ℕ∞) := by
      calc p.height + ((rs.length - f.length : ℕ) : ℕ∞) ≤ p.height + dp := by gcongr
        _ ≤ e := hA'
        _ ≤ (rs.length : ℕ∞) := hdim'
    exact bwLocal645_enat_le_of_add_le (by omega) hmain
  -- minimal primes over `(f)` have height `≥ |f|`
  have hIh : (f.length : ℕ∞) ≤ (Ideal.span {x | x ∈ f}).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun q hq => ?_
    have hq' : q.IsPrime := hq.isPrime
    have hIq : Ideal.span {x | x ∈ f} ≤ q := hq.le
    have hloc : RingTheory.Sequence.IsRegular (Localization.AtPrime q)
        (f.map (algebraMap (Localization.AtPrime 𝔪) (Localization.AtPrime q))) :=
      RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalization_of_mem
        (Localization.AtPrime q) q hreg.1 fun r hr => hIq (Ideal.subset_span hr)
    have heq := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular
      (R := Localization.AtPrime q)
      (f.map (algebraMap (Localization.AtPrime 𝔪) (Localization.AtPrime q))) hloc
    have hdimq : ringKrullDim (Localization.AtPrime q)
        = ((q.height : ℕ∞) : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)
    have hne' := bwLocal645_ringKrullDim_quot_ne_bot
      (R := Localization.AtPrime q) (I := Ideal.ofList
        (f.map (algebraMap (Localization.AtPrime 𝔪) (Localization.AtPrime q))))
      (by simpa [Ideal.mul_top] using hloc.top_ne_smul.symm)
    have hge : ((f.length : ℕ∞) : WithBot ℕ∞) ≤ ((q.height : ℕ∞) : WithBot ℕ∞) := by
      rw [← hdimq, ← heq]
      simpa [List.length_map] using bwLocal645_natCast_le_add_of_ne_bot hne' f.length
    exact WithBot.coe_le_coe.mp hge
  exact Ideal.mem_minimalPrimes_of_height_le hle (hple.trans hIh)

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.associatedPrimes_quotient_ofList_eq_minimalPrimes -/
section


namespace Work.BW.RB

/-- `Ideal.ofList l` is the ideal generated by the entries of `l`. -/
private lemma bwLocal646_ofList_eq_span_set {R : Type*} [Semiring R] (l : List R) :
    Ideal.ofList l = Ideal.span {x | x ∈ l} := by
  induction l with
  | nil => simp [Ideal.ofList_nil]
  | cons r rs ih =>
    rw [Ideal.ofList_cons, ih, ← Ideal.span_union]
    congr 1
    ext x
    simp

/-- **Associated primes of the quotient by a regular sequence in `ℂ[σ]_𝔪`.**

In the local ring `A = ℂ[σ]_𝔪` at a maximal ideal `𝔪` of a polynomial ring over `ℂ`, the associated
primes of `A ⧸ (f)` for a regular sequence `f` consisting of elements of the maximal ideal are
exactly the minimal primes over `(f)`.

The inclusion `⊆` (unmixedness / no embedded primes) is `Submission.Work.BW.unmixed_regSeq`, the
Macaulay unmixedness theorem in this local setting.  The reverse inclusion `⊇` is the general fact
that every minimal prime over the annihilator of a finitely generated module is an associated
prime (`Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes`), together with
`Module.annihilator R (R ⧸ I) = I`. -/
theorem associatedPrimes_quotient_ofList_eq_minimalPrimes {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (f : List (Localization.AtPrime 𝔪))
    (hmem : ∀ x ∈ f, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) f) :
    associatedPrimes (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ Ideal.ofList f)
      = (Ideal.ofList f).minimalPrimes := by
  have hof : Ideal.ofList f = Ideal.span {x | x ∈ f} := bwLocal646_ofList_eq_span_set f
  rw [hof]
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    exact Work.BW.unmixed_regSeq 𝔪 f hmem hreg p hp
  · intro p hp
    have hann : Module.annihilator (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ f}) = Ideal.span {x | x ∈ f} :=
      Ideal.annihilator_quotient
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      (Localization.AtPrime 𝔪) _ (by rwa [hann])

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.exists_mem_notMem_minimalPrimes -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

/-- Given a prime ideal `p` whose height strictly exceeds the height of every minimal
prime over `I`, there is an element of `p` lying in none of those minimal primes.

Proof: if every element of `p` lay in some minimal prime of `I`, then `p` would be
covered by the (finitely many, by Noetherianity) minimal primes of `I`, all of which
are prime. Prime avoidance then forces `p` to be contained in one minimal prime `Q`,
whence `p.height ≤ Q.height < p.height`, a contradiction. -/
theorem exists_mem_notMem_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I p : Ideal R} [p.IsPrime]
    (h : ∀ Q ∈ I.minimalPrimes, Q.height < p.height) :
    ∃ x ∈ p, ∀ Q ∈ I.minimalPrimes, x ∉ Q := by
  by_contra hcon
  push Not at hcon
  -- `hcon : ∀ x ∈ p, ∃ Q ∈ I.minimalPrimes, x ∈ Q`, so `p` is covered by the minimal primes.
  have hsub : (p : Set R) ⊆ ⋃ Q ∈ I.minimalPrimes, (Q : Set R) := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hcon x hx
    exact Set.mem_biUnion hQ hxQ
  -- Prime avoidance: `p` is contained in one of the (prime) minimal primes.
  obtain ⟨Q, hQ, hpQ⟩ := (Ideal.subset_union_prime_finite
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R I) (⊥ : Ideal R) (⊥ : Ideal R)
    (fun i hi _ _ => Ideal.IsMinimalPrime.isPrime hi)).mp hsub
  -- Monotonicity of height contradicts `Q.height < p.height`.
  exact absurd (lt_of_le_of_lt (Ideal.height_mono hpQ) (h Q hQ)) (lt_irrefl p.height)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.ge_height_ofList_append_singleton -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false
namespace Work.BW.RB

/-- **Adding one generator raises the height by at least one.**

Let `I = Ideal.ofList f` be an ideal all of whose minimal primes have height `k`, and let `x`
lie in none of them.  Then the ideal `I + (x) = Ideal.ofList (f ++ [x])` has height at least
`k + 1`.

Proof.  `Ideal.height` is the infimum of the heights of the minimal primes, so it suffices to
bound the height of an arbitrary minimal prime `P` of `J = Ideal.ofList (f ++ [x])` from below.
Since `I ≤ J ≤ P` there is a minimal prime `Q` of `I` with `Q ≤ P`; by hypothesis `Q.height = k`,
and `x ∈ P` (as `x` generates `J`) while `x ∉ Q`.  Hence `Q < P` is a strict inclusion of prime
ideals, and `Ideal.height_add_one_le_of_lt_of_isPrime` gives `k + 1 = Q.height + 1 ≤ P.height`. -/
theorem ge_height_ofList_append_singleton {R : Type*} [CommRing R] [IsNoetherianRing R]
    {f : List R} {x : R} {k : ℕ}
    (hminht : ∀ Q ∈ (Ideal.ofList f).minimalPrimes, Q.height = (k : ℕ∞))
    (hx : ∀ Q ∈ (Ideal.ofList f).minimalPrimes, x ∉ Q) :
    (k : ℕ∞) + 1 ≤ (Ideal.ofList (f ++ [x])).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP => ?_
  have hJP : Ideal.ofList (f ++ [x]) ≤ P := hP.le
  have hIP : Ideal.ofList f ≤ P := by
    rw [Ideal.ofList_append] at hJP
    exact le_trans le_sup_left hJP
  haveI : P.IsPrime := hP.isPrime
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
  have hxP : x ∈ P := hJP (Ideal.subset_span (by simp))
  have hxQ : x ∉ Q := hx Q hQ
  have hlt : Q < P := lt_of_le_of_ne hQP (fun he => hxQ (he ▸ hxP))
  haveI : Q.IsPrime := hQ.isPrime
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hminht Q hQ] at h
  exact h

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.exists_isRegular_ofList_le_prime -/
section


namespace Work.BW.RB

/-- If `(ofList f).height = f.length` then every minimal prime over `ofList f` has height
`f.length`.  (Included here since it is needed for the induction below.) -/
private theorem bwLocal649_height_eq_length_of_mem_minimalPrimes_ofList {R : Type*} [CommRing R]
    [IsNoetherianRing R] [DecidableEq R]
    (f : List R) {Q : Ideal R} (hQ : Q ∈ (Ideal.ofList f).minimalPrimes)
    (hht : (Ideal.ofList f).height = (f.length : ℕ∞)) :
    Q.height = (f.length : ℕ∞) := by
  have hspan : Ideal.span ((f.toFinset : Finset R) : Set R) = Ideal.ofList f := by
    rw [List.coe_toFinset]
  have hQ' : Q ∈ (Ideal.span ((f.toFinset : Finset R) : Set R)).minimalPrimes := by
    rw [hspan]; exact hQ
  refine le_antisymm ?_ ?_
  · exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ').trans
      (Nat.cast_le.mpr (List.toFinset_card_le f))
  · rw [← hht, Ideal.height_eq_inf_minimalPrimes]
    exact iInf₂_le Q hQ

/-- One induction bwLocal649_step: given a regular sequence `f` of length `k` inside `p` whose ideal has
height `k`, and `k < ht p`, extend it by a suitable `x ∈ p`. -/
private theorem bwLocal649_step {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (p : Ideal (Localization.AtPrime 𝔪)) [Ideal.IsPrime p]
    (f : List (Localization.AtPrime 𝔪)) (k : ℕ)
    (hlen : f.length = k)
    (hle : Ideal.ofList f ≤ p)
    (hht : (Ideal.ofList f).height = (k : ℕ∞))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) f)
    (hk : k < p.height) :
    ∃ x ∈ p,
      (Ideal.ofList (f ++ [x])).height = (k : ℕ∞) + 1 ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) (f ++ [x]) := by
  classical
  haveI : IsNoetherianRing (Localization.AtPrime 𝔪) := inferInstance
  haveI : Nontrivial (Localization.AtPrime 𝔪) := inferInstance
  have hpne : p ≠ ⊤ := (inferInstance : Ideal.IsPrime p).ne_top
  have hpmax : p ≤ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
    IsLocalRing.le_maximalIdeal hpne
  have hmemf : ∀ y ∈ f, y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
    fun y hy => hpmax (hle (Ideal.subset_span hy))
  -- heights of the minimal primes
  have hminht : ∀ Q ∈ (Ideal.ofList f).minimalPrimes, Q.height = (k : ℕ∞) := fun Q hQ => by
    have := bwLocal649_height_eq_length_of_mem_minimalPrimes_ofList f (Q := Q) hQ (by rw [hlen]; exact hht)
    rwa [hlen] at this
  -- prime avoidance
  have hex : ∃ x ∈ p, ∀ Q ∈ (Ideal.ofList f).minimalPrimes, x ∉ Q :=
    exists_mem_notMem_minimalPrimes (I := Ideal.ofList f) (p := p)
      (fun Q hQ => by rw [hminht Q hQ]; exact hk)
  obtain ⟨x, hxp, hxavoid⟩ := hex
  -- lower bound on the height
  have hge : (k : ℕ∞) + 1 ≤ (Ideal.ofList (f ++ [x])).height :=
    ge_height_ofList_append_singleton (k := k) hminht hxavoid
  -- upper bound on the height
  have hset : ((f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)) :
      Set (Localization.AtPrime 𝔪)) = {y | y ∈ f ++ [x]} := by
    ext y
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
      Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  have hspan_eq : Ideal.span ((f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)) :
      Set (Localization.AtPrime 𝔪)) = Ideal.ofList (f ++ [x]) := by
    rw [hset]
  have hle_p : Ideal.ofList (f ++ [x]) ≤ p := by
    rw [Ideal.ofList_append, Ideal.ofList_singleton]
    refine sup_le hle ?_
    rw [Ideal.span_le]
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]; exact hxp
  have hne : Ideal.ofList (f ++ [x]) ≠ ⊤ := ne_top_of_le_ne_top hpne hle_p
  have hle_succ : (Ideal.ofList (f ++ [x])).height ≤ (k : ℕ∞) + 1 := by
    have hne' : Ideal.span ((f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)) :
        Set (Localization.AtPrime 𝔪)) ≠ ⊤ := by
      rw [hspan_eq]; exact hne
    have hc := Ideal.height_span_le_card_of_span_ne_top (R := Localization.AtPrime 𝔪)
      (s := f.toFinset ∪ {x}) hne'
    have hcard : (f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)).card ≤ k + 1 := by
      have h1 : (f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)).card
          ≤ f.toFinset.card + ({x} : Finset (Localization.AtPrime 𝔪)).card :=
        Finset.card_union_le _ _
      rw [Finset.card_singleton] at h1
      have h2 : f.toFinset.card ≤ k := by rw [← hlen]; exact List.toFinset_card_le f
      omega
    calc (Ideal.ofList (f ++ [x])).height
        = (Ideal.span ((f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)) :
            Set (Localization.AtPrime 𝔪))).height := by rw [hspan_eq]
      _ ≤ ((f.toFinset ∪ {x} : Finset (Localization.AtPrime 𝔪)).card : ℕ∞) := hc
      _ ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hcard
      _ = (k : ℕ∞) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  -- regularity
  have hmem' : ∀ y ∈ f ++ [x], y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
    intro y hy
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact hmemf y hy
    · rw [List.mem_singleton] at hy
      rw [hy]; exact hpmax hxp
  have hreg' : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) (f ++ [x]) := by
    rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem']
    rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
    refine ⟨hreg.1, ?_⟩
    rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    have hkey : (Ideal.ofList f • ⊤ : Submodule (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪)) = ((Ideal.ofList f : Ideal (Localization.AtPrime 𝔪)) :
        Submodule (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪)) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [hkey]
    have hass : ∀ q ∈ associatedPrimes (Localization.AtPrime 𝔪)
          (Localization.AtPrime 𝔪 ⧸ Ideal.ofList f), x ∉ q := by
      intro q hq
      have hqmin : q ∈ (Ideal.ofList f).minimalPrimes :=
        associatedPrimes_quotient_ofList_eq_minimalPrimes 𝔪 f hmemf hreg ▸ hq
      exact hxavoid q hqmin
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro y hy
    by_contra hy0
    have hmemU : x ∈ (⋃ q ∈ associatedPrimes (Localization.AtPrime 𝔪)
          (Localization.AtPrime 𝔪 ⧸ Ideal.ofList f), (q : Set (Localization.AtPrime 𝔪))) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨y, hy0, hy⟩
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hmemU
    exact hass q hq hxq
  exact ⟨x, hxp, le_antisymm hle_succ hge, hreg'⟩

/-- In `R = ℂ[σ]_𝔪` (σ finite, 𝔪 maximal), every prime `p` contains a regular sequence of
length `ht p`, and the ideal it generates again has height `ht p`. -/
theorem exists_isRegular_ofList_le_prime {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (p : Ideal (Localization.AtPrime 𝔪)) [p.IsPrime] {h : ℕ} (hp : p.height = h) :
    ∃ f : List (Localization.AtPrime 𝔪), f.length = h ∧
      Ideal.ofList f ≤ p ∧ (Ideal.ofList f).height = h ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) f := by
  classical
  haveI : Nontrivial (Localization.AtPrime 𝔪) := inferInstance
  have key : ∀ k : ℕ, k ≤ h → ∃ f : List (Localization.AtPrime 𝔪), f.length = k ∧
      Ideal.ofList f ≤ p ∧ (Ideal.ofList f).height = (k : ℕ∞) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) f := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rfl, by rw [Ideal.ofList_nil]; exact bot_le, by simp, by
        exact RingTheory.Sequence.IsRegular.nil _ _⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hlen, hle, hht, hreg⟩ := ih (Nat.le_of_succ_le hk)
      have hklt : (k : ℕ∞) < p.height := by
        rw [hp]
        exact_mod_cast (Nat.lt_of_succ_le hk : k < h)
      obtain ⟨x, hxp, hht', hreg'⟩ := bwLocal649_step 𝔪 p f k hlen hle hht hreg hklt
      refine ⟨f ++ [x], by simp [hlen], ?_, ?_, hreg'⟩
      · rw [Ideal.ofList_append, Ideal.ofList_singleton]
        refine sup_le hle ?_
        rw [Ideal.span_le]
        rintro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact hxp
      · rw [hht', Nat.cast_add, Nat.cast_one]
  exact key h le_rfl

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.height_add_ringKrullDim_quotient_eq -/
section


namespace Work.BW.RB

open Work.BW

/-!
# The dimension formula `ht p + dim (R ⧸ p) = dim R` for `R = ℂ[σ]_𝔪`, `𝔪` maximal

`R = ℂ[σ]_𝔪` (σ finite, 𝔪 maximal) is the local ring of a point of affine space; it is a regular
local ring, hence Cohen–Macaulay, so the dimension formula `dim (R ⧸ p) = dim R - ht p` holds for
every prime `p`.  Mathlib (pinned) has no Cohen–Macaulay theory, so the proof below uses the


* `Work.BW.RB.exists_isRegular_ofList_le_prime`: `p` contains a regular sequence `f` with
  `(f).height = p.height`;
* `Ideal.mem_minimalPrimes_of_height_le`: then `p` is minimal over `(f)`;
* `Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes`
  (`Min ⊆ Ass` for `R ⧸ (f)`);
* `Work.BW.regSeq_quotient` (Rees): `R ⧸ (f)` carries a regular sequence of length `|σ| - ht p`;
* `Work.BW.regSeq_le_dim_of_ass` (Matsumura 17.2): every associated prime `P` of a module with a
  regular sequence of length `n` satisfies `n ≤ dim (A ⧸ P)`, which yields
  `|σ| - ht p ≤ dim (R ⧸ p)`;
* `Work.BW.height_add_krullDim_quotient`: the opposite inequality, valid in any commutative ring.
-/

/-- Assembly step: if `p` contains a regular sequence `f` with `ht (f) = ht p`, then
`ht p + dim (R ⧸ p) = dim R`. -/
private theorem bwLocal650_height_add_ringKrullDim_quotient_eq_aux {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (p : Ideal (Localization.AtPrime 𝔪)) [p.IsPrime] {h : ℕ} (hp : p.height = h)
    (hex : ∃ f : List (Localization.AtPrime 𝔪), f.length = h ∧
      Ideal.ofList f ≤ p ∧ (Ideal.ofList f).height = h ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) f) :
    ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (Localization.AtPrime 𝔪 ⧸ p)
      = ringKrullDim (Localization.AtPrime 𝔪) := by
  classical
  obtain ⟨f, hlen, hle, hht, hreg⟩ := hex
  obtain ⟨rs, hrslen, hrsmem, hrsreg⟩ := (mvpoly_local_regSeq 𝔪).1
  have hdimle : ringKrullDim (Localization.AtPrime 𝔪) ≤ ((Fintype.card σ : ℕ) : WithBot ℕ∞) :=
    (mvpoly_local_regSeq 𝔪).2
  have hheight_le : ((h : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime 𝔪) := by
    rw [← hp]; exact Ideal.height_le_ringKrullDim_of_isPrime
  have hle_n : h ≤ Fintype.card σ := by
    have h2 : (h : WithBot ℕ∞) ≤ (Fintype.card σ : WithBot ℕ∞) := by
      simpa using le_trans hheight_le hdimle
    exact_mod_cast h2
  haveI : p.FiniteHeight :=
    Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [hp]; exact WithTop.coe_lt_top h))
  have hpmin : p ∈ (Ideal.ofList f).minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le hle (by rw [hht, hp])
  have hass : p ∈ associatedPrimes (Localization.AtPrime 𝔪)
      (Localization.AtPrime 𝔪 ⧸ Ideal.ofList f) := by
    have h1 : p ∈ (Module.annihilator (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ Ideal.ofList f)).minimalPrimes := by
      rwa [Ideal.annihilator_quotient]
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ h1
  have hfmax : ∀ x ∈ f, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
    intro x hx
    exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top' (I := p))
      (hle (Ideal.subset_span hx))
  have hflen : f.length ≤ rs.length := by rw [hlen, hrslen]; exact hle_n
  obtain ⟨ss, hsslen, hssmax, hssreg⟩ :=
    regSeq_quotient (A := Localization.AtPrime 𝔪) rs f hrsmem hrsreg hfmax hreg hflen
  have hsslen' : ss.length = Fintype.card σ - h := by rw [hsslen, hrslen, hlen]
  have hlow : ((ss.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime 𝔪 ⧸ p) :=
    regSeq_le_dim_of_ass (Localization.AtPrime 𝔪 ⧸ Ideal.ofList f) ss hssmax hssreg p hass
  have hkey : ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤
      ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (Localization.AtPrime 𝔪 ⧸ p) := by
    have h1 : ((Fintype.card σ : ℕ) : WithBot ℕ∞) =
        ((h : ℕ∞) : WithBot ℕ∞) + ((ss.length : ℕ∞) : WithBot ℕ∞) := by
      rw [hsslen', ← WithBot.coe_add, ← Nat.cast_add, Nat.add_sub_cancel' hle_n]
      simp
    rw [h1, ← hp]
    exact add_le_add le_rfl hlow
  have hup := height_add_krullDim_quotient p
  have hdim : ringKrullDim (Localization.AtPrime 𝔪) = ((Fintype.card σ : ℕ) : WithBot ℕ∞) :=
    le_antisymm hdimle (le_trans hkey hup)
  exact le_antisymm hup (by rw [hdim]; exact hkey)

theorem height_add_ringKrullDim_quotient_eq {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (p : Ideal (Localization.AtPrime 𝔪)) [p.IsPrime] :
    ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (Localization.AtPrime 𝔪 ⧸ p)
      = ringKrullDim (Localization.AtPrime 𝔪) := by
  classical
  have hdimle : ringKrullDim (Localization.AtPrime 𝔪) ≤ ((Fintype.card σ : ℕ) : WithBot ℕ∞) :=
    (mvpoly_local_regSeq 𝔪).2
  have hne : p.height ≠ ⊤ := by
    refine fun htop => ?_
    have h1 : ((p.height : ℕ∞) : WithBot ℕ∞) ≤ ((Fintype.card σ : ℕ) : WithBot ℕ∞) :=
      le_trans (Ideal.height_le_ringKrullDim_of_isPrime (I := p)) hdimle
    rw [htop] at h1
    exact absurd h1 (not_le.mpr (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (Fintype.card σ))))
  exact bwLocal650_height_add_ringKrullDim_quotient_eq_aux 𝔪 p (ENat.natCast_toNat hne).symm
    (exists_isRegular_ofList_le_prime 𝔪 p (ENat.natCast_toNat hne).symm)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.poly_max_ideal_height -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The height of a maximal ideal of a polynomial ring

For a field `k` and a maximal ideal `𝔪` of `k[X₁, …, Xₙ]`, the height of `𝔪` equals `n`.

This is the equidimensionality of affine space: `k[X₁, …, Xₙ]` has Krull dimension `n`, and every
maximal ideal has height equal to the (Krull) dimension of the ring.  Equivalently, each maximal
ideal is generated up to radical by `n` "independent" elements.

## Proof

Induction on `n`.

* `n = 0`: `MvPolynomial (Fin 0) k` has Krull dimension `0`
  (`MvPolynomial.ringKrullDim_of_isNoetherianRing` and `ringKrullDim_eq_zero_of_field`),
  so the height of every proper ideal — in particular the maximal ideal `𝔪` — is `0`
  (`Ideal.height_le_ringKrullDim_of_ne_top`).

* `n + 1`: identify `MvPolynomial (Fin (n+1)) k` with `Polynomial (MvPolynomial (Fin n) k)` via
  `MvPolynomial.finSuccEquiv` and transport `𝔪` to a maximal ideal `P` of `R[X]`, `R = k[X₁,…,Xₙ]`.
  Its contraction `p = P ∩ R` is maximal: this is Zariski's lemma for the Jacobson (hence
  Hilbert-Jacobson) ring `R`, packaged as `Polynomial.isMaximal_comap_C_of_isJacobsonRing`.
  Since `P` lies over `p`, `Polynomial.height_eq_height_add_one` gives `ht P = ht p + 1`, and the
  induction hypothesis gives `ht p = n`, whence `ht P = n + 1`.  Finally heights are preserved by
  ring equivalences (`RingEquiv.height_map`).
-/

set_option linter.style.haveILetI false

namespace Work.BW.RB

theorem poly_max_ideal_height {k : Type*} [Field k] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) k)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    -- `MvPolynomial (Fin 0) k` has Krull dimension `0`, so every proper ideal has height `0`.
    have hm : m.IsMaximal := inferInstance
    have h := Ideal.height_le_ringKrullDim_of_ne_top (I := m) hm.ne_top
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field k, Nat.card_eq_fintype_card, Fintype.card_fin,
        Nat.cast_zero, add_zero] at h
    exact le_bot_iff.mp (WithBot.coe_le_coe.mp h)
  | succ n ih =>
    haveI : IsJacobsonRing (MvPolynomial (Fin n) k) := inferInstance
    -- Identify `k[X₀,…,Xₙ]` with `k[X₁,…,Xₙ][X₀]`.
    let e : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
      MvPolynomial.finSuccEquiv k n
    let P : Ideal (Polynomial (MvPolynomial (Fin n) k)) :=
      m.map (e.toRingEquiv :
        MvPolynomial (Fin (n + 1)) k →+* Polynomial (MvPolynomial (Fin n) k))
    have hPmax : P.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
    haveI := hPmax
    -- The contraction of `P` to the base ring, a maximal ideal by Zariski's lemma.
    let p : Ideal (MvPolynomial (Fin n) k) := P.comap Polynomial.C
    have hpmax : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    haveI := hpmax
    -- `P` lies over `p`.
    have hlie : P.LiesOver p := ⟨by rw [Ideal.under_def, Polynomial.algebraMap_eq]⟩
    haveI := hlie
    have hstep : P.height = p.height + 1 := Polynomial.height_eq_height_add_one p P
    have hpht : p.height = ((n : ℕ) : ℕ∞) := ih p
    have hPht : P.height = ((n + 1 : ℕ) : ℕ∞) := by
      rw [hstep, hpht, Nat.cast_add, Nat.cast_one]
    have hmap : P.height = m.height := RingEquiv.height_map e.toRingEquiv m
    rw [← hmap]
    exact hPht

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.maximal_height_eq_ringKrullDim -/
section


/-!
# The height of a maximal ideal of a finitely generated domain over `ℂ`

For a finitely generated domain `D` over `ℂ` and a maximal ideal `M` of `D`, the height of `M`
equals the Krull dimension of `D`.  This is the equidimensionality of affine varieties: an affine
domain is equidimensional, so every maximal ideal has height equal to `dim D`.

## Proof

By Noether normalization (`exists_finite_inj_algHom_of_fg`) there is `s` and an injective,
finite (= integral) `ℂ`-algebra homomorphism `g : ℂ[X₁,…,X_s] → D`.  We view `D` as an algebra over
`A = ℂ[X₁,…,X_s]` via `g` (an instance is added by `algebraize`-style rewriting of the ring hom
into an `Algebra` structure).

Because `A` is a unique factorization domain, it is integrally closed, so the integral extension
`A ⊆ D` satisfies the going-down property (`Algebra.HasGoingDown`).  Hence for the prime `p = M ∩ A`
lying under `M`, Matsumura's height formula for going-down extensions gives

`ht M = ht p + ht (M ⧸ pD) ≥ ht p`.

Now `M` maximal in `D` and `A ⊆ D` integral imply `p` is maximal in `A`, whence
`ht p = s` by `poly_max_ideal_height`; so `s ≤ ht M`.

Conversely, contracting primes along the integral extension is strictly monotone
(`Ideal.IsIntegral.comap_lt_comap`), so `ringKrullDim D ≤ ringKrullDim A` via
`Order.krullDim_le_of_strictMono`, and `ringKrullDim A = s`.

Finally `ht M ≤ ringKrullDim D` for the prime (maximal) ideal `M`, and combining the bounds
`s ≤ ht M ≤ ringKrullDim D ≤ s` yields `ht M = ringKrullDim D`.
-/

set_option linter.style.haveILetI false

namespace Work.BW.RB

theorem maximal_height_eq_ringKrullDim (D : Type*) [CommRing D] [IsDomain D] [Algebra ℂ D]
    [Algebra.FiniteType ℂ D] (M : Ideal D) [M.IsMaximal] :
    ((M.height : ℕ∞) : WithBot ℕ∞) = ringKrullDim D := by
  -- Noether normalization: `D` is a finite (= integral) extension of a polynomial ring `A`.
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ D
  let A := MvPolynomial (Fin s) ℂ
  letI : Algebra A D := g.toRingHom.toAlgebra
  haveI : Module.Finite A D := hfin
  haveI : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective A D).mpr hinj
  -- `A` is a UFD, hence integrally closed, so the integral extension has going-down.
  haveI : Algebra.HasGoingDown A D := inferInstance
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℂ D
  -- `p = M ∩ A` is maximal, since `A ⊆ D` is integral and `M` is maximal.
  let p := M.under A
  have hpmax : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  haveI : p.IsPrime := hpmax.isPrime
  haveI : M.LiesOver p := inferInstance
  -- Matsumura's height formula for going-down extensions.
  have hformula := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R := A) (S := D) p M
  -- `ht p = s` by the polynomial-ring case.
  have hpht : p.height = (s : ℕ∞) := poly_max_ideal_height s p
  -- Hence `s ≤ ht M`.
  have key : (s : ℕ∞) ≤ M.height := by
    rw [← hpht, hformula]
    exact le_add_right le_rfl
  -- Contracting primes along the integral extension is strictly monotone.
  have hsm : StrictMono (PrimeSpectrum.comap (algebraMap A D)) := by
    intro P Q hPQ
    exact Ideal.IsIntegral.comap_lt_comap hPQ
  have hdimle : ringKrullDim D ≤ ringKrullDim A := by
    rw [ringKrullDim, ringKrullDim]
    exact Order.krullDim_le_of_strictMono _ hsm
  -- `ringKrullDim A = s`.
  have hdimA : ringKrullDim A = ((s : ℕ∞) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
    norm_cast
  have hdimle2 : ringKrullDim D ≤ ((s : ℕ∞) : WithBot ℕ∞) := by rw [← hdimA]; exact hdimle
  -- `ht M ≤ ringKrullDim D`, and `s ≤ ht M ≤ ringKrullDim D ≤ s`.
  have hle : ((M.height : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim D := Ideal.height_le_ringKrullDim_of_isPrime
  refine le_antisymm hle ?_
  calc ringKrullDim D ≤ ((s : ℕ∞) : WithBot ℕ∞) := hdimle2
    _ ≤ ((M.height : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.mpr key

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.mvpoly_dim_formula -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The dimension formula for the polynomial ring `ℂ[σ]`

For a finite `σ` and a prime ideal `p` of `R = MvPolynomial σ ℂ` (the polynomial ring in
`|σ|` variables over `ℂ`),

  `ht p + dim (R ⧸ p) = dim R`.

This is the "equidimensional"/catenary dimension formula for affine space: `R` is a regular
local ring at every maximal ideal (in particular Cohen–Macaulay), so the local dimension formula
`ht (p R_𝔪) + dim (R_𝔪 ⧸ p R_𝔪) = dim R_𝔪` holds, and every quantity is unchanged by localizing
at a maximal ideal `𝔪 ⊇ p`.

## Proof

* Choose a maximal ideal `𝔪 ⊇ p`.
* `Work.BW.RB.height_add_ringKrullDim_quotient_eq` gives the formula
  `ht (p R_𝔪) + dim (R_𝔪 ⧸ p R_𝔪) = dim R_𝔪` for the local ring `R_𝔪`.
* Localization preserves the height of `p` (`IsLocalization.height_map_of_disjoint`).
* `dim R_𝔪 = ht 𝔪 = dim R` because `R` is equidimensional
  (`Work.BW.RB.maximal_height_eq_ringKrullDim`), using
  `IsLocalization.AtPrime.ringKrullDim_eq_height`.
* `dim (R_𝔪 ⧸ p R_𝔪) = ht (𝔪 ⧸ p) = dim (R ⧸ p)`, where the first equality is
  `ringKrullDim_localization_atPrime_quotient` below and the second again uses
  equidimensionality of `R ⧸ p`.
-/

set_option linter.style.haveILetI false

open MvPolynomial

namespace Work.BW.RB

/-- The Krull dimension of the localization of `A ⧸ P` at the prime `Q ⧸ P`, i.e. of
`A_Q ⧸ P·A_Q`, equals the height of the image of `Q` in `A ⧸ P`.

Indeed `A_Q ⧸ P·A_Q` is a localization of `A ⧸ P` at the complement of `Q ⧸ P`, so it is a
localization at a prime ideal, whose Krull dimension is the height of that prime
(`IsLocalization.AtPrime.ringKrullDim_eq_height`). -/
theorem ringKrullDim_localization_atPrime_quotient {A : Type*} [CommRing A]
    {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) :
    ringKrullDim (Localization.AtPrime Q ⧸ P.map (algebraMap A (Localization.AtPrime Q)))
      = ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) := by
  haveI hprime : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  -- `(Q ⧸ P).comap mk = Q`, since `P ≤ Q`.
  have hcomap : (Q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (Ideal.Quotient.mk P) ⊥ = P from by
        rw [← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker,
      sup_eq_left.mpr hPQ]
  -- The complement of `Q` in `A` maps onto the complement of `Q ⧸ P` in `A ⧸ P`.
  have hN : Algebra.algebraMapSubmonoid (A ⧸ P) Q.primeCompl
      = (Q.map (Ideal.Quotient.mk P)).primeCompl := by
    ext x
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff,
      Ideal.Quotient.algebraMap_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ h
      exact hy (hcomap ▸ (Ideal.mem_comap.mpr h))
    · intro hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨y, fun hy => hx (Ideal.mem_map_of_mem _ hy), rfl⟩
  -- `A_Q ⧸ P·A_Q` is a localization of `A ⧸ P` at the complement of `Q ⧸ P`.
  haveI : IsLocalization ((Q.map (Ideal.Quotient.mk P)).primeCompl)
      (Localization.AtPrime Q ⧸ P.map (algebraMap A (Localization.AtPrime Q))) :=
    hN ▸ (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ P) Q.primeCompl) _)
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (Q.map (Ideal.Quotient.mk P)) _

theorem mvpoly_dim_formula {σ : Type*} [Fintype σ] (p : Ideal (MvPolynomial σ ℂ)) [p.IsPrime] :
    ((p.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ ℂ ⧸ p) =
      ringKrullDim (MvPolynomial σ ℂ) := by
  classical
  -- a maximal ideal containing `p`
  obtain ⟨𝔪, h𝔪max, hp𝔪⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top' (I := p))
  haveI := h𝔪max.isPrime
  -- `p` is disjoint from the complement of `𝔪`, so `p·R_𝔪` is prime.
  have hdisj : Disjoint (𝔪.primeCompl : Set (MvPolynomial σ ℂ))
      (p : Set (MvPolynomial σ ℂ)) := by
    rw [Set.disjoint_left]
    intro x hx hpx
    exact (Ideal.mem_primeCompl_iff.mp hx) (hp𝔪 hpx)
  haveI hPp : (p.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime 𝔪))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint 𝔪.primeCompl _ p ‹p.IsPrime› hdisj
  -- The dimension formula in the local ring `R_𝔪`.
  have hlocal := height_add_ringKrullDim_quotient_eq 𝔪
    (p.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime 𝔪)))
  -- Localization does not change the height of `p`.
  have hP : (p.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime 𝔪))).height = p.height :=
    IsLocalization.height_map_of_disjoint 𝔪.primeCompl p hdisj
  -- `dim R_𝔪 = ht 𝔪 = dim R`.
  have hdimS : ringKrullDim (Localization.AtPrime 𝔪) = ringKrullDim (MvPolynomial σ ℂ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪)]
    exact maximal_height_eq_ringKrullDim (MvPolynomial σ ℂ) 𝔪
  -- `𝔪 ⧸ p` is a maximal ideal of `R ⧸ p`.
  haveI hmax : (𝔪.map (Ideal.Quotient.mk p)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
      rw [RingHom.ker_eq_comap_bot, show Ideal.comap (Ideal.Quotient.mk p) ⊥ = p from by
        rw [← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker]
      exact hp𝔪)
  -- `dim (R_𝔪 ⧸ p R_𝔪) = ht (𝔪 ⧸ p) = dim (R ⧸ p)`.
  have hquot : ringKrullDim (Localization.AtPrime 𝔪
        ⧸ p.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime 𝔪)))
      = ringKrullDim (MvPolynomial σ ℂ ⧸ p) := by
    rw [ringKrullDim_localization_atPrime_quotient hp𝔪]
    exact maximal_height_eq_ringKrullDim (MvPolynomial σ ℂ ⧸ p) (𝔪.map (Ideal.Quotient.mk p))
  rw [hP, hquot, hdimS] at hlocal
  exact hlocal

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.mvPolynomial_catenary -/
section


/-!
# Catenarity of the polynomial ring `ℂ[σ]`

For prime ideals `p ≤ q` of `R = MvPolynomial σ ℂ` (with `σ` finite),

  `ht q ≤ ht p + ht (q ⧸ p)`,

the nontrivial direction of the catenary property of a polynomial ring over a field.

The proof uses the dimension formula for finitely generated domains over `ℂ`: for a finitely
generated `ℂ`-domain `D` and a prime `q`, `ht q + dim (D ⧸ q) = dim D`.  Applying it to `A = ℂ[σ]`
at `q` and `p`, and to `A ⧸ p` at `q ⧸ p` (using `(A ⧸ p) ⧸ (q ⧸ p) ≅ A ⧸ q`), then cancelling
`dim (A ⧸ q)` gives `ht q = ht p + ht (q ⧸ p)`.

The dimension formula itself is assembled here from two ingredients:
* `Work.BW.RB.mvpoly_dim_formula` : the formula for the polynomial ring `ℂ[σ]`;
* `Work.BW.RB.finite_extension_domain_height` : the invariance of heights and of the Krull
  dimension under a finite (= integral) injective extension of domains, together with Noether
  normalization (`exists_finite_inj_algHom_of_fg`).
-/

namespace Work.BW.RB

open MvPolynomial

/-- **The dimension formula for a finitely generated domain over `ℂ`.**  For a finitely generated
`ℂ`-domain `D` and a prime ideal `q`, `ht q + dim (D ⧸ q) = dim D`.

By Noether normalization `D` is a finite extension of a polynomial ring `A = ℂ[X₁,…,X_s]`; a
finite injective extension of domains preserves heights of primes and the Krull dimension
(`finite_extension_domain_height`), and the formula holds for the polynomial ring
(`mvpoly_dim_formula`). -/
private theorem bwLocal654_fg_domain_dim_formula_self {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    [Algebra.FiniteType ℂ D] (q : Ideal D) [q.IsPrime] :
    ((q.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (D ⧸ q) = ringKrullDim D := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ D
  let A := MvPolynomial (Fin s) ℂ
  letI : Algebra A D := g.toRingHom.toAlgebra
  haveI : Module.Finite A D := hfin
  haveI : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective A D).mpr hinj
  haveI : IsIntegrallyClosed A := inferInstance
  have key := finite_extension_domain_height (C := A) (S := D)
  have h1 := key.1 q
  have h2 := key.2.1 q
  have h3 := key.2.2
  have h4 := mvpoly_dim_formula (q.under A)
  rw [h1, h2, h4, h3]

/-- If `x : WithBot ℕ∞` is bounded above by a natural number and lies above `⊥`, then it is a
natural number. -/
private lemma bwLocal654_exists_natCast_of_le {x : WithBot ℕ∞} {N : ℕ} (hx : x ≤ ((N : ℕ∞) : WithBot ℕ∞))
    (hb : ⊥ < x) : ∃ n : ℕ, x = ((n : ℕ∞) : WithBot ℕ∞) := by
  obtain h | ⟨k, hk⟩ := WithBot.exists.mp (show ∃ y, y = x from ⟨x, rfl⟩)
  · rw [h] at hb; exact absurd hb (lt_irrefl x)
  · have hkne : k ≠ ⊤ := by
      rintro rfl
      rw [← hk] at hx
      exact absurd (WithBot.coe_le_coe.mp hx) (not_le.mpr (ENat.coe_lt_top N))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hkne
    exact ⟨n, by rw [← hk, ← hn]⟩

/-- **The catenary inequality for the polynomial ring `ℂ[σ]`.** -/
theorem mvPolynomial_catenary {σ : Type*} [Fintype σ]
    {p q : Ideal (MvPolynomial σ ℂ)} [p.IsPrime] [q.IsPrime] (h : p ≤ q) :
    q.height ≤ p.height + (q.map (Ideal.Quotient.mk p)).height := by
  -- The dimension formula for `A = ℂ[σ]`.
  have hA := bwLocal654_fg_domain_dim_formula_self (D := MvPolynomial σ ℂ) q
  have hAp := bwLocal654_fg_domain_dim_formula_self (D := MvPolynomial σ ℂ) p
  haveI : (q.map (Ideal.Quotient.mk p)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
  -- The dimension formula for `A ⧸ p` at the prime `q ⧸ p`.
  have hq := bwLocal654_fg_domain_dim_formula_self (D := MvPolynomial σ ℂ ⧸ p) (q.map (Ideal.Quotient.mk p))
  have he : ringKrullDim ((MvPolynomial σ ℂ ⧸ p) ⧸ (q.map (Ideal.Quotient.mk p)))
      = ringKrullDim (MvPolynomial σ ℂ ⧸ q) := by
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup p q), sup_eq_right.mpr h]
  rw [he] at hq
  -- `dim A = card σ`.
  have hdimA : ringKrullDim (MvPolynomial σ ℂ) = ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨nA, hnA⟩ : ∃ n : ℕ, ringKrullDim (MvPolynomial σ ℂ) = ((n : ℕ∞) : WithBot ℕ∞) :=
    ⟨Fintype.card σ, hdimA⟩
  -- The dimensions of the quotients are natural numbers.
  have hDq_le : ringKrullDim (MvPolynomial σ ℂ ⧸ q) ≤ ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
    rw [← hdimA]; exact ringKrullDim_quotient_le q
  have hDq_bot : ⊥ < ringKrullDim (MvPolynomial σ ℂ ⧸ q) := by
    haveI : Nontrivial (MvPolynomial σ ℂ ⧸ q) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top' (I := q))
    exact lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞)) ringKrullDim_nonneg_of_nontrivial
  obtain ⟨dq, hdq⟩ := bwLocal654_exists_natCast_of_le hDq_le hDq_bot
  have hDp_le : ringKrullDim (MvPolynomial σ ℂ ⧸ p) ≤ ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
    rw [← hdimA]; exact ringKrullDim_quotient_le p
  have hDp_bot : ⊥ < ringKrullDim (MvPolynomial σ ℂ ⧸ p) := by
    haveI : Nontrivial (MvPolynomial σ ℂ ⧸ p) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top' (I := p))
    exact lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞)) ringKrullDim_nonneg_of_nontrivial
  obtain ⟨dp, hdp⟩ := bwLocal654_exists_natCast_of_le hDp_le hDp_bot
  -- Rewrite everything into `ℕ∞`-valued equalities.
  rw [hdq, hnA] at hA
  rw [hdp, hnA] at hAp
  rw [hdq, hdp] at hq
  have hA' : q.height + (dq : ℕ∞) = (nA : ℕ∞) := by
    rw [← WithBot.coe_add, WithBot.coe_inj] at hA; exact hA
  have hAp' : p.height + (dp : ℕ∞) = (nA : ℕ∞) := by
    rw [← WithBot.coe_add, WithBot.coe_inj] at hAp; exact hAp
  have hq' : (q.map (Ideal.Quotient.mk p)).height + (dq : ℕ∞) = (dp : ℕ∞) := by
    rw [← WithBot.coe_add, WithBot.coe_inj] at hq; exact hq
  have key : q.height + (dq : ℕ∞) = (p.height + (q.map (Ideal.Quotient.mk p)).height)
      + (dq : ℕ∞) := by
    rw [hA', ← hAp', ← hq', add_assoc]
  exact le_of_eq (WithTop.add_right_cancel (ENat.coe_ne_top dq) key)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.height_map_quotient_mk_eq_krullDim_Icc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

open Order

/-- The poset of prime ideals of `T ⧸ P` lying below the image of `Q` is order-isomorphic to the
poset of prime ideals `J` of `T` with `P ≤ J ≤ Q`; hence the two posets have the same Krull
dimension.  The order isomorphism is induced by the correspondence theorem for ideals under the
surjective ring homomorphism `T → T ⧸ P` (`Ideal.relIsoOfSurjective`), restricted to primes. -/
private lemma bwLocal655_krullDim_Icc_quotient_eq {T : Type*} [CommRing T] (P Q : Ideal T)
    [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    Order.krullDim ↥(Set.Iic (⟨Q.map (Ideal.Quotient.mk P),
        Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective)
          (by rw [Ideal.mk_ker]; exact h)⟩ : PrimeSpectrum (T ⧸ P)))
      = Order.krullDim {J : Ideal T // J.IsPrime ∧ P ≤ J ∧ J ≤ Q} := by
  let f : T →+* T ⧸ P := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = P := Ideal.mk_ker
  have hbot : Ideal.comap f ⊥ = P := by rw [← RingHom.ker_eq_comap_bot, hker]
  have hQprime : (Q.map f).IsPrime :=
    Ideal.map_isPrime_of_surjective hf (hker.le.trans h)
  let x : PrimeSpectrum (T ⧸ P) := ⟨Q.map f, hQprime⟩
  change Order.krullDim ↥(Set.Iic x) = Order.krullDim {J : Ideal T // J.IsPrime ∧ P ≤ J ∧ J ≤ Q}
  refine Order.krullDim_eq_of_orderIso ?_
  refine
    { toFun := fun y => ⟨y.1.asIdeal.comap f, ?_, ?_, ?_⟩
      invFun := fun J => ⟨⟨J.1.map f, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · exact Ideal.comap_isPrime f y.1.asIdeal
  · exact (le_of_eq hbot.symm).trans (Ideal.comap_mono (bot_le : (⊥ : Ideal (T ⧸ P)) ≤ y.1.asIdeal))
  · have hpq : y.1.asIdeal ≤ Q.map f := y.2
    refine (Ideal.comap_mono hpq).trans ?_
    rw [Ideal.comap_map_of_surjective f hf Q, hbot]
    exact sup_le le_rfl h
  · exact Ideal.map_isPrime_of_surjective (f := f) hf (I := J.1) (H := J.2.1)
      (hker.le.trans J.2.2.1)
  · exact Ideal.map_mono J.2.2.2
  · intro y
    apply Subtype.ext
    apply PrimeSpectrum.ext
    exact Ideal.map_comap_of_surjective f hf y.1.asIdeal
  · intro J
    apply Subtype.ext
    exact (Ideal.comap_map_of_surjective f hf J.1).trans
      (by rw [hbot, sup_eq_left.mpr J.2.2.1])
  · intro a b
    show Ideal.comap f a.1.asIdeal ≤ Ideal.comap f b.1.asIdeal ↔ a.1.asIdeal ≤ b.1.asIdeal
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_comap_of_surjective f hf]

/-- For primes `P ≤ Q` in a commutative ring `T`, the height of the image of `Q` in `T ⧸ P`
equals the Krull dimension of the poset of primes `J` of `T` with `P ≤ J ≤ Q`
(this is the "relative height" of `Q` over `P`). -/
theorem height_map_quotient_mk_eq_krullDim_Icc {T : Type*} [CommRing T] (P Q : Ideal T)
    [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞)
      = Order.krullDim {J : Ideal T // J.IsPrime ∧ P ≤ J ∧ J ≤ Q} := by
  have hQprime : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective)
      (by rw [Ideal.mk_ker]; exact h)
  let x : PrimeSpectrum (T ⧸ P) := ⟨Q.map (Ideal.Quotient.mk P), hQprime⟩
  have h1 : (Q.map (Ideal.Quotient.mk P)).height = Order.height x :=
    PrimeSpectrum.height_eq_orderHeight x
  have h2 : ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞)
      = (↑(Order.height x) : WithBot ℕ∞) :=
    congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) h1
  have h3 : (↑(Order.height x) : WithBot ℕ∞)
      = Order.krullDim ↥(Set.Iic x) := Order.height_eq_krullDim_Iic x
  have h4 : Order.krullDim ↥(Set.Iic x)
      = Order.krullDim {J : Ideal T // J.IsPrime ∧ P ≤ J ∧ J ≤ Q} :=
    bwLocal655_krullDim_Icc_quotient_eq P Q h
  exact h2.trans (h3.trans h4)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.krullDim_Icc_localization -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

/-- Localization at a submonoid `M` induces an order isomorphism between the interval of primes
`P ≤ J ≤ Q` in the localization `S` and the interval of primes `P.under R ≤ J ≤ Q.under R` in
`R`.  The forward map is `J ↦ J.under R`; the inverse is `J ↦ J.map (algebraMap R S)`. -/
private def bwLocal656_localizationIccOrderIso {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] (_h : P ≤ Q) :
    {J : Ideal S // J.IsPrime ∧ P ≤ J ∧ J ≤ Q} ≃o
      {J : Ideal R // J.IsPrime ∧ P.under R ≤ J ∧ J ≤ Q.under R} where
  toFun := fun J => ⟨J.1.under R,
      ⟨((IsLocalization.isPrime_iff_isPrime_disjoint M S J.1).1 J.2.1).1,
       Ideal.comap_mono J.2.2.1, Ideal.comap_mono J.2.2.2⟩⟩
  invFun := fun J => ⟨J.1.map (algebraMap R S),
      ⟨IsLocalization.isPrime_of_isPrime_disjoint M S J.1 J.2.1
        ((((IsLocalization.isPrime_iff_isPrime_disjoint M S Q).1 ‹Q.IsPrime›).2).mono_right J.2.2.2),
       (IsLocalization.map_under M S P).symm.trans_le (Ideal.map_mono J.2.2.1),
       (Ideal.map_mono J.2.2.2).trans_eq (IsLocalization.map_under M S Q)⟩⟩
  left_inv := fun J => Subtype.ext (IsLocalization.map_under M S J.1)
  right_inv := fun J => Subtype.ext
    (IsLocalization.under_map_of_isPrime_disjoint M S J.2.1
      ((((IsLocalization.isPrime_iff_isPrime_disjoint M S Q).1 ‹Q.IsPrime›).2).mono_right J.2.2.2))
  map_rel_iff' := by
    intro a b
    exact IsLocalization.under_le_under_iff M S

/-- Localization preserves relative heights up to order-isomorphism of the corresponding
intervals of prime ideals: if `S` is the localization of `R` at a submonoid `M` and `P ≤ Q` are
primes of `S`, then the poset of primes between `P` and `Q` in `S` has the same Krull dimension
as the poset of primes between `P.under R` and `Q.under R` in `R`. -/
theorem krullDim_Icc_localization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    Order.krullDim {J : Ideal S // J.IsPrime ∧ P ≤ J ∧ J ≤ Q}
      = Order.krullDim {J : Ideal R // J.IsPrime ∧ P.under R ≤ J ∧ J ≤ Q.under R} :=
  Order.krullDim_eq_of_orderIso (bwLocal656_localizationIccOrderIso M h)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.localization_quotient_height -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

/-- For a localization `R → S` at a submonoid `M` and primes `P ≤ Q` of `S`, the height of the
image of `Q` in `S ⧸ P` equals the height of the image of `Q.under R` in `R ⧸ (P.under R)`.
Both sides are the "relative height" of `Q` over `P`, computed as the Krull dimension of the
interval of primes between `P` and `Q`; localization gives an order isomorphism between the
interval of primes between `P` and `Q` in `S` and that between `P.under R` and `Q.under R` in `R`.

This is the requested statement (with a localization at the maximal ideal `𝔪`). -/
theorem localization_quotient_height {A : Type*} [CommRing A] (𝔪 : Ideal A) [𝔪.IsMaximal]
    {P Q : Ideal (Localization.AtPrime 𝔪)} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk P)).height
      = ((Q.under A).map (Ideal.Quotient.mk (P.under A))).height := by
  have h1 : ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞)
      = Order.krullDim {J : Ideal (Localization.AtPrime 𝔪) // J.IsPrime ∧ P ≤ J ∧ J ≤ Q} :=
    height_map_quotient_mk_eq_krullDim_Icc P Q h
  have h2 : (((Q.under A).map (Ideal.Quotient.mk (P.under A))).height : WithBot ℕ∞)
      = Order.krullDim {J : Ideal A // J.IsPrime ∧ P.under A ≤ J ∧ J ≤ Q.under A} :=
    height_map_quotient_mk_eq_krullDim_Icc (P.under A) (Q.under A) (Ideal.comap_mono h)
  have h3 : Order.krullDim {J : Ideal (Localization.AtPrime 𝔪) // J.IsPrime ∧ P ≤ J ∧ J ≤ Q}
      = Order.krullDim {J : Ideal A // J.IsPrime ∧ P.under A ≤ J ∧ J ≤ Q.under A} :=
    krullDim_Icc_localization 𝔪.primeCompl (P := P) (Q := Q) h
  apply WithBot.coe_inj.mp
  rw [h1, h2, h3]

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.catenary_atPrime -/
section


namespace Work.BW.RB

/-!
# The catenary inequality at a maximal ideal of a polynomial ring over `ℂ`

For `R = ℂ[σ]_𝔪` (`σ` finite, `𝔪` a maximal ideal of `ℂ[σ]`, the local ring of a `ℂ`-point of
affine space) and prime ideals `P ≤ Q` of `R`,

  `ht Q ≤ ht P + ht (Q / P)`,

the nontrivial (catenary) direction; the reverse inequality is the elementary concatenation of
chains and holds in any ring.

The argument transports everything to the polynomial ring `A = ℂ[σ]`: primes of `R` are the
extensions of the primes of `A` contained in `𝔪`, and heights (including the relative height,
i.e. the height in `R ⧸ P ≅ (A ⧸ 𝔭)_{𝔪 ⧸ 𝔭}`) are preserved by localization.  The inequality for
`A` is the dimension formula for finitely generated domains over `ℂ`,

  `ht q + dim (D ⧸ q) = dim D`   (`q` prime, `D` a f.g. `ℂ`-domain),


`Work.BW.RB.mvpoly_dim_formula` (the polynomial case, via the local dimension formula at a
maximal ideal) and `Work.BW.RB.finite_extension_domain_height` (a finite injective extension of
domains with integrally closed base preserves heights and Krull dimension, applied to a Noether
normalization `ℂ[X₁,…,X_s] ↪ D`).
-/

/-- Cancellation in `ℕ∞ = ENat` when the common summand is finite. -/
private lemma bwLocal658_enat_cancel {x y e : ℕ∞} (he : e ≠ ⊤) (h : x + e = y + e) : x ≤ y := by
  rcases eq_or_ne x (⊤ : ℕ∞) with hx | hx
  · have hy : y = ⊤ := by
      rw [hx, top_add] at h
      by_contra hy
      obtain ⟨y', hy'⟩ := ENat.ne_top_iff_exists.mp hy
      obtain ⟨e', he'⟩ := ENat.ne_top_iff_exists.mp he
      rw [← hy', ← he'] at h
      have hne : (↑y' + ↑e' : ℕ∞) ≠ ⊤ := by
        rw [← Nat.cast_add]
        exact ne_of_lt (ENat.natCast_lt_top (y' + e'))
      exact hne h.symm
    rw [hy]
    exact le_top
  · rcases eq_or_ne y (⊤ : ℕ∞) with hy | hy
    · rw [hy]; exact le_top
    · obtain ⟨x', hx'⟩ := ENat.ne_top_iff_exists.mp hx
      obtain ⟨y', hy'⟩ := ENat.ne_top_iff_exists.mp hy
      obtain ⟨e', he'⟩ := ENat.ne_top_iff_exists.mp he
      rw [← hx', ← hy', ← he'] at h
      have h2 : x' + e' = y' + e' := by exact_mod_cast h
      rw [← hx', ← hy']
      exact_mod_cast (le_of_eq (Nat.add_right_cancel h2))

/-- Cancellation in `WithBot ℕ∞` when the common summand is finite and nonbottom:
`↑x + z = ↑y + z` with `⊥ ≠ z ≠ ⊤` implies `x ≤ y`. -/
private lemma bwLocal658_wbot_cancel {x y : ℕ∞} {z : WithBot ℕ∞} (hzb : z ≠ ⊥) (hz : z ≠ ⊤)
    (h : ((x : ℕ∞) : WithBot ℕ∞) + z = ((y : ℕ∞) : WithBot ℕ∞) + z) : x ≤ y := by
  rcases z with _ | e
  · exact absurd rfl hzb
  · have he : e ≠ ⊤ := fun hc => hz (by rw [hc]; rfl)
    exact bwLocal658_enat_cancel he (WithBot.coe_inj.mp h)

/-- **The dimension formula for finitely generated domains over `ℂ`.**  For a finitely generated
`ℂ`-domain `D` and a prime ideal `q`, `ht q + dim (D ⧸ q) = dim D`.

Choose a Noether normalization `C = ℂ[Fin s] ↪ D` (`D` is a finite `C`-module and the map is
injective).  A finite injective extension of domains with integrally closed base preserves both
the height of a prime and the dimension of the quotient by it, so the statement for `D` at `q` is
exactly the statement for `C` at `q ∩ C`, which is `mvpoly_dim_formula`. -/
private lemma bwLocal658_fg_domain_dim_formula_aux {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    [Algebra.FiniteType ℂ D] (q : Ideal D) [q.IsPrime] :
    ((q.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (D ⧸ q) = ringKrullDim D := by
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg ℂ D
  letI : Algebra (MvPolynomial (Fin s) ℂ) D := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin s) ℂ) D := hg_fin
  haveI : FaithfulSMul (MvPolynomial (Fin s) ℂ) D :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin s) ℂ) D).mpr
      (by simpa [RingHom.algebraMap_toAlgebra] using hg_inj)
  haveI : IsDomain (MvPolynomial (Fin s) ℂ) := inferInstance
  haveI : IsIntegrallyClosed (MvPolynomial (Fin s) ℂ) := inferInstance
  obtain ⟨hht, hdim, hdimS⟩ :=
    finite_extension_domain_height (C := MvPolynomial (Fin s) ℂ) (S := D)
  haveI : (q.under (MvPolynomial (Fin s) ℂ)).IsPrime := Ideal.IsPrime.comap _
  have hmv := mvpoly_dim_formula (q.under (MvPolynomial (Fin s) ℂ))
  rw [hht q, hdim q, hdimS]
  exact hmv

theorem catenary_atPrime {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    {P Q : Ideal (Localization.AtPrime 𝔪)} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    Q.height ≤ P.height + (Q.map (Ideal.Quotient.mk P)).height := by
  have h1 : Q.height = (Q.under (MvPolynomial σ ℂ)).height :=
    (IsLocalization.height_under (𝔪.primeCompl) Q).symm
  have h2 : P.height = (P.under (MvPolynomial σ ℂ)).height :=
    (IsLocalization.height_under (𝔪.primeCompl) P).symm
  have h3 : (Q.map (Ideal.Quotient.mk P)).height =
      ((Q.under (MvPolynomial σ ℂ)).map (Ideal.Quotient.mk (P.under (MvPolynomial σ ℂ)))).height :=
    localization_quotient_height 𝔪 h
  rw [h1, h2, h3]
  set 𝔭 : Ideal (MvPolynomial σ ℂ) := P.under (MvPolynomial σ ℂ) with h𝔭def
  set 𝔮 : Ideal (MvPolynomial σ ℂ) := Q.under (MvPolynomial σ ℂ) with h𝔮def
  have hpq : 𝔭 ≤ 𝔮 := Ideal.comap_mono h
  haveI : 𝔭.IsPrime := Ideal.IsPrime.comap _
  haveI : 𝔮.IsPrime := Ideal.IsPrime.comap _
  haveI : (𝔮.map (Ideal.Quotient.mk 𝔭)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpq
  have e1 : ((𝔮.height : ℕ∞) : WithBot ℕ∞) +
      ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) = ringKrullDim (MvPolynomial σ ℂ) :=
    bwLocal658_fg_domain_dim_formula_aux 𝔮
  have e2 : ((𝔭.height : ℕ∞) : WithBot ℕ∞) +
      ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔭) = ringKrullDim (MvPolynomial σ ℂ) :=
    bwLocal658_fg_domain_dim_formula_aux 𝔭
  have e3 : (((𝔮.map (Ideal.Quotient.mk 𝔭)).height : ℕ∞) : WithBot ℕ∞) +
      ringKrullDim ((MvPolynomial σ ℂ ⧸ 𝔭) ⧸ (𝔮.map (Ideal.Quotient.mk 𝔭))) =
      ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔭) :=
    bwLocal658_fg_domain_dim_formula_aux (𝔮.map (Ideal.Quotient.mk 𝔭))
  have e4 : ringKrullDim ((MvPolynomial σ ℂ ⧸ 𝔭) ⧸ (𝔮.map (Ideal.Quotient.mk 𝔭))) =
      ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hpq)
  have key : ((𝔮.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) =
      (((𝔭.height + (𝔮.map (Ideal.Quotient.mk 𝔭)).height : ℕ∞)) : WithBot ℕ∞) +
        ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) := by
    rw [e1, ← e2, ← e3, e4, WithBot.coe_add]
    ring
  have hD3le : ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) ≤ ringKrullDim (MvPolynomial σ ℂ) :=
    ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective
  have hA : ringKrullDim (MvPolynomial σ ℂ) = ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp [Nat.card_eq_fintype_card]
  have hD3top : ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) ≠ ⊤ := by
    rw [hA] at hD3le
    exact ne_of_lt (lt_of_le_of_lt hD3le
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (Fintype.card σ))))
  have hD3bot : ringKrullDim (MvPolynomial σ ℂ ⧸ 𝔮) ≠ ⊥ := by
    intro hbot
    haveI : Nontrivial (MvPolynomial σ ℂ ⧸ 𝔮) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹𝔮.IsPrime›)
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance)
      (ringKrullDim_eq_bot_iff_subsingleton.mp hbot)
  exact bwLocal658_wbot_cancel hD3bot hD3top key

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.height_sup_span_le_add_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW.RB

open scoped Classical


/-- In the local ring `R = ℂ[σ]_𝔪`, adding one generator to a proper ideal raises the height by at
most one.

Let `K = J ⊔ (a)`.  Pick a minimal prime `P` of `J` of height `ht J` (it exists because `J` has
finitely many minimal primes, and `J ≠ ⊤` so `ht J = c` is a natural number).  If `a ∈ P` then
`K ≤ P` and we are done.  Otherwise `Q`, a minimal prime of `P ⊔ (a)`, satisfies `K ≤ Q` and
`ht(Q / P) ≤ 1` (the image of `a` is a non-zero element of the domain `R / P`, so `Q / P` is a
minimal prime of the principal ideal it generates), and the catenary inequality
`ht Q ≤ ht P + ht(Q/P)` gives the claim. -/
theorem height_sup_span_le_add_one {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (J : Ideal (Localization.AtPrime 𝔪)) (a : Localization.AtPrime 𝔪)
    (h : J ⊔ Ideal.span {a} ≠ ⊤) :
    (J ⊔ Ideal.span {a}).height ≤ J.height + 1 := by
  classical
  rcases eq_or_ne J ⊤ with rfl | hJ
  · simp
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hJ)
  obtain ⟨P, hPprime, hJP, hPht⟩ := Ideal.exists_isPrime_height_eq hc.symm
  haveI : P.IsPrime := hPprime
  by_cases haP : a ∈ P
  · have hKP : J ⊔ Ideal.span {a} ≤ P :=
      sup_le hJP (Ideal.span_le.mpr (by simpa using haP))
    calc (J ⊔ Ideal.span {a}).height ≤ P.height := Ideal.height_mono hKP
      _ = (c : ℕ∞) := hPht
      _ ≤ J.height + 1 := by rw [hc]; exact le_add_right le_rfl
  · have hKle : J ⊔ Ideal.span {a} ≤ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
      IsLocalRing.le_maximalIdeal h
    have hale : a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
      hKle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    have hSle : P ⊔ Ideal.span {a} ≤ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
      sup_le (IsLocalRing.le_maximalIdeal_of_isPrime P)
        (Ideal.span_le.mpr (by simpa using hale))
    have hSne : P ⊔ Ideal.span {a} ≠ ⊤ :=
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hSle
    obtain ⟨Q, hQmin⟩ := Ideal.nonempty_minimalPrimes hSne
    haveI : Q.IsPrime := hQmin.isPrime
    have hPQ : P ≤ Q := le_trans le_sup_left hQmin.le
    have hKQ : J ⊔ Ideal.span {a} ≤ Q := le_trans (sup_le_sup hJP le_rfl) hQmin.le
    calc (J ⊔ Ideal.span {a}).height ≤ Q.height := Ideal.height_mono hKQ
      _ ≤ P.height + (Q.map (Ideal.Quotient.mk P)).height := catenary_atPrime 𝔪 hPQ
      _ ≤ P.height + 1 := add_le_add le_rfl (Ideal.map_height_le_one_of_mem_minimalPrimes hQmin)
      _ = J.height + 1 := by rw [hPht, hc]

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.height_minimalPrimes_sup_span_singleton -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

set_option linter.style.haveILetI false

/-- **Height of a minimal prime over `p + (P)`.**

Let `R = MR N = ℂ[X_{ij}]` be the polynomial ring in `2(N+1)` variables over `ℂ`, let `p` be a
prime ideal, `P ∉ p`, and `q` a minimal prime over `p ⊔ (P)`.  Then

  `ht q = ht p + 1`.

* `≤`: the catenary inequality for the polynomial ring `ℂ[σ]` gives
  `ht q ≤ ht p + ht (q ⧸ p)`, and `ht (q ⧸ p) ≤ 1` is Krull's principal ideal theorem relative to
  `p` (`Ideal.map_height_le_one_of_mem_minimalPrimes`).
* `≥`: `p < q` since `P ∈ q \ p`, and a strict inclusion of primes raises the height by at
  least one. -/
theorem height_minimalPrimes_sup_span_singleton {N : ℕ} (p : Ideal (MR N)) (hp : p.IsPrime)
    (P : MR N) (hP : P ∉ p) {q : Ideal (MR N)}
    (hq : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes) :
    q.height = p.height + 1 := by
  haveI := hp
  haveI := hq.isPrime
  -- `p ≤ q` and `P ∈ q`, but `P ∉ p`, so the inclusion `p < q` is strict.
  have hpq : p ≤ q := le_sup_left.trans hq.le
  have hPq : P ∈ q := hq.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))
  have hlt : p < q := lt_of_le_of_ne hpq (fun he => hP (he.symm ▸ hPq))
  refine le_antisymm ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  -- `ht q ≤ ht p + ht (q ⧸ p) ≤ ht p + 1`.
  calc q.height ≤ p.height + (q.map (Ideal.Quotient.mk p)).height :=
        mvPolynomial_catenary hpq
    _ ≤ p.height + 1 := add_le_add le_rfl (Ideal.map_height_le_one_of_mem_minimalPrimes hq)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.multiHom_minimalPrimes -/
section


namespace Work.BW.RB

/-- The minimal primes of a multihomogeneous ideal `I` of `MR N = ℂ[X_{i0}, X_{i1}]_i` are again
multihomogeneous.

Every minimal prime of `I` is the annihilator of a nonzero element of `MR N ⧸ I`, hence an
associated prime of `MR N ⧸ I` (Mathlib: minimal primes of the annihilator of a f.g. module are
associated primes). Since `I` is multihomogeneous, every torus scaling fixes `I` and therefore
permutes its associated primes; an associated prime fixed by all scalings is
multihomogeneous, which is `multiHom_assPrime`. -/
theorem multiHom_minimalPrimes {N : ℕ} (I : Ideal (MR N)) (hI : MultiHom N I) (q : Ideal (MR N))
    (hq : q ∈ I.minimalPrimes) : MultiHom N q := by
  have hann : Module.annihilator (MR N) ((MR N) ⧸ I) = I := Ideal.annihilator_quotient
  have hassoc : q ∈ associatedPrimes (MR N) ((MR N) ⧸ I) := by
    have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      (MR N) ((MR N) ⧸ I)
    rw [hann] at h
    exact h hq
  exact multiHom_assPrime I hI q hassoc

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.cut_homPiece_exists -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

open MvPolynomial

/-- The monomial `∏ᵢ X_{i0}^{cᵢ}` is multihomogeneous of multidegree `∑ᵢ cᵢ • eᵢ`. -/
private lemma bwLocal662_prod_X0_isWeightedHomogeneous {N : ℕ} (c : Fin (N + 1) → ℕ) :
    MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (c i))
      (∑ i : Fin (N + 1), c i • mdeg N (i, 0)) :=
  MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun i : Fin (N + 1) => (MvPolynomial.X (i, 0) : MR N) ^ (c i))
    (fun i : Fin (N + 1) => c i • mdeg N (i, 0))
    (fun i _ => (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N) (i, 0)).pow (c i))

/-- Evaluating the multidegrees `c i • e_i` at a coordinate `j` returns `c j`. -/
private lemma bwLocal662_sum_smul_mdeg_apply {N : ℕ} (c : Fin (N + 1) → ℕ) (j : Fin (N + 1)) :
    (∑ i : Fin (N + 1), c i • mdeg N (i, 0)) j = c j := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, mdeg, Finsupp.single_apply, smul_ite, smul_zero]
  simp

theorem cut_homPiece_exists {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (r s : Ideal (MR N)) (hr : r.IsPrime) (hsm : MultiHom N s) (hlt : r < s)
    (havr : ∀ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ∉ r) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ P : MR N, P ∈ homPiece N (k • D) ∧ P ∈ s ∧ P ∉ r := by
  classical
  -- Step 1: `s` is strictly larger than `r`, so `s` has an element outside `r`.
  have hsle : ¬ s ≤ r := (lt_iff_le_not_ge.mp hlt).2
  obtain ⟨Q, hQs, hQr⟩ : ∃ Q : MR N, Q ∈ s ∧ Q ∉ r := by
    by_contra h
    refine hsle (fun x hx => ?_)
    by_contra hxr
    exact h ⟨x, hx, hxr⟩
  -- Step 2: since `s` is multihomogeneous, one multihomogeneous component of `Q` is in `s \ r`.
  have hcomp : ∃ d : Fin (N + 1) →₀ ℕ,
      MvPolynomial.weightedHomogeneousComponent (mdeg N) d Q ∉ r := by
    by_contra h
    have hall : ∀ d : Fin (N + 1) →₀ ℕ,
        MvPolynomial.weightedHomogeneousComponent (mdeg N) d Q ∈ r := by
      intro d
      by_contra hd
      exact h ⟨d, hd⟩
    have hsupp : Function.support
        (fun m => MvPolynomial.weightedHomogeneousComponent (mdeg N) m Q) ⊆
        ↑(Q.support.image (fun e => Finsupp.weight (mdeg N) e)) := by
      intro m hm
      rw [Function.mem_support] at hm
      by_contra hmem
      refine hm (MvPolynomial.weightedHomogeneousComponent_eq_zero' m Q ?_)
      intro e he hwe
      exact hmem (Finset.mem_image.mpr ⟨e, he, hwe⟩)
    have hsum : (∑ᶠ m, MvPolynomial.weightedHomogeneousComponent (mdeg N) m Q) ∈ r := by
      rw [finsum_eq_sum_of_support_subset
        (fun m => MvPolynomial.weightedHomogeneousComponent (mdeg N) m Q) hsupp]
      exact Ideal.sum_mem r (fun m _ => hall m)
    rw [MvPolynomial.sum_weightedHomogeneousComponent] at hsum
    exact hQr hsum
  obtain ⟨d0, hd0notr⟩ := hcomp
  have hd0s : MvPolynomial.weightedHomogeneousComponent (mdeg N) d0 Q ∈ s := hsm Q hQs d0
  have hd0hom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) d0 Q) d0 :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := mdeg N) d0 Q
  -- Step 3: choose the ray degree `k` and the correcting monomial.
  set k : ℕ := 1 + ∑ i : Fin (N + 1), d0 i with hk
  have hk1 : 1 ≤ k := by omega
  have hd0le : ∀ i, d0 i ≤ k := by
    intro i
    have h1 : d0 i ≤ ∑ j : Fin (N + 1), d0 j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hkD : ∀ i, d0 i ≤ k * D i := by
    intro i
    refine le_trans (hd0le i) ?_
    simpa [Nat.mul_one] using Nat.mul_le_mul_left k (hD i)
  set a : Fin (N + 1) → ℕ := fun i => k * D i - d0 i with ha
  set M : MR N := ∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (a i) with hM
  have hMhom : MvPolynomial.IsWeightedHomogeneous (mdeg N) M
      (∑ i : Fin (N + 1), a i • mdeg N (i, 0)) := by
    rw [hM]
    exact bwLocal662_prod_X0_isWeightedHomogeneous a
  have hsum_eq : d0 + (∑ i : Fin (N + 1), a i • mdeg N (i, 0)) = k • D := by
    ext j
    have h1 : (∑ i : Fin (N + 1), a i • mdeg N (i, 0)) j = k * D j - d0 j := by
      rw [bwLocal662_sum_smul_mdeg_apply a j, ha]
    rw [Finsupp.add_apply, h1, Finsupp.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_id]
    exact Nat.add_sub_cancel' (hkD j)
  have hPhom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) d0 Q * M) (k • D) := by
    have h := hd0hom.mul hMhom
    rwa [hsum_eq] at h
  -- Step 4: the monomial `M` is not in `r` (its factors `X_{i0}` are not, `r` is prime).
  have hMnotr : M ∉ r := by
    intro hmem
    rw [hM] at hmem
    rw [hr.prod_mem_iff] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    exact (fun hx => havr i (hr.mem_of_pow_mem (a i) hx)) hi
  refine ⟨k, hk1, MvPolynomial.weightedHomogeneousComponent (mdeg N) d0 Q * M, ?_, ?_, ?_⟩
  · rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact hPhom
  · have h := Ideal.mul_mem_left s M hd0s
    rwa [mul_comm] at h
  · intro hmem
    rcases hr.mem_or_mem hmem with h | h
    · exact hd0notr h
    · exact hMnotr h

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.srelcut_rayHilb_pos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedVariables false

namespace Work.BW.RB

open Work.BW

/-!
# Positivity of the ray Hilbert function along `tD`

For a multihomogeneous prime `r ⊂ ℂ[X_{i0}, X_{i1} : i]` whose zero locus is not swallowed by a
coordinate hyperplane `{X_{i0} = 0}` — precisely, such that the monomial
`∏ᵢ X_{i0}^{t Dᵢ}` (of multidegree `tD`) does not lie in `r` for any `t` — the `tD`-th
multigraded piece of the quotient `R ⧸ r` is nonzero.  Hence `rayHilb N D r t ≥ 1`: the monomial
itself is a nonzero element of the piece `homPiece N (tD)`, and a nonzero quotient over the field
`ℂ` has `finrank ≥ 1`.

This is the "cut" lemma feeding `Srel N D r = (N+1)! · rayDeg N D r` and its monotonicity
statements: it is what stops the ray Hilbert polynomial from collapsing to `0`.
-/

/-- The monomial `∏ᵢ X_{i0}^{dᵢ}` has multidegree `d`, hence lies in the piece `homPiece N d`. -/
private lemma bwLocal663_prod_X_pow_mem_homPiece {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (d i)) ∈ homPiece N d := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hprod : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (d i))
      (∑ i : Fin (N + 1), (d i) • mdeg N (i, 0)) := by
    apply MvPolynomial.IsWeightedHomogeneous.prod (R := ℂ) (σ := Fin (N + 1) × Fin 2)
      (ι := Fin (N + 1)) Finset.univ (fun i => MvPolynomial.X (i, 0) ^ (d i))
      (fun i => (d i) • mdeg N (i, 0))
    intro i _
    exact (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N) (i, 0)).pow (d i)
  convert hprod using 2
  ext j
  simp [mdeg, Finsupp.smul_single]

/-- If the ray monomial `∏ᵢ X_{i0}^{t Dᵢ}` avoids the prime `r`, the `tD`-th piece of `R ⧸ r`
is nonzero, i.e. `rayHilb N D r t ≥ 1`. -/
theorem srelcut_rayHilb_pos {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (r : Ideal (MR N)) (hr : r.IsPrime)
    (hav : ∀ t : ℕ, (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)) ∉ r)
    (t : ℕ) : 1 ≤ rayHilb N D r t := by
  -- The ray monomial of degree `tD` survives in `R ⧸ r`: it lies in the piece `homPiece N (tD)`
  -- and is not in `r`.
  set m : MR N := ∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i) with hm
  have hmem : m ∈ homPiece N (t • D) := by
    rw [hm]
    have h1 : (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i))
        = (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ ((t • D) i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rfl
    rw [h1]
    exact bwLocal663_prod_X_pow_mem_homPiece (t • D)
  have hmnot : m ∉ r := by
    rw [hm]
    exact hav t
  -- Hence its class in the quotient is nonzero, so the quotient is nontrivial.
  have hneq : (Submodule.Quotient.mk (p := Submodule.comap (homPiece N (t • D)).subtype
      (r.restrictScalars ℂ)) ⟨m, hmem⟩ : ↥(homPiece N (t • D)) ⧸
      Submodule.comap (homPiece N (t • D)).subtype (r.restrictScalars ℂ)) ≠ 0 := by
    intro hzero
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    exact hmnot (by simpa [Submodule.mem_comap] using hzero)
  have hfin : Module.Finite ℂ ↥(homPiece N (t • D)) := rayHilb_finite N (t • D)
  have hnt : Nontrivial (↥(homPiece N (t • D)) ⧸
      Submodule.comap (homPiece N (t • D)).subtype (r.restrictScalars ℂ)) :=
    nontrivial_of_ne _ _ hneq
  have hpos : 0 < rayHilb N D r t := by
    rw [rayHilb]
    exact Module.finrank_pos
  omega

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.srelcut_diagonal_c -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The "diagonal" ideal of `MR N = ℂ[X_{i,0}, X_{i,1}]_{i : Fin (N+1)}`

For a point `y : Fin (N+1) × Fin 2 → ℂ` whose first coordinates `y (i,0)` do not vanish, we
consider the ideal `K` of `MR N` spanned by the `N+1` "diagonal" linear forms

  `L_i = C (y (i,0)) * X (i,1) - C (y (i,1)) * X (i,0)`   (`i : Fin (N+1)`),

and prove that `K` is prime of height `N+1`, multihomogeneous, and that no monomial
`∏_i X (i,0) ^ (t * D i)` lies in it.

## Route

Let `c i = y (i,1) / y (i,0)`.  The substitution `Φ : MR N →+* ℂ[X_0,…,X_N]` with
`X (i,0) ↦ X i` and `X (i,1) ↦ C (c i) * X i` is surjective (the section `s`, `X i ↦ X (i,0)`,
satisfies `Φ ∘ s = id`) and its kernel is exactly `K`: one inclusion is immediate, and for the
other we show `F - s (Φ F) ∈ K` for every `F` — the substitution `s ∘ Φ` replaces `X (i,1)` by
`C (c i) * X (i,0)`, which differs from `X (i,1)` by a unit multiple of the generator `L_i`.
Hence `MR N ⧸ K ≅ ℂ[X_0,…,X_N]`, which gives primality, the multihomogeneity (through the
multidegree grading), the height `2(N+1) - (N+1) = N+1` and the monomial statement.
-/

namespace Work.BW.RB

open MvPolynomial

noncomputable section

/-! ## The substitution and the ideal -/

/-- The substitution `X (i,0) ↦ X i`, `X (i,1) ↦ C (y (i,1) / y (i,0)) * X i`. -/
noncomputable def diagΦ (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) :
    MR N →+* MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun v : Fin (N + 1) × Fin 2 =>
      if (v.2 : Fin 2) = 0 then (MvPolynomial.X v.1 : MvPolynomial (Fin (N + 1)) ℂ)
      else MvPolynomial.C (y (v.1, 1) / y (v.1, 0)) * MvPolynomial.X v.1)

/-- The section `X i ↦ X (i,0)`. -/
noncomputable def diagSec (N : ℕ) : MvPolynomial (Fin (N + 1)) ℂ →+* MR N :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (N + 1) => (MvPolynomial.X (i, 0) : MR N))

/-- The substitution `X (i,0) ↦ X (i,0)`, `X (i,1) ↦ C (y (i,1) / y (i,0)) * X (i,0)`. -/
noncomputable def diagρ (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) : MR N →+* MR N :=
  (diagSec N).comp (diagΦ N y)

/-- The ideal spanned by the diagonal forms
`C (y (i,0)) * X (i,1) - C (y (i,1)) * X (i,0)`. -/
noncomputable def diagIdeal (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) : Ideal (MR N) :=
  Ideal.span (Set.range (fun i : Fin (N + 1) =>
    (MvPolynomial.C (y (i, 0)) : MR N) * (MvPolynomial.X (i, 1) : MR N)
      - (MvPolynomial.C (y (i, 1)) : MR N) * (MvPolynomial.X (i, 0) : MR N)))

lemma diagΦ_X_zero (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) (i : Fin (N + 1)) :
    diagΦ N y (MvPolynomial.X (i, 0)) = MvPolynomial.X i := by
  simp [diagΦ]

lemma diagΦ_X_one (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) (i : Fin (N + 1)) :
    diagΦ N y (MvPolynomial.X (i, 1))
      = MvPolynomial.C (y (i, 1) / y (i, 0)) * MvPolynomial.X i := by
  simp [diagΦ]

lemma diagΦ_C (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) (a : ℂ) :
    diagΦ N y (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [diagΦ]

lemma diagSec_X (N : ℕ) (i : Fin (N + 1)) :
    diagSec N (MvPolynomial.X i) = (MvPolynomial.X (i, 0) : MR N) := by
  simp [diagSec]

lemma diagSec_C (N : ℕ) (a : ℂ) : diagSec N (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [diagSec]

lemma diagρ_X_zero (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) (i : Fin (N + 1)) :
    diagρ N y (MvPolynomial.X (i, 0)) = (MvPolynomial.X (i, 0) : MR N) := by
  simp [diagρ, diagΦ_X_zero, diagSec_X]

lemma diagρ_X_one (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) (i : Fin (N + 1)) :
    diagρ N y (MvPolynomial.X (i, 1))
      = (MvPolynomial.C (y (i, 1) / y (i, 0)) : MR N) * MvPolynomial.X (i, 0) := by
  simp [diagρ, diagΦ_X_one, diagSec]

lemma diagρ_C (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) (a : ℂ) :
    diagρ N y (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [diagρ, diagΦ_C, diagSec_C]

lemma diagΦ_comp_diagSec (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) :
    (diagΦ N y).comp (diagSec N) = RingHom.id (MvPolynomial (Fin (N + 1)) ℂ) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [diagΦ_C, diagSec_C]
  · simp [diagΦ_X_zero, diagSec_X]

/-! ## The reduction `F - (s ∘ Φ) F ∈ K` -/

/-- The generator corresponding to `i` lies in `K`, multiplied by the unit `C (y (i,0))⁻¹`. -/
lemma diag_sub_X1 (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) (i : Fin (N + 1)) :
    (MvPolynomial.X (i, 1) : MR N)
        - (MvPolynomial.C (y (i, 1) / y (i, 0)) : MR N) * MvPolynomial.X (i, 0)
      ∈ diagIdeal N y := by
  have hg : (MvPolynomial.C (y (i, 0)) : MR N) * MvPolynomial.X (i, 1)
      - (MvPolynomial.C (y (i, 1)) : MR N) * MvPolynomial.X (i, 0) ∈ diagIdeal N y :=
    Ideal.subset_span ⟨i, rfl⟩
  have h2 := Ideal.mul_mem_left (diagIdeal N y) (MvPolynomial.C ((y (i, 0))⁻¹)) hg
  convert h2 using 1
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ (hy i),
    MvPolynomial.C_1, one_mul, ← MvPolynomial.C_mul]
  rw [div_eq_inv_mul]

/-- For every `F`, the difference `F - (s ∘ Φ) F` lies in `K`. -/
lemma diag_reduce (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) :
    ∀ F : MR N, F - diagρ N y F ∈ diagIdeal N y := by
  intro F
  have hvar0 : ∀ i : Fin (N + 1),
      MvPolynomial.X (i, 0) - diagρ N y (MvPolynomial.X (i, 0)) ∈ diagIdeal N y := by
    intro i; rw [diagρ_X_zero, sub_self]; exact (diagIdeal N y).zero_mem
  have hvar1 : ∀ i : Fin (N + 1),
      MvPolynomial.X (i, 1) - diagρ N y (MvPolynomial.X (i, 1)) ∈ diagIdeal N y := by
    intro i; rw [diagρ_X_one]; exact diag_sub_X1 N y hy i
  have hvar : ∀ v : Fin (N + 1) × Fin 2,
      MvPolynomial.X v - diagρ N y (MvPolynomial.X v) ∈ diagIdeal N y := by
    rintro ⟨i, j⟩
    fin_cases j
    · exact hvar0 i
    · exact hvar1 i
  refine MvPolynomial.induction_on (motive := fun F => F - diagρ N y F ∈ diagIdeal N y) F
    (fun a => ?_) (fun p q hp hq => ?_) (fun p n hp => ?_)
  · rw [diagρ_C, sub_self]
    exact (diagIdeal N y).zero_mem
  · rw [map_add]
    convert (diagIdeal N y).add_mem hp hq using 1
    ring
  · rw [map_mul]
    have hx := hvar n
    have : p * MvPolynomial.X n - diagρ N y p * diagρ N y (MvPolynomial.X n)
        = (p - diagρ N y p) * MvPolynomial.X n
          + diagρ N y p * (MvPolynomial.X n - diagρ N y (MvPolynomial.X n)) := by
      ring
    rw [this]
    exact (diagIdeal N y).add_mem ((diagIdeal N y).mul_mem_right _ hp)
      ((diagIdeal N y).mul_mem_left _ hx)

/-- **The ideal is the kernel of `Φ`.** -/
lemma diagIdeal_eq_ker (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) :
    diagIdeal N y = RingHom.ker (diagΦ N y) := by
  refine le_antisymm ?_ ?_
  · rw [diagIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine RingHom.mem_ker.mpr ?_
    simp only [map_sub, map_mul, diagΦ_C, diagΦ_X_zero, diagΦ_X_one]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_div_cancel₀ (y (i, 1)) (hy i), sub_self]
  · intro F hF
    have hF0 : diagΦ N y F = 0 := RingHom.mem_ker.mp hF
    have h := diag_reduce N y hy F
    have h0 : diagρ N y F = 0 := by rw [diagρ, RingHom.comp_apply, hF0, map_zero]
    rwa [h0, sub_zero] at h

/-! ## Multihomogeneity -/

/-- An ideal generated by multihomogeneous elements is multihomogeneous. -/
lemma srelDiag_multiHom_span {N : ℕ} (S : Set (MR N))
    (hS : ∀ x ∈ S, ∃ d : Fin (N + 1) →₀ ℕ, x ∈ homPiece N d) :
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

/-- Each diagonal generator is multihomogeneous of multidegree `e_i`. -/
lemma srelDiag_gen_homPiece (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) :
    ∀ x ∈ Set.range (fun i : Fin (N + 1) =>
      (MvPolynomial.C (y (i, 0)) : MR N) * (MvPolynomial.X (i, 1) : MR N)
        - (MvPolynomial.C (y (i, 1)) : MR N) * (MvPolynomial.X (i, 0) : MR N)),
    ∃ d, x ∈ homPiece N d := by
  rintro _ ⟨i, rfl⟩
  refine ⟨Finsupp.single i 1, ?_⟩
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hA : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.C (y (i, 0)) : MR N) * MvPolynomial.X (i, 1)) (Finsupp.single i 1) := by
    have h := (MvPolynomial.isWeightedHomogeneous_C (mdeg N) (y (i, 0))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, 1))
    simpa [mdeg] using h
  have hB : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((MvPolynomial.C (y (i, 1)) : MR N) * MvPolynomial.X (i, 0)) (Finsupp.single i 1) := by
    have h := (MvPolynomial.isWeightedHomogeneous_C (mdeg N) (y (i, 1))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, 0))
    simpa [mdeg] using h
  exact hA.sub hB

lemma diagIdeal_multiHom (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) :
    MultiHom N (diagIdeal N y) :=
  srelDiag_multiHom_span _ (srelDiag_gen_homPiece N y)

/-! ## Primality and height -/

lemma diagIdeal_isPrime (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) : (diagIdeal N y).IsPrime :=
  (diagIdeal_eq_ker N y hy).symm ▸ RingHom.ker_isPrime (diagΦ N y)

/-- `dim ℂ[X_0, …, X_{n-1}] = n`. -/
lemma srelDiag_ringKrullDim_mvPoly (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) ℂ) = ((n : ℕ) : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing (ι := Fin n) (R := ℂ),
    ringKrullDim_eq_zero_of_field]
  simp [Nat.card_eq_fintype_card]

lemma diagIdeal_height (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) :
    (diagIdeal N y).height = ((N + 1 : ℕ) : ℕ∞) := by
  have hK := diagIdeal_eq_ker N y hy
  haveI hprime : (diagIdeal N y).IsPrime := hK.symm ▸ RingHom.ker_isPrime (diagΦ N y)
  have hsurj : Function.Surjective (diagΦ N y) := fun q =>
    ⟨diagSec N q, by
      have h := DFunLike.congr_fun (diagΦ_comp_diagSec N y) q
      simpa using h⟩
  have e : MR N ⧸ diagIdeal N y ≃+* MvPolynomial (Fin (N + 1)) ℂ :=
    hK.symm ▸ RingHom.quotientKerEquivOfSurjective hsurj
  have hdim := mvpoly_dim_formula (σ := Fin (N + 1) × Fin 2) (p := diagIdeal N y)
  have hR : ringKrullDim (MR N) = ((2 * (N + 1) : ℕ) : WithBot ℕ∞) := by
    show ringKrullDim (MvPolynomial (Fin (N + 1) × Fin 2) ℂ) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing
        (ι := Fin (N + 1) × Fin 2) (R := ℂ),
      ringKrullDim_eq_zero_of_field]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, zero_add]
    ring
  rw [hR, ringKrullDim_eq_of_ringEquiv e, srelDiag_ringKrullDim_mvPoly (N + 1)] at hdim
  have hcoe : ((diagIdeal N y).height : WithBot ℕ∞) + ((N + 1 : ℕ) : WithBot ℕ∞)
      = (((diagIdeal N y).height + ((N + 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) :=
    (WithBot.coe_add (diagIdeal N y).height (((N + 1 : ℕ) : ℕ∞))).symm
  rw [hcoe] at hdim
  have hnat : (diagIdeal N y).height + ((N + 1 : ℕ) : ℕ∞) = (((2 * (N + 1) : ℕ)) : ℕ∞) :=
    WithBot.coe_inj.mp hdim
  have hne : (diagIdeal N y).height ≠ ⊤ := by
    intro h
    rw [h] at hnat
    rw [top_add] at hnat
    exact ENat.natCast_ne_top (2 * (N + 1)) hnat.symm
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at hnat
  rw [← Nat.cast_add] at hnat
  have h2 : n + (N + 1) = 2 * (N + 1) := ENat.natCast_inj.mp hnat
  rw [← hn, show n = N + 1 from by omega]

/-! ## The monomials `∏ X (i,0) ^ (t * D i)` are not in the ideal -/

lemma diag_mono_notMem (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) (D : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i))
      ∉ diagIdeal N y := by
  intro hF
  have hF0 : diagΦ N y (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)) = 0 :=
    RingHom.mem_ker.mp ((diagIdeal_eq_ker N y hy) ▸ hF)
  rw [map_prod] at hF0
  simp only [map_pow, diagΦ_X_zero] at hF0
  exact (Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (MvPolynomial.X_ne_zero i))) hF0

end

end Work.BW.RB

namespace Work.BW.RB

theorem srelcut_diagonal_c {N : ℕ} (D : Fin (N + 1) →₀ ℕ)
    (y : Fin (N + 1) × Fin 2 → ℂ) (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) :
    (Ideal.span (Set.range (fun i : Fin (N + 1) =>
      (MvPolynomial.C (y (i, 0)) : MR N) * (MvPolynomial.X (i, 1) : MR N)
        - (MvPolynomial.C (y (i, 1)) : MR N) * (MvPolynomial.X (i, 0) : MR N)))).IsPrime ∧
    (Ideal.span (Set.range (fun i : Fin (N + 1) =>
      (MvPolynomial.C (y (i, 0)) : MR N) * (MvPolynomial.X (i, 1) : MR N)
        - (MvPolynomial.C (y (i, 1)) : MR N) * (MvPolynomial.X (i, 0) : MR N)))).height = ((N + 1 : ℕ) : ℕ∞) ∧
    MultiHom N (Ideal.span (Set.range (fun i : Fin (N + 1) =>
      (MvPolynomial.C (y (i, 0)) : MR N) * (MvPolynomial.X (i, 1) : MR N)
        - (MvPolynomial.C (y (i, 1)) : MR N) * (MvPolynomial.X (i, 0) : MR N)))) ∧
    (∀ t : ℕ, (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)) ∉
      Ideal.span (Set.range (fun i : Fin (N + 1) =>
        (MvPolynomial.C (y (i, 0)) : MR N) * (MvPolynomial.X (i, 1) : MR N)
          - (MvPolynomial.C (y (i, 1)) : MR N) * (MvPolynomial.X (i, 0) : MR N)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact diagIdeal_isPrime N y hy
  · exact diagIdeal_height N y hy
  · exact diagIdeal_multiHom N y
  · intro t
    exact diag_mono_notMem N y hy D t

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.eval_scale_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Evaluating a multihomogeneous polynomial at a torus-scaled point

`MR N = ℂ[X_{i,0},X_{i,1} : i ≤ N]` is the homogeneous coordinate ring of `(P¹)^{N+1}`, and
`homPiece N d` is the multihomogeneous piece of multidegree `d` (both variables `X_{i,0},X_{i,1}`
have weight `eᵢ`).  The torus acts by `X_{i,j} ↦ lamᵢ X_{i,j}` (`scaleEnd N lam`).

The main result: if `p` is multihomogeneous of multidegree `d`, then at any point `x` of the
affine chart,
`eval (fun (i,j) => lamᵢ * x (i,j)) p = (∏ᵢ lamᵢ^{dᵢ}) * eval x p`.
-/

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-- The weight product `∏_{v} lam_{v.1} ^ (m v)` attached to an exponent vector `m` is `wtPow`
at the weighted degree of `m` (the `i`-th coordinate of the weighted degree is `m (i,0)+m (i,1)`,
so `∏_{v} lam_{v.1}^{m v} = ∏_i lam_i^{m (i,0)+m (i,1)}`). -/
lemma prod_lam_pow_eq_wtPow_weight (lam : Fin (N + 1) → ℂ)
    (m : (Fin (N + 1) × Fin 2) →₀ ℕ) :
    (∏ v : Fin (N + 1) × Fin 2, lam v.1 ^ (m v)) =
      wtPow N lam (Finsupp.weight (mdeg N) m) := by
  rw [wtPow, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_two, ← pow_add, weight_mdeg_apply]

/-- The same weight product restricted to the support of `m`. -/
lemma prod_lam_pow_support_eq_wtPow_weight (lam : Fin (N + 1) → ℂ)
    (m : (Fin (N + 1) × Fin 2) →₀ ℕ) :
    (∏ v ∈ m.support, lam v.1 ^ (m v)) =
      wtPow N lam (Finsupp.weight (mdeg N) m) := by
  rw [← prod_lam_pow_eq_wtPow_weight lam m]
  exact (Finset.prod_subset (Finset.subset_univ _) fun x _ hx => by
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero])

/-- The scaling endomorphism `X_{i,j} ↦ lamᵢ X_{i,j}` applied to the monomial `c X^m`:
it picks up the weight product `∏_v lam_{v.1}^{m v}` of the exponent vector. -/
lemma scaleEnd_monomial (lam : Fin (N + 1) → ℂ) (m : (Fin (N + 1) × Fin 2) →₀ ℕ) (c : ℂ) :
    scaleEnd N lam (MvPolynomial.monomial m c) =
      MvPolynomial.C (c * wtPow N lam (Finsupp.weight (mdeg N) m)) *
        MvPolynomial.monomial m 1 := by
  rw [scaleEnd, MvPolynomial.aeval_monomial, MvPolynomial.monic_monomial_eq,
    MvPolynomial.algebraMap_eq]
  have hkey : (m.prod fun i k => (MvPolynomial.C (lam i.1) * MvPolynomial.X i) ^ k : MR N) =
      MvPolynomial.C (wtPow N lam (Finsupp.weight (mdeg N) m)) *
        (m.prod fun n e => MvPolynomial.X n ^ e : MR N) := by
    have h1 : (m.prod fun i k => (MvPolynomial.C (lam i.1) * MvPolynomial.X i) ^ k : MR N) =
        ∏ i ∈ m.support, (MvPolynomial.C (lam i.1) * MvPolynomial.X i) ^ (m i) := by
      simp [Finsupp.prod]
    have h2 : (m.prod fun n e => MvPolynomial.X n ^ e : MR N) =
        ∏ i ∈ m.support, MvPolynomial.X i ^ (m i) := by
      simp [Finsupp.prod]
    rw [h1, h2]
    have h3 : (∏ i ∈ m.support, (MvPolynomial.C (lam i.1) * MvPolynomial.X i) ^ (m i) : MR N) =
        (∏ i ∈ m.support, MvPolynomial.C ((lam i.1) ^ (m i))) *
          (∏ i ∈ m.support, MvPolynomial.X i ^ (m i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, MvPolynomial.C_pow]
    rw [h3]
    have h4 : (∏ i ∈ m.support, MvPolynomial.C ((lam i.1) ^ (m i)) : MR N) =
        MvPolynomial.C (∏ i ∈ m.support, lam i.1 ^ (m i)) := by rw [map_prod]
    rw [h4, prod_lam_pow_support_eq_wtPow_weight]
  rw [hkey, ← mul_assoc, ← MvPolynomial.C_mul]

/-- A multihomogeneous polynomial of multidegree `d` is an eigenvector of the scaling
endomorphism, with eigenvalue `wtPow N lam d`. -/
lemma scaleEnd_eq_of_mem_homPiece (lam : Fin (N + 1) → ℂ) {d : Fin (N + 1) →₀ ℕ}
    {p : MR N} (hp : p ∈ homPiece N d) :
    scaleEnd N lam p = MvPolynomial.C (wtPow N lam d) * p := by
  have hpH : p.IsWeightedHomogeneous (mdeg N) d := hp
  refine MvPolynomial.IsWeightedHomogeneous.induction_on
    (w := mdeg N) (m := d)
    (motive := fun p _ => scaleEnd N lam p = MvPolynomial.C (wtPow N lam d) * p)
    ?_ ?_ ?_ hpH
  · simp
  · intro p q hp hq ihp ihq
    rw [map_add, ihp, ihq, mul_add]
  · intro m r hm
    rw [scaleEnd_monomial, hm, MvPolynomial.C_mul_monomial, mul_one]
    rw [MvPolynomial.C_mul_monomial, mul_comm r]

theorem eval_scale_homPiece {N : ℕ} (d : Fin (N + 1) →₀ ℕ) (p : MR N) (hp : p ∈ homPiece N d)
    (lam : Fin (N + 1) → ℂ) (x : Fin (N + 1) × Fin 2 → ℂ) :
    MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => lam v.1 * x v) p =
      wtPow N lam d * MvPolynomial.eval x p := by
  have h1 : MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => lam v.1 * x v) p =
      MvPolynomial.eval x (scaleEnd N lam p) := by
    rw [← MvPolynomial.aeval_eq_eval (fun v : Fin (N + 1) × Fin 2 => lam v.1 * x v),
      ← MvPolynomial.aeval_eq_eval x]
    have hcomp : (MvPolynomial.aeval x).comp (scaleEnd N lam)
        = MvPolynomial.aeval (fun v : Fin (N + 1) × Fin 2 => lam v.1 * x v) := by
      rw [scaleEnd, MvPolynomial.comp_aeval]
      congr 1
      funext v
      simp
    rw [← hcomp]
    rfl
  rw [h1, scaleEnd_eq_of_mem_homPiece lam hp, map_mul, MvPolynomial.eval_C]

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.srelcut_prime_le_diagonal -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `srelcut_prime_le_diagonal`

Let `R = MR N = ℂ[X_{i,0}, X_{i,1} : i ∈ Fin (N+1)]` be the homogeneous coordinate ring of
`(P¹)^{N+1}` and let `y` be a point of the big torus chart (`y (i,0) ≠ 0` for all `i`).  Put

* `ptIdeal N y = ker (eval y)`, the maximal ideal of the point `y`;
* `diagIdeal N y = ⟨y_{i0} X_{i,1} - y_{i1} X_{i,0}⟩`, the ideal of the closure of the
  `(ℂ*)^{N+1}`-orbit through `y`, i.e. the cone over the "diagonal" point `(1, y_{i1}/y_{i0})`.

Then every **multihomogeneous** prime ideal `r ≤ ptIdeal N y` satisfies `r ≤ diagIdeal N y`:
a torus invariant closed subvariety of `(P¹)^{N+1}` passing through `[y]` contains the whole
diagonal line through `[y]`.

## Proof

Decompose `f ∈ r` into its multihomogeneous components `f_d` (`MultiHom N r`), each of which also
lies in `ptIdeal N y`.  For a single multihomogeneous `g ∈ homPiece N d` with `eval y g = 0` the
argument is:

* the cone point `z = (1, y_{i1}/y_{i0})` is obtained from `y` by the torus rescaling
  `X_{i,j} ↦ y_{i0} X_{i,j}`, and a multihomogeneous polynomial is an eigenvector of every such
  rescaling with eigenvalue `∏ᵢ y_{i0}^{dᵢ} ≠ 0` (`Work.BW.eval_scale_homPiece`); hence
  `eval z g = 0`;
* `diagΦ y` is the substitution `X_{i,0} ↦ X_i`, `X_{i,1} ↦ (y_{i1}/y_{i0}) X_i`, whose kernel is
  `diagIdeal N y`; evaluating `diagΦ y g` at an arbitrary point `a` is evaluating `g` at the
  torus rescaling of the cone point `z` by `a`, hence again an eigenvector value, and it vanishes:
  `eval a (diagΦ y g) = (∏ᵢ a_i^{dᵢ}) · eval z g = 0`;
* `MvPolynomial.funext` (ℂ is infinite) then gives `diagΦ y g = 0`, i.e. `g ∈ diagIdeal N y`.

Finally `f = ∑ᶠ d, f_d ∈ diagIdeal N y` because an ideal is closed under finite sums. -/

namespace Work.BW.RB

open MvPolynomial

noncomputable section

variable {N : ℕ}

/-- The cone point `(1, y_{i1}/y_{i0})` over the diagonal point of `y`. -/
def diagConePt (N : ℕ) (y : Fin (N + 1) × Fin 2 → ℂ) : Fin (N + 1) × Fin 2 → ℂ :=
  fun v => if v.2 = 0 then 1 else y (v.1, 1) / y (v.1, 0)

lemma diagConePt_apply_zero (y : Fin (N + 1) × Fin 2 → ℂ) (i : Fin (N + 1)) :
    diagConePt N y (i, 0) = 1 := by
  simp [diagConePt]

lemma diagConePt_apply_one (y : Fin (N + 1) × Fin 2 → ℂ) (i : Fin (N + 1)) :
    diagConePt N y (i, 1) = y (i, 1) / y (i, 0) := by
  simp [diagConePt]

/-- `wtPow N lam d = ∏ᵢ lamᵢ^{dᵢ}` does not vanish as soon as no `lamᵢ` does. -/
lemma wtPow_ne_zero {d : Fin (N + 1) →₀ ℕ} {lam : Fin (N + 1) → ℂ}
    (h : ∀ i, lam i ≠ 0) : wtPow N lam d ≠ 0 := by
  rw [wtPow]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

/-- Evaluating the substitution `diagΦ y` at a point `a` is evaluating at the point
`(aᵢ, aᵢ · y_{i1}/y_{i0})`, i.e. the torus rescaling by `a` of the cone point `diagConePt y`. -/
lemma eval_diagΦ_apply (y : Fin (N + 1) × Fin 2 → ℂ) (a : Fin (N + 1) → ℂ) (g : MR N) :
    MvPolynomial.eval a (diagΦ N y g) =
      MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => a v.1 * diagConePt N y v) g := by
  have h : (MvPolynomial.eval a).comp (diagΦ N y) =
      MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => a v.1 * diagConePt N y v) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [diagΦ]
    · obtain ⟨i, j⟩ := v
      fin_cases j <;> simp [diagΦ, diagConePt, mul_comm]
  exact DFunLike.congr_fun h g

/-- **Scaling to the cone point.** A multihomogeneous polynomial of multidegree `d` vanishing at
`y` vanishes at the cone point `(1, y_{i1}/y_{i0})`. -/
lemma eval_diagConePt_eq_zero {d : Fin (N + 1) →₀ ℕ} {g : MR N} (hg : g ∈ homPiece N d)
    (y : Fin (N + 1) × Fin 2 → ℂ) (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0)
    (hev : MvPolynomial.eval y g = 0) : MvPolynomial.eval (diagConePt N y) g = 0 := by
  have hpt : (fun v : Fin (N + 1) × Fin 2 => y (v.1, 0) * diagConePt N y v) = y := by
    funext v
    obtain ⟨i, j⟩ := v
    rcases eq_or_ne j 0 with hj | hj
    · rw [hj, diagConePt_apply_zero, mul_one]
    · have hj1 : j = 1 := by have := j.isLt; omega
      rw [hj1, diagConePt_apply_one, mul_div_cancel₀ (y (i, 1)) (hy i)]
  have hw : wtPow N (fun i => y (i, 0)) d ≠ 0 := wtPow_ne_zero fun i => hy i
  have hscale := eval_scale_homPiece d g hg (fun i => y (i, 0)) (diagConePt N y)
  rw [hpt, hev] at hscale
  exact (mul_eq_zero.mp hscale.symm).resolve_left hw

/-- A multihomogeneous polynomial of multidegree `d` vanishing at `y` lies in `diagIdeal y`. -/
lemma homPiece_eval_zero_mem_diagIdeal {d : Fin (N + 1) →₀ ℕ} {g : MR N}
    (hg : g ∈ homPiece N d) (y : Fin (N + 1) × Fin 2 → ℂ)
    (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) (hev : MvPolynomial.eval y g = 0) :
    g ∈ diagIdeal N y := by
  rw [diagIdeal_eq_ker N y hy, RingHom.mem_ker]
  have hz : MvPolynomial.eval (diagConePt N y) g = 0 := eval_diagConePt_eq_zero hg y hy hev
  refine MvPolynomial.funext fun a => ?_
  rw [eval_diagΦ_apply y a g, eval_scale_homPiece d g hg a (diagConePt N y), hz, mul_zero,
    map_zero]

theorem srelcut_prime_le_diagonal {N : ℕ} (r : Ideal (MR N)) (hr : r.IsPrime) (hrm : MultiHom N r)
    (y : Fin (N + 1) × Fin 2 → ℂ) (hy : ∀ i : Fin (N + 1), y (i, 0) ≠ 0) (hry : r ≤ ptIdeal N y) :
    r ≤ diagIdeal N y := by
  intro f hf
  have key : ∀ d : Fin (N + 1) →₀ ℕ,
      weightedHomogeneousComponent (mdeg N) d f ∈ diagIdeal N y := by
    intro d
    have hd : weightedHomogeneousComponent (mdeg N) d f ∈ homPiece N d :=
      weightedHomogeneousComponent_mem (mdeg N) f d
    have hmr : weightedHomogeneousComponent (mdeg N) d f ∈ r := hrm f hf d
    have hev : MvPolynomial.eval y (weightedHomogeneousComponent (mdeg N) d f) = 0 := by
      have h1 : weightedHomogeneousComponent (mdeg N) d f ∈ ptIdeal N y := hry hmr
      rwa [ptIdeal, RingHom.mem_ker] at h1
    exact homPiece_eval_zero_mem_diagIdeal hd y hy hev
  rw [← sum_weightedHomogeneousComponent (mdeg N) f, ← Ideal.Quotient.eq_zero_iff_mem]
  rw [map_finsum (Ideal.Quotient.mk (diagIdeal N y))
    (weightedHomogeneousComponent_finsupp (w := mdeg N) f)]
  exact finsum_eq_zero_of_forall_eq_zero fun d =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (key d)

end

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.srel_cut_prime -/
section


set_option linter.style.haveILetI false

namespace Work.BW.RB

open MvPolynomial

noncomputable section

/-!
# The one-step cut of `Srel` by a prime

`Srel N D J = ∑_{q ∈ Min J, q admissible} length_J(q) · H(q; D)` is Philippon's `S^𝒰 H(J; D)`
(the sum of `length × rayDeg` over the minimal primes of `J` meeting the cone over
`G = G_a × G_m^N`).  The main result here is that cutting a **prime** `p` by a multihomogeneous
element `P` of multidegree exactly `D` with `P ∉ p` does not increase `Srel`:

  `Srel N D (p ⊔ (P)) ≤ Srel N D p`.

The proof has three layers.

* `srelcut_chain` (adapted from `Submission.Work.BW.RB.srelcut_rayDim_add_height_le`, re-proved here
  because that module imports the `rayHilb_final` cluster, which is incompatible with the
  `rayDeg_additive` cluster used below): along a strictly increasing chain of multihomogeneous
  primes `r < s` whose `s` avoids the diagonal monomials `∏ X_{i,0}^{t·D_i}`, the ray dimension
  drops by at least the height difference, `rayDim s + m ≤ rayDim r`.

* This yields the dimension formula `rayDim p = N + 1 - ht p` for an admissible prime
  (`rayDim_eq_card_sub_height_adm`): the upper bound comes from the chain `⊥ ≤ p`, the lower bound
  from the chain `p ≤ diagIdeal y` where `y` witnesses admissibility
  (`srelcut_prime_le_diagonal`, `diagIdeal_isPrime`, `diagIdeal_height`).

* Consequently every admissible minimal prime of `J = p ⊔ (P)` is *top-dimensional* in `J`
  (`admissible_minimalPrimes_top`: all minimal primes of `J` have height `ht p + 1`), so the sum of
  `length × rayDeg` over the admissible minimal primes is at most the corresponding sum over the
  top-dimensional minimal primes, which is `rayDeg J = rayDeg p`
  (`rayDeg_additive`, `rayDeg_hyperplane`, `srel_self_of_isPrime`).
-/




open MvPolynomial

/-!
# The "srel cut" dimension inequality

Let `R = MR N = ℂ[X_{ij}]` be the coordinate ring of `(P¹)^{N+1}` with its multigrading,
`D : Fin (N+1) →₀ ℕ` with `Dᵢ ≥ 1`, and let `r ≤ s` be multihomogeneous primes of `R` such that
none of the "diagonal" monomials `∏ᵢ X_{i,0}^{t Dᵢ}` lies in `s`.  If the heights differ by `m`,
then the ray dimensions (the degrees of the ray Hilbert polynomials, i.e. the dimensions of the
multiprojective varieties `Z(r) ⊇ Z(s)`) differ by at least `m`:

  `rayDim N D s + m ≤ rayDim N D r`.

The proof does not use the absolute dimension formula `rayDim = N+1-ht`; it uses instead the
*strict* drop `Work.BW.rayDim_lt_of_lt` along a single step of a chain of multihomogeneous primes,
and builds that chain step by step: given `r < s`, cut `r` by a multihomogeneous polynomial `P`
of multidegree `k • D` lying in `s` (multiplying a multihomogeneous component of an element of
`s \ r` by a suitable power of the "diagonal" monomial: `Work.BW.RB.cut_homPiece_exists`), and take
a minimal prime `q` of `r + (P)` contained in `s`.  Then `ht q = ht r + 1`, `q` is multihomogeneous again, and
`rayDim N D q < rayDim N D r`; induction on `m` finishes.

The hypothesis on the diagonal monomials is used twice.

* Multiplying a homogeneous component `g` of multidegree `d` of an element of `s \ r` by
  `∏ᵢ X_{i,0}^{k Dᵢ - dᵢ}` reaches the multidegree `k • D` and stays outside `r`; for this we need
  each `X_{i,0} ∉ r`.
* For every intermediate prime `q ⊆ s` the class of `∏ᵢ X_{i,0}^{t Dᵢ}` survives in `(R/q)_{tD}`,
  so `rayHilb ≥ 1` and the ray Hilbert polynomial of `q` is nonzero — which is what
  `rayDim_lt_of_lt` needs.
-/

variable {N : ℕ}

/-! ## The diagonal monomial `∏ᵢ X_{i,0}^{t Dᵢ}` -/

/-- The monomial `∏ᵢ X_{i,0}^{t Dᵢ}`, of multidegree `t • D`; it is nonzero at every point of the
chart on which all `X_{i,0} ≠ 0`. -/
noncomputable def srelDiagMono (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (t : ℕ) : MR N :=
  ∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)

/-! ## Elementary multidegree bookkeeping -/

private lemma bwLocal667_mdeg_apply_srel (v : Fin (N + 1) × Fin 2) (i : Fin (N + 1)) :
    mdeg N v i = if v.1 = i then 1 else 0 := by
  by_cases h : v.1 = i <;> simp [mdeg, h]

private lemma bwLocal667_sum_smul_mdeg_apply_srel (a : Fin (N + 1) → ℕ) (j : Fin (N + 1) → Fin 2)
    (i : Fin (N + 1)) :
    (∑ i' : Fin (N + 1), a i' • mdeg N (i', j i')) i = a i := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.smul_apply, bwLocal667_mdeg_apply_srel, if_pos rfl, smul_eq_mul, mul_one]
  · intro i' _ hne
    rw [Finsupp.smul_apply, bwLocal667_mdeg_apply_srel, if_neg hne, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A positive power of an element of an ideal lies in the ideal. -/
private lemma bwLocal667_pow_mem_of_mem_of_pos {I : Ideal (MR N)} {x : MR N} (hx : x ∈ I) {n : ℕ}
    (hn : 1 ≤ n) : x ^ n ∈ I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pow_succ]
  exact Ideal.mul_mem_left I (x ^ k) hx

/-! ## The diagonal monomial lies in the expected multihomogeneous piece -/

private lemma bwLocal667_srelDiagMono_mem_homPiece (D : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    srelDiagMono N D t ∈ homPiece N (t • D) := by
  rw [srelDiagMono, rb_mem_homPiece_iff]
  have hhom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i))
      (∑ i : Fin (N + 1), (t * D i) • mdeg N (i, 0)) :=
    MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
      (fun i : Fin (N + 1) => (MvPolynomial.X (i, 0) : MR N) ^ (t * D i))
      (fun i : Fin (N + 1) => (t * D i) • mdeg N (i, 0))
      (fun i _ => (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, 0)).pow (t * D i))
  have hdeg : (∑ i : Fin (N + 1), (t * D i) • mdeg N (i, 0)) = t • D := by
    ext i
    rw [bwLocal667_sum_smul_mdeg_apply_srel, Finsupp.smul_apply, smul_eq_mul]
  rwa [hdeg] at hhom

/-! ## Positivity of the ray Hilbert function, and nonvanishing of the ray polynomial -/

/-- If no diagonal monomial vanishes modulo `I`, the ray Hilbert function of `I` is positive in
every degree: the class of `∏ᵢ X_{i,0}^{t Dᵢ}` survives in `(R/I)_{tD}`. -/
private lemma bwLocal667_rayHilb_pos_of_srelDiagMono (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N))
    (h : ∀ t : ℕ, srelDiagMono N D t ∉ I) (t : ℕ) : 1 ≤ rayHilb N D I t := by
  have hmem : srelDiagMono N D t ∈ homPiece N (t • D) := bwLocal667_srelDiagMono_mem_homPiece D t
  have hnot : srelDiagMono N D t ∉ I := h t
  have hneq : (Submodule.Quotient.mk (p := Submodule.comap (homPiece N (t • D)).subtype
        (I.restrictScalars ℂ)) ⟨srelDiagMono N D t, hmem⟩ :
        ↥(homPiece N (t • D)) ⧸
          Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) ≠ 0 := by
    intro hzero
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    exact hnot (by simpa [Submodule.mem_comap] using hzero)
  haveI : Module.Finite ℂ ↥(homPiece N (t • D)) := rayHilb_finite N (t • D)
  have hnt : Nontrivial (↥(homPiece N (t • D)) ⧸
      Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) :=
    nontrivial_of_ne _ _ hneq
  have hpos : 0 < rayHilb N D I t := by
    rw [rayHilb]
    exact Module.finrank_pos
  omega

/-- Consequently the ray Hilbert polynomial is nonzero. -/
private lemma bwLocal667_rayPoly_ne_zero_of_srelDiagMono (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) (h : ∀ t : ℕ, srelDiagMono N D t ∉ I) :
    rayPoly N D I ≠ 0 := by
  set q := rayPoly N D I with hqdef
  have hq : IsRayPoly N D I q := by
    rw [hqdef]
    exact isRayPoly_rayPoly (hilb_serre_input N) D hD I hI
  intro hq0
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hq
  have h1 : ((rayHilb N D I (max a 1) : ℕ) : ℚ) = q.eval ((max a 1 : ℕ) : ℚ) :=
    ha _ (le_max_left _ _)
  rw [hq0] at h1
  simp at h1
  have h2 : 1 ≤ rayHilb N D I (max a 1) := bwLocal667_rayHilb_pos_of_srelDiagMono D I h _
  have h3 : (1 : ℚ) ≤ ((rayHilb N D I (max a 1) : ℕ) : ℚ) := by exact_mod_cast h2
  linarith

/-! ## Multihomogeneity of a principal cut -/

private lemma bwLocal667_multiHom_sup_span_singleton {J : Ideal (MR N)} (hJ : MultiHom N J)
    {u : Fin (N + 1) →₀ ℕ} {P : MR N} (hP : P ∈ homPiece N u) :
    MultiHom N (J ⊔ Ideal.span {P}) := by
  rw [multiHom_iff_multiHomZ] at hJ ⊢
  have hPz : P ∈ pieceZ N (castF u) := by simpa [homPiece_eq_pieceZ] using hP
  exact MultiHomZ.sup hJ (MultiHomZ.span_singleton hPz)

/-! ## The one-step cut -/

/-! ## A height helper -/

/-- A finite element of `ℕ∞` is not equal to itself plus a positive natural number. -/
private lemma bwLocal667_ne_self_add_natCast (x : ℕ∞) (hx : x ≠ ⊤) {m : ℕ} (hm : 0 < m) :
    x ≠ x + (m : ℕ∞) := by
  intro h
  have h2 : x.toNat = x.toNat + m := by
    have h3 := congrArg ENat.toNat h
    rwa [ENat.toNat_add hx (ENat.natCast_ne_top m)] at h3
  omega

/-! ## The main theorem -/

/-- **The srel-cut dimension inequality.** If `r ≤ s` are multihomogeneous primes of `MR N` whose
heights differ by `m`, and no diagonal monomial `∏ᵢ X_{i,0}^{t Dᵢ}` lies in `s`, then the ray
dimension drops by at least `m` from `r` to `s`: `rayDim N D s + m ≤ rayDim N D r`. -/
theorem srelcut_chain {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (m : ℕ) (r s : Ideal (MR N)) (hr : r.IsPrime) (hs : s.IsPrime)
    (hrm : MultiHom N r) (hsm : MultiHom N s) (hrs : r ≤ s)
    (hav : ∀ t : ℕ, (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)) ∉ s)
    (hht : s.height = r.height + (m : ℕ∞)) :
    rayDim N D s + m ≤ rayDim N D r := by
  classical
  have hdiag : ∀ t : ℕ, srelDiagMono N D t ∉ s := fun t => hav t
  suffices key : ∀ m : ℕ, ∀ (r s : Ideal (MR N)), r.IsPrime → s.IsPrime → MultiHom N r →
      MultiHom N s → r ≤ s → (∀ t : ℕ, srelDiagMono N D t ∉ s) →
      s.height = r.height + (m : ℕ∞) → rayDim N D s + m ≤ rayDim N D r by
    exact key m r s hr hs hrm hsm hrs hdiag hht
  intro m
  induction m with
  | zero =>
    intro r s hr hs hrm hsm hrs hdiag hht
    -- `m = 0`: the ray dimension is antitone in the ideal
    have hpolyr : ∃ q : Polynomial ℚ, IsRayPoly N D r q :=
      ⟨_, isRayPoly_rayPoly (hilb_serre_input N) D hD r hrm⟩
    have hpolys : ∃ q : Polynomial ℚ, IsRayPoly N D s q :=
      ⟨_, isRayPoly_rayPoly (hilb_serre_input N) D hD s hsm⟩
    have hle := rb_rayDim_anti hrs hpolyr hpolys
    simp only [Nat.cast_zero, add_zero] at hht
    omega
  | succ m' ih =>
    intro r s hr hs hrm hsm hrs hdiag hht
    haveI := hs
    -- the inclusion `r < s` is strict
    have hne : r ≠ s := by
      intro heq
      have hfin : s.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
      refine bwLocal667_ne_self_add_natCast s.height hfin (Nat.succ_pos m') ?_
      rw [heq] at hht
      exact hht
    -- no `X_{i,0}` lies in `r`: otherwise the diagonal monomial would already lie in `s`
    have havr : ∀ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ∉ r := by
      intro i hi
      have hnotmem :
          (∏ j : Fin (N + 1), (MvPolynomial.X (j, 0) : MR N) ^ (1 * D j)) ∉ s := by
        simpa [srelDiagMono] using hdiag 1
      have hpow : (MvPolynomial.X (i, 0) : MR N) ^ (1 * D i) ∈ s :=
        bwLocal667_pow_mem_of_mem_of_pos (I := s) (hrs hi) (by have := hD i; omega)
      exact hnotmem ((Ideal.IsPrime.prod_mem_iff).mpr ⟨i, Finset.mem_univ i, hpow⟩)
    -- cut `r` by a multihomogeneous element of `s`
    obtain ⟨k, hk, P, hPmem, hPs, hPr⟩ :=
      cut_homPiece_exists D hD r s hr hsm (lt_of_le_of_ne hrs hne) havr
    have hcutMH : MultiHom N (r ⊔ Ideal.span {P}) := bwLocal667_multiHom_sup_span_singleton hrm hPmem
    have hle_cut : r ⊔ Ideal.span {P} ≤ s :=
      sup_le hrs (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPs))
    obtain ⟨q, hqmin, hqs⟩ := Ideal.exists_minimalPrimes_le (I := r ⊔ Ideal.span {P}) hle_cut
    have hqprime : q.IsPrime := hqmin.isPrime
    have hqmult : MultiHom N q := multiHom_minimalPrimes (r ⊔ Ideal.span {P}) hcutMH q hqmin
    have hqht : q.height = r.height + 1 :=
      height_minimalPrimes_sup_span_singleton r hr P hPr hqmin
    have hrq : r < q := by
      refine lt_of_le_of_ne (le_sup_left.trans hqmin.le) fun heq => ?_
      haveI := hr
      have hfin : r.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
      refine bwLocal667_ne_self_add_natCast (m := 1) r.height hfin (by norm_num) ?_
      rw [heq] at hqht ⊢
      exact hqht
    -- the intermediate prime also has a nonvanishing ray polynomial
    have hqdiag : ∀ t : ℕ, srelDiagMono N D t ∉ q := fun t hmem => hdiag t (hqs hmem)
    have hq0 : rayPoly N D q ≠ 0 := bwLocal667_rayPoly_ne_zero_of_srelDiagMono D hD q hqmult hqdiag
    have hdrop : rayDim N D q < rayDim N D r :=
      rayDim_lt_of_lt D hD r q hr hqprime hrm hqmult hrq hq0
    -- induction at `m'` for the pair `q ≤ s`
    have hcast : (((m' + 1 : ℕ)) : ℕ∞) = 1 + (m' : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one]; exact add_comm _ _
    have hht' : s.height = q.height + (m' : ℕ∞) := by
      rw [hht, hqht, hcast, add_assoc]
    have ih' := ih q s hqprime hs hqmult hsm hqs hdiag hht'
    omega


lemma ringKrullDim_MR (N : ℕ) : ringKrullDim (MR N) = (((2 * (N + 1) : ℕ)) : WithBot ℕ∞) := by
  have h1 := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := ℂ)
    (ι := Fin (N + 1) × Fin 2)
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h1
  have hcard : Nat.card (Fin (N + 1) × Fin 2) = 2 * (N + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm]
  rw [hcard] at h1
  exact h1

/-- Heights of primes in `MR N` are at most `2(N+1)`. -/
lemma height_le_two_mul {N : ℕ} (r : Ideal (MR N)) (hr : r.IsPrime) :
    r.height ≤ ((2 * (N + 1) : ℕ) : ℕ∞) := by
  have hle : ((r.height : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MR N) :=
    Ideal.height_le_ringKrullDim_of_isPrime
  rw [ringKrullDim_MR N] at hle
  exact WithBot.coe_le_coe.mp hle

lemma height_ne_top {N : ℕ} (r : Ideal (MR N)) (hr : r.IsPrime) : r.height ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.coe_ne_top _) (height_le_two_mul r hr)

/-- The maximal ideal of a point. -/
lemma height_ptIdeal {N : ℕ} (y : Fin (N + 1) × Fin 2 → ℂ) :
    (ptIdeal N y).height = ((2 * (N + 1) : ℕ) : ℕ∞) := by
  have hmax : (ptIdeal N y).IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval y) fun c => ⟨MvPolynomial.C c, ?_⟩
    simp
  haveI := hmax
  have h1 := maximal_height_eq_ringKrullDim (MR N) (ptIdeal N y)
  rw [ringKrullDim_MR N] at h1
  exact WithBot.coe_eq_coe.mp h1

/-- The monomial `∏ X_{i,0}^{t D_i}` is not in a prime avoiding the `X_{i,0}`. -/
lemma monoD_notMem {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (r : Ideal (MR N)) (hr : r.IsPrime)
    (hX : ∀ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ∉ r) (t : ℕ) :
    (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)) ∉ r := by
  intro hmem
  rw [Ideal.IsPrime.prod_mem_iff] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  exact hX i (hr.mem_of_pow_mem _ hi)

/-- The monomial-avoidance condition for an admissible prime. -/
lemma monoD_notMem_of_admissible {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (p : Ideal (MR N))
    (hp : p.IsPrime) (hadm : OnGPrime N p) (t : ℕ) :
    (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i)) ∉ p :=
  monoD_notMem D p hp ((OnGPrime_iff p hp).mp hadm).1 t

/-- `Srel` at an admissible prime is its ray degree. -/
lemma srel_self_of_isPrime {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (p : Ideal (MR N)) (hp : p.IsPrime)
    (hadm : OnGPrime N p) : Srel N D p = rayDeg N D p := by
  classical
  haveI := hp
  have hpl : ((primLen p p).toNat : ℚ) = 1 := by
    rw [primLen_eq_locLenAt p p hp, locLenAt_self p hp]
    norm_num
  rw [Srel, Ideal.minimalPrimes_eq_subsingleton_self]
  simp only [Set.mem_singleton_iff]
  rw [finsum_eq_single _ p]
  · simp [hadm, hpl]
  · intro q hq
    simp [hq]

/-- `Srel` vanishes if the ray Hilbert polynomial vanishes. -/
lemma srel_eq_zero_of_rayPoly_eq_zero {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (J : Ideal (MR N)) (hJ : MultiHom N J) (h0 : rayPoly N D J = 0) : Srel N D J = 0 := by
  classical
  have hnone : ∀ q ∈ J.minimalPrimes, ¬ OnGPrime N q := by
    intro q hq hqadm
    have hqprime : q.IsPrime := hq.isPrime
    have hq0 := monoD_notMem_of_admissible D q hqprime hqadm
    have hspec : ∀ᶠ t : ℕ in Filter.atTop, rayHilb N D J t = 0 := by
      have h := isRayPoly_rayPoly (hilb_serre_input N) D hD J hJ
      rw [h0] at h
      filter_upwards [h] with t ht
      have ht' : ((rayHilb N D J t : ℕ) : ℚ) = 0 := by simpa using ht
      exact_mod_cast ht'
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hspec
    have h1 := srelcut_rayHilb_pos D hD q hqprime hq0 T
    have h2 : rayHilb N D q T ≤ rayHilb N D J T :=
      rb_rayHilb_le_rayHilb (I := J) (J := q) hq.le T
    rw [hT T le_rfl] at h2
    omega
  rw [Srel]
  refine (finsum_cond_eq_sum (fun q : Ideal (MR N) => q ∈ J.minimalPrimes ∧ OnGPrime N q)
    (∅ : Finset (Ideal (MR N))) ?_
    (fun q => ((primLen J q).toNat : ℚ) * rayDeg N D q)).trans Finset.sum_empty
  · intro a ha
    exact absurd ha.2 (hnone a ha.1)

lemma multiHom_bot_ideal : MultiHom N (⊥ : Ideal (MR N)) := by
  intro f hf d
  rw [Submodule.mem_bot] at hf
  rw [hf]
  simp

lemma rayDim_bot_eq (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    rayDim N D (⊥ : Ideal (MR N)) = N + 1 := (rayDeg_bot D hD).2.1

lemma multiHom_sup_span {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (p : Ideal (MR N)) (hpm : MultiHom N p)
    (P : MR N) (hP : P ∈ homPiece N D) : MultiHom N (p ⊔ Ideal.span {P}) := by
  have h2 : MultiHomZ N (Ideal.span {P}) := by
    refine MultiHomZ.span_singleton (u := castF D) ?_
    rw [← homPiece_eq_pieceZ]
    exact hP
  exact (multiHom_iff_multiHomZ _).mpr ((multiHom_iff_multiHomZ p).mp hpm |>.sup h2)

/-- The ray dimension of an admissible prime in terms of its height. -/
lemma rayDim_eq_card_sub_height_adm {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p : Ideal (MR N)) (hp : p.IsPrime) (hpm : MultiHom N p) (hadm : OnGPrime N p) :
    rayDim N D p = N + 1 - p.height.toNat := by
  obtain ⟨y, hyG, hpy⟩ := hadm
  have hy0 : ∀ i : Fin (N + 1), y (i, 0) ≠ 0 := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
    · rw [h]; exact hyG.1
    · rw [h]; exact (hyG.2 j).1
  have hne := height_ne_top p hp
  have hpbot : (⊥ : Ideal (MR N)).IsPrime := inferInstance
  have havp := monoD_notMem_of_admissible D p hp ⟨y, hyG, hpy⟩
  have hupper : rayDim N D p ≤ N + 1 - p.height.toNat := by
    have hht : p.height = (⊥ : Ideal (MR N)).height + ((p.height.toNat : ℕ) : ℕ∞) := by
      rw [Ideal.height_bot, zero_add]
      exact (ENat.natCast_toNat hne).symm
    have h := srelcut_chain D hD p.height.toNat ⊥ p hpbot hp
      multiHom_bot_ideal hpm bot_le havp hht
    rw [rayDim_bot_eq D hD] at h
    omega
  have hcd : p ≤ diagIdeal N y := srelcut_prime_le_diagonal p hp hpm y hy0 hpy
  have hcprime : (diagIdeal N y).IsPrime := diagIdeal_isPrime N y hy0
  have hcheight : (diagIdeal N y).height = ((N + 1 : ℕ) : ℕ∞) := diagIdeal_height N y hy0
  have hcmh : MultiHom N (diagIdeal N y) := diagIdeal_multiHom N y
  have hcav : ∀ t : ℕ, (∏ i : Fin (N + 1), (MvPolynomial.X (i, 0) : MR N) ^ (t * D i))
      ∉ diagIdeal N y := fun t => diag_mono_notMem N y hy0 D t
  have hlower : N + 1 - p.height.toNat ≤ rayDim N D p := by
    have hle' : p.height.toNat ≤ N + 1 := by
      have h : p.height ≤ ((N + 1 : ℕ) : ℕ∞) := by
        rw [← hcheight]
        exact Ideal.height_mono hcd
      calc p.height.toNat ≤ (((N + 1 : ℕ) : ℕ∞)).toNat := ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
        _ = N + 1 := ENat.toNat_natCast _
    have hht : (diagIdeal N y).height
        = p.height + (((N + 1) - p.height.toNat : ℕ) : ℕ∞) := by
      set k := p.height.toNat with hkdef
      have hk : ((k : ℕ) : ℕ∞) = p.height := by
        rw [hkdef]; exact ENat.natCast_toNat hne
      have hk' : k ≤ N + 1 := by rw [hkdef]; exact hle'
      rw [hcheight, ← hk, ← Nat.cast_add, Nat.add_sub_of_le hk']
    have h := srelcut_chain D hD ((N + 1) - p.height.toNat) p (diagIdeal N y)
      hp hcprime hpm hcmh hcd hcav hht
    have h0 : 0 ≤ rayDim N D (diagIdeal N y) := Nat.zero_le _
    omega
  exact le_antisymm hupper hlower

/-- Every admissible minimal prime of `p ⊔ (P)` is top-dimensional in `p ⊔ (P)`. -/
lemma admissible_minimalPrimes_top {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p : Ideal (MR N)) (hp : p.IsPrime) (hpm : MultiHom N p)
    (P : MR N) (hP : P ∈ homPiece N D) (hPp : P ∉ p) (hadm : OnGPrime N p) :
    ∀ q ∈ (p ⊔ Ideal.span {P}).minimalPrimes, OnGPrime N q →
      rayDim N D q = rayDim N D (p ⊔ Ideal.span {P}) := by
  intro q hq hqadm
  have hJmh : MultiHom N (p ⊔ Ideal.span {P}) := multiHom_sup_span D p hpm P hP
  have hqprime : q.IsPrime := hq.isPrime
  have hqmh : MultiHom N q := by
    have hq' : q ∈ (Module.annihilator (MR N) (MR N ⧸ (p ⊔ Ideal.span {P}))).minimalPrimes := by
      rw [Ideal.annihilator_quotient]
      exact hq
    exact multiHom_assPrime (p ⊔ Ideal.span {P}) hJmh q
      (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes (MR N)
        (MR N ⧸ (p ⊔ Ideal.span {P})) hq')
  have hreg : ∀ f, P * f ∈ p → f ∈ p := by
    intro f hf
    rcases hp.mem_or_mem hf with h | h
    · exact absurd h hPp
    · exact h
  have hpnz : rayPoly N D p ≠ 0 := by
    intro h0
    have hspec : ∀ᶠ t : ℕ in Filter.atTop, rayHilb N D p t = 0 := by
      have h := isRayPoly_rayPoly (hilb_serre_input N) D hD p hpm
      rw [h0] at h
      filter_upwards [h] with t ht
      have ht' : ((rayHilb N D p t : ℕ) : ℚ) = 0 := by simpa using ht
      exact_mod_cast ht'
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hspec
    have hT0 : rayHilb N D p T = 0 := hT T le_rfl
    have h1 := srelcut_rayHilb_pos D hD p hp (monoD_notMem_of_admissible D p hp hadm) T
    omega
  have hle1 : rayDim N D q ≤ rayDim N D (p ⊔ Ideal.span {P}) :=
    rayDim_le_of_le (hilb_serre_input N) D hD hJmh hqmh hq.le
  have hle2 : rayDim N D (p ⊔ Ideal.span {P}) ≤ rayDim N D q := by
    by_cases hpos : 1 ≤ rayDim N D p
    swap
    · have h0p : rayDim N D p = 0 := by omega
      have hmono := rayDim_le_of_le (hilb_serre_input N) D hD hpm hJmh le_sup_left
      omega
    obtain ⟨hdimJ, _⟩ := rayDeg_hyperplane D hD p hpm P hP hreg hpnz hpos
    have h1 : rayDim N D q = N + 1 - q.height.toNat :=
      rayDim_eq_card_sub_height_adm D hD q hqprime hqmh hqadm
    have h2 : rayDim N D p = N + 1 - p.height.toNat :=
      rayDim_eq_card_sub_height_adm D hD p hp hpm hadm
    have h3 : q.height = p.height + 1 :=
      height_minimalPrimes_sup_span_singleton p hp P hPp hq
    have hne := height_ne_top p hp
    have hqt : q.height.toNat = p.height.toNat + 1 := by
      have hqht : q.height = ((p.height.toNat + 1 : ℕ) : ℕ∞) := by
        rw [h3]
        conv_lhs => rw [← ENat.natCast_toNat hne]
        rw [Nat.cast_add, Nat.cast_one]
      exact (ENat.toNat_eq_iff (by omega)).mpr hqht
    have hJd : rayDim N D (p ⊔ Ideal.span {P}) = rayDim N D p - 1 := by omega
    rw [h1, hJd, h2, hqt]
    omega
  exact le_antisymm hle1 hle2

/-- **The one-step cut by a prime.** -/
theorem srel_cut_prime {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p : Ideal (MR N)) (hp : p.IsPrime) (hpm : MultiHom N p)
    (P : MR N) (hP : P ∈ homPiece N D) (hPp : P ∉ p) (hadm : OnGPrime N p) :
    Srel N D (p ⊔ Ideal.span {P}) ≤ Srel N D p := by
  classical
  rw [srel_self_of_isPrime D p hp hadm]
  have hJmh : MultiHom N (p ⊔ Ideal.span {P}) := multiHom_sup_span D p hpm P hP
  have hmain : Srel N D (p ⊔ Ideal.span {P}) ≤ rayDeg N D (p ⊔ Ideal.span {P}) := by
    by_cases h0 : rayPoly N D (p ⊔ Ideal.span {P}) = 0
    · rw [srel_eq_zero_of_rayPoly_eq_zero D hD _ hJmh h0]
      exact rayDeg_nonneg D _
    · set S := (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N)
        (p ⊔ Ideal.span {P})).toFinset with hSdef
      have hS : ∀ q, q ∈ (p ⊔ Ideal.span {P}).minimalPrimes → q ∈ S :=
        fun q hq => (Set.Finite.mem_toFinset _).mpr hq
      have e1 : Srel N D (p ⊔ Ideal.span {P})
          = ∑ q ∈ S, (if (q ∈ (p ⊔ Ideal.span {P}).minimalPrimes ∧ OnGPrime N q)
              then ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ) * rayDeg N D q else 0) := by
        rw [Srel]
        exact finsum_cond_eq_sum _ S (fun q hq => hS q hq.1) _
      have e2 : (∑ᶠ (q : Ideal (MR N)) (_ : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes ∧
              rayPoly N D q ≠ 0 ∧ rayDim N D q = rayDim N D (p ⊔ Ideal.span {P})),
              ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ) * rayDeg N D q)
          = ∑ q ∈ S, (if (q ∈ (p ⊔ Ideal.span {P}).minimalPrimes ∧ rayPoly N D q ≠ 0 ∧
                rayDim N D q = rayDim N D (p ⊔ Ideal.span {P}))
              then ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ) * rayDeg N D q else 0) :=
        finsum_cond_eq_sum _ S (fun q hq => hS q hq.1) _
      rw [rayDeg_additive D hD _ hJmh h0, e1, e2]
      refine Finset.sum_le_sum fun q hqS => ?_
      have hqmin : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes := (Set.Finite.mem_toFinset _).mp hqS
      simp only [hqmin, true_and]
      by_cases hqa : OnGPrime N q
      · rw [if_pos hqa]
        by_cases hq0 : rayPoly N D q = 0
        · rw [if_neg (by simp [hq0])]
          rw [rayDeg, hq0]
          simp
        · rw [if_pos ⟨hq0, admissible_minimalPrimes_top D hD p hp hpm P hP hPp hadm q hqmin hqa⟩]
      · rw [if_neg hqa]
        by_cases hc : (rayPoly N D q ≠ 0 ∧ rayDim N D q = rayDim N D (p ⊔ Ideal.span {P}))
        · rw [if_pos hc]
          exact mul_nonneg (by positivity) (rayDeg_nonneg D q)
        · rw [if_neg hc]
  have hdeg : rayDeg N D (p ⊔ Ideal.span {P}) ≤ rayDeg N D p := by
    by_cases hpos : 1 ≤ rayDim N D p
    · have hreg : ∀ f, P * f ∈ p → f ∈ p := by
        intro f hf
        rcases hp.mem_or_mem hf with h | h
        · exact absurd h hPp
        · exact h
      have hpnz : rayPoly N D p ≠ 0 := by
        intro h0
        have hspec : ∀ᶠ t : ℕ in Filter.atTop, rayHilb N D p t = 0 := by
          have h := isRayPoly_rayPoly (hilb_serre_input N) D hD p hpm
          rw [h0] at h
          filter_upwards [h] with t ht
          have ht' : ((rayHilb N D p t : ℕ) : ℚ) = 0 := by simpa using ht
          exact_mod_cast ht'
        obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hspec
        have hT0 : rayHilb N D p T = 0 := hT T le_rfl
        have h1 := srelcut_rayHilb_pos D hD p hp (monoD_notMem_of_admissible D p hp hadm) T
        omega
      exact le_of_eq (rayDeg_hyperplane D hD p hpm P hP hreg hpnz hpos).2
    · have h0p : rayDim N D p = 0 := by omega
      by_cases hJ0 : rayPoly N D (p ⊔ Ideal.span {P}) = 0
      · rw [rayDeg, hJ0]
        simp
        exact rayDeg_nonneg D p
      · refine rayDeg_mono D hD p (p ⊔ Ideal.span {P}) hpm hJmh le_sup_left hJ0 ?_
        have hmono := rayDim_le_of_le (hilb_serre_input N) D hD hpm hJmh le_sup_left
        omega
  exact le_trans hmain hdeg

end

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.primLen_ne_top -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW block B, phase-4 fix). Your node is `primLen_ne_top`. Definitions: Submission.Work.BW.DefsB. PHASE4_FIXES.md below gives the verdicts and the proof routes (the coset_minimalPrime full proof via mem_of_vanish_ZG plus the helpers; coset_length = wuestholz_length transported by τ_σ, applied directly with no ρ case split). Import siblings; do not reprove them. If a previous owner's partial file exists at ~/snapshots/bw-coset-0927/<name>.lean, you may reuse it (its statement lacked hdeg).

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

/-- General form of the phase-4 helper, over an arbitrary commutative Noetherian ring: if `p` is a
minimal prime of `J` then the localised quotient `(R/J)_p` has finite length over the localisation
`R_p`. Indeed `R_p` is local with maximal ideal `p·R_p`, and `radical(J·R_p) = p·R_p`
(`IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes`), so the maximal ideal is a minimal prime
over `J·R_p` and `R_p ⧸ J·R_p` is Artinian
(`IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing`); it is Noetherian because `R`
is, so its length is finite, and length is unchanged when passing from the quotient ring back to
`R_p` (`Module.length_eq_of_surjective`). -/
lemma primLen_ne_top_aux {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J p : Ideal R) [p.IsPrime] (hp : p ∈ J.minimalPrimes) :
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) ≠ ⊤ := by
  let S := Localization.AtPrime p
  let JL : Ideal S := J.map (algebraMap R S)
  -- The localisation of `J` has radical the maximal ideal of the local ring `R_p`.
  have hrad : JL.radical = IsLocalRing.maximalIdeal S := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := S) p J hp,
        IsLocalization.AtPrime.map_eq_maximalIdeal p S]
  -- So the maximal ideal is a minimal prime over `J·R_p`.
  have hmem : IsLocalRing.maximalIdeal S ∈ JL.minimalPrimes := by
    refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal S).isPrime, hrad ▸ Ideal.le_radical⟩, ?_⟩
    intro Q hQ _
    have h1 : JL.radical ≤ Q := hQ.1.radical_le_iff.mpr hQ.2
    rw [hrad] at h1
    exact h1
  -- Hence `R_p ⧸ J·R_p` is an Artinian (and Noetherian) ring, so of finite length over itself.
  haveI : IsArtinianRing (S ⧸ JL) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing JL hmem
  have hlen : Module.length (S ⧸ JL) (S ⧸ JL) ≠ ⊤ := Module.length_ne_top
  -- Length over `R_p` agrees with length over the quotient ring.
  rw [Module.length_eq_of_surjective (R := S ⧸ JL) (M := S ⧸ JL) (S := S)
      Ideal.Quotient.mk_surjective]
  exact hlen

/-- Phase 4 helper for `stab_step`. At a minimal prime `p` of `J` the localisation `(R/J)_p` is
Artinian and finitely generated, so `primLen J p` is finite; this justifies passing from the
`ℕ∞` bound of `coset_length` to the `toNat` in `refined_bezout`. Mathlib: the localisation at a
minimal prime has Krull dimension `0`, `IsArtinianRing`, finite length. Size 0.4–0.8k. -/
theorem primLen_ne_top {N : ℕ} (J p : Ideal (MR N)) (hp : p ∈ J.minimalPrimes) :
    primLen J p ≠ ⊤ := by
  have hp' : p.IsPrime := hp.1.1
  letI := hp'
  rw [primLen, dif_pos hp']
  exact primLen_ne_top_aux J p hp

end Work.BW

end

/- SOURCE: Submission.Work.BW.primLen_mono -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `primLen` is antitone in the ideal: for `I ≤ J` the localization of `R/I` at `p` surjects onto
that of `R/J`, so the lengths can only decrease. -/
theorem primLen_mono {N : ℕ} {I J : Ideal (MR N)} (h : I ≤ J) (p : Ideal (MR N)) :
    primLen J p ≤ primLen I p := by
  unfold primLen
  split_ifs with hp
  · -- `p` is prime: `(R/I)_p` surjects onto `(R/J)_p`, so lengths decrease.
    have hmap : I.map (algebraMap (MR N) (Localization.AtPrime p)) ≤
        J.map (algebraMap (MR N) (Localization.AtPrime p)) := Ideal.map_mono h
    exact Module.length_le_of_surjective (Submodule.factor hmap)
      (Submodule.factor_surjective hmap)
  · -- `p` is not prime: both sides are the junk value `0`.
    exact le_refl 0

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.length_cut_kernel_le_tor -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

/-! Guidance from the project lead (the requester):

LEAD 09-30 00:00: the local-length subadditivity. VERDICT below: FALSE for an arbitrary CommRing, TRUE with [IsNoetherianRing R]. Proof: Mayer–Vietoris gives ℓ(LHS)=ℓ(A+P)+ℓ(C+P)−ℓ(A+C+P)+ℓ(K); ℓ(K) ≤ ℓ(P-torsion of R/(A+C)) (length_cut_kernel_le_tor, any ring) ≤ ℓ(N/PN) (length_ker_lsmul_le_quot, Noetherian module) = ℓ(R/(A+C+P)). length_sup_inf_span_le combines them with mv_length; the localized locLenAt_sup_inf_le_loc then follows via IsLocalization.map_inf / Ideal.map_sup / Ideal.map_span. Do NOT try the general-ring version: it is false.

# Verdict: locLenAt_sup_inf_le_loc (sorry A) and primLen_sup_span_le_sum (sorry B)



## 1. Is (A) true as stated?

**It is false as stated (arbitrary `CommRing R`). It is true once `[IsNoetherianRing R]` is added.**
No other hypothesis is needed: no primary components, no nonzerodivisor condition, no condition on q.
The `hfin` hypothesis is also unnecessary.

### Exact accounting (any commutative ring S, here S = R_q, a = A S, c = C S, p = P/1)

Let K be the kernel of S/((a∩c)+(p)) → S/((a+(p))∩(c+(p))). Then

    ℓ(S/((a∩c)+p)) = X + ℓ(K),         X := ℓ(S/((a+p)∩(c+p)))
    X + ℓ(S/(a+c+p)) = ℓ(S/(a+p)) + ℓ(S/(c+p))     (Mayer–Vietoris, `mv_length`)
    K ≅ ((a+c):p) / ((a:p)+(c:p)),  a quotient of  0 :_{S/(a+c)} p.

You were right that K ≠ 0 in general. But K is always paid for by the term ℓ(S/(a+c+p)).
The inequality reduces to

    ℓ(0 :_N p) ≤ ℓ(N/pN),   N = S/(a+c).

This holds for every Noetherian module N. Let T = ker(p^n) be where the chain ker(p^k) stabilizes.
Then T/pT injects into N/pN, T has finite length, and ℓ(ker p|_T) = ℓ(T/pT).
It fails for non-Noetherian N; the Prüfer module E = Frac(D)/D over a DVR is the standard example.

Small Noetherian example, k[x,y] at (x,y), with A=(x), C=(y), P=x+y:
- ℓ(K) = 1 (K = (x,y)/(xy,x+y)), and ℓ(R/(A+C+P)) = 1.
- LHS ℓ(k[x]/x²) = 2 and RHS 1+1 = 2.
- The kernel is nonzero and the inequality is exactly tight. No Noetherian counterexample exists (proof below).

### Counterexample for general R (idealization; R is local, not Noetherian)

- D = k[t]_(t) (DVR), E = Frac(D)/D (the Prüfer module), M = D² ⊕ E², R = D ⋉ M (trivial extension, M² = 0).
- R is local with maximal ideal q = tD ⋉ M. Take P = (t,0).
- A = 0 ⋉ X with X = D² ⊕ 0.
- C = 0 ⋉ Y with Y = {(d, ψ d) : d ∈ D²}, where ψ(d₁,d₂) = (d₁/t, d₂/t) mod D ∈ E².

The ingredients:
- PR = tD ⋉ (tD² ⊕ E²), because E is divisible.
- A + PR = tD ⋉ M and C + PR = tD ⋉ M, so ℓ(R/(A+P)) = ℓ(R/(C+P)) = 1.
- A ∩ C = 0 ⋉ (X∩Y) = 0 ⋉ (tD² ⊕ 0), so (A∩C)+PR = tD ⋉ (tD² ⊕ E²).
- Therefore ℓ(R/((A∩C)+P)) = 1 + ℓ(D²/tD²) = **3 > 2 = 1 + 1**.
- R is local, so R_q = R and locLenAt equals these lengths. hfin holds (3 ≠ ⊤).

The failure sits in the torsion step. N = R/(A+C) = D ⋉ E² has ℓ(0:_N t) = 2 but ℓ(N/tN) = 1. (D = ℤ_(p), k = 𝔽_p works the same way.)

So the Lean statement in `RB/locLenAt_sup_inf_le_loc.lean` cannot be proved. The variant `BW/locLenAt_sup_inf_le` (general R) and the `_clean` variant cannot be proved either, if the latter is also stated for general R.

The `arith_aux` route in `BW/locLenAt_sup_inf_le.lean` has a further problem, independent of truth. It cancels ℓ_q(R/((A∩C):P)) and ℓ_q(R/(A+C)). At the call site these are ⊤ (J has height r, and q has height r+1 over J+(P)). So both of its sorries, the `hdeg` branch and the `Cc+Dd=⊤` branch, are the generic case. Abandon that route.

## 2. What the callers need

There is one caller: `finset_inf_sup_le_sum` in `RB/primLen_sup_span_le_sum_loc.lean`.
- It is declared in `section General` (arbitrary CommRing R) and used only at R = MR N, which is Noetherian.
- It iterates the step over a primary decomposition of J. The step is applied to `a` and to `s.inf id`, a partial intersection. So the components are **not** two primaries, and no primary/CM structure is available or needed.
- The only thing it needs is Noetherianity.

**Change required** (lead or prover, in Submission — not done by me):
1. Add `[IsNoetherianRing R]` to `locLenAt_sup_inf_le_loc`. The statement is in `locLenAt_sup_inf_le_loc.stmt`; it is otherwise identical and keeps `hfin`.
2. Add `[IsNoetherianRing R]` to `finset_inf_sup_le_sum` (lemma-level binder). Its one use, in `primLen_sup_span_le_sum_loc` at `MR N`, then resolves the instance automatically.

### Proof plan (three helper statements, each a `.stmt` here; all four elaborate against the workspace)

1. `length_cut_kernel_le_tor` (any CommRing S):
   `ℓ(S/((a⊓c)+(p))) ≤ ℓ(S/((a+(p))⊓(c+(p)))) + ℓ(ker (p• on S/(a⊔c)))`.
   - Set W = {(a₁,c₁,t) ∈ a×c×S | c₁ − a₁ = t p}.
   - h : W ↠ K, (a₁,c₁,t) ↦ [c₁]. It is surjective: for x = a₀+rp = c₀+sp use (a₀,c₀,r−s).
   - g : W → tor, (a₁,c₁,t) ↦ [t].
   - ker g ≤ ker h: if t = u+v with u∈a, v∈c, then c₁ − vp = a₁ + up ∈ a⊓c.
   - Hence ℓ(K) ≤ ℓ(W/ker g) ≤ ℓ(tor). Close with `Module.length_eq_add_of_exact` on 0→K→…→…→0.
2. `length_ker_lsmul_le_quot` ([IsNoetherian S N]): `ℓ(ker (x•)) ≤ ℓ(N ⧸ range (x•))`.
   - Stabilize ker(x^n) (`monotone_stabilizes`) and set T = ker(x^n).
   - T/xT ↪ N/xN, because t = xm with t ∈ T gives m ∈ ker x^{n+1} = T.
   - ℓ(T) ≤ n·ℓ(T/xT) via the filtration xⁱT.
   - Then ℓ(ker) = ℓ(T/xT) by the two length decompositions of the finite-length T.
3. `length_sup_inf_span_le` ([IsNoetherianRing S]): combine.
   - LHS ≤ X + tor (step 1).
   - tor ≤ ℓ(N/pN) = ℓ(S/((a⊔c)+(p))) (step 2 with N = S/(a⊔c); identify N/pN via `DoubleQuot`).
   - X + that = RHS by `mv_length (a⊔(p)) (c⊔(p))`, using (a⊔(p))⊔(c⊔(p)) = (a⊔c)⊔(p).
   - This is monotone ℕ∞ arithmetic with no cancellation, so no finiteness is needed.
4. `locLenAt_sup_inf_le_loc`: unfold locLenAt and rewrite with `IsLocalization.map_inf`, `Ideal.map_sup`, `Ideal.map_span`, `Set.image_singleton`. Localization.AtPrime of a Noetherian ring is Noetherian (instance). Apply 3.

`locSliceDefs.lean` already has `torOf`/`imOf` and the diag/diff maps, which match this route. `mv_length` exists (public as `Work.BW.mv_length` in `BW/locLenAt_sup_inf_le.lean`, and private in `RB/locLenAt_sup_inf_le_clean.lean`).

## 3. Status of (B) `primLen_sup_span_le_sum` (RB/srel_cut_unmixed.lean:88)

**Not on the critical path.** srel_cut_unmixed.lean is in the import closure (Srel_spanned_le_clean ← Srel_spanned_le ← srel_le_of_generic_chain ← srel_chain_step ← srel_cut_unmixed). But srel_chain_step only uses `finset_sum_le_srel`, `srel_sup_span_le_rayDeg` and `mem_minimalPrimes_sup_span_of_le` from it, and none of those uses the sorry. The sorry is used only by `cut_term_le`, `cut_term_le'` and `srel_cut_unmixed` itself, on the abandoned hunmixed route.

I checked this with a Lean constant-graph walk over the built oleans (`_lead/_loclen_sorrydeps.lean` on the box). The only `sorryAx`-carrying constant reachable is `Work.BW.RB.locLenAt_sup_inf_le_loc`, both from `Work.BW.RB.Srel_spanned_le_clean` and from `Work.BW.refined_bezout`. Caveat: the refined_bezout olean is from 21:12, the clean one from 21:15.

Options for (B):
- Leave it; it does not affect the axioms of the final theorem.
- Or, for hygiene, delete `primLen_sup_span_le_sum`, `cut_term_le`, `cut_term_le'`, `srel_cut_unmixed` from that file.
- Or discharge it from `primLen_sup_span_le_sum_loc`. `hunmixed` implies `hloc`, as the docstring there says.

**Net: after the Noetherian fix, the whole closure depends on exactly one open fact, `length_sup_inf_span_le`. It is true, and it splits into two elementary pieces.**
-/

namespace Work.BW.RB

/-- Any commutative ring. The kernel `K = ((a+(p))⊓(c+(p)))/((a⊓c)+(p))` of the surjection
`S/((a⊓c)+(p)) → S/((a+(p))⊓(c+(p)))` has length at most that of the `p`-torsion of `S/(a⊔c)`.
Proof: `length_eq_add_of_exact` for `0 → K → S/((a⊓c)+(p)) → S/((a+(p))⊓(c+(p))) → 0` reduces
to `ℓ(K) ≤ ℓ(tor)`. Let `W = {(a₁, c₁, t) ∈ a × c × S | c₁ - a₁ = t * p}` (a submodule of
`a × c × S`). `h : W → K`, `(a₁,c₁,t) ↦ [c₁]` is surjective: for `x = a₀ + r p = c₀ + s p` take
`(a₀, c₀, r - s)`, and `[c₀] = [x - s p] = [x]`. `g : W → tor`, `(a₁,c₁,t) ↦ [t]` lands in the
torsion since `t p = c₁ - a₁ ∈ a ⊔ c`. `ker g ≤ ker h`: if `t = u + v`, `u ∈ a`, `v ∈ c`, then
`c₁ - v p = a₁ + u p ∈ a ⊓ c`, so `c₁ ∈ (a⊓c) + (p)`. Hence `h` factors through
`W ⧸ ker g ≃ range g ≤ tor`, giving `ℓ(K) ≤ ℓ(W ⧸ ker g) ≤ ℓ(tor)`. -/
theorem length_cut_kernel_le_tor {S : Type*} [CommRing S] (a c : Ideal S) (p : S) :
    Module.length S (S ⧸ ((a ⊓ c) ⊔ Ideal.span {p})) ≤
      Module.length S (S ⧸ ((a ⊔ Ideal.span {p}) ⊓ (c ⊔ Ideal.span {p}))) +
        Module.length S (LinearMap.ker (LinearMap.lsmul S (S ⧸ (a ⊔ c)) p)) := by
  -- The kernel of `S ⧸ I → S ⧸ J`, where `I = (a ⊓ c) ⊔ (p)` and `J = (a ⊔ (p)) ⊓ (c ⊔ (p))`.
  set I : Ideal S := (a ⊓ c) ⊔ Ideal.span {p} with hI
  set J : Ideal S := (a ⊔ Ideal.span {p}) ⊓ (c ⊔ Ideal.span {p}) with hJ
  have hIJ : I ≤ J := by
    rw [hI, hJ]
    exact le_inf (sup_le (le_trans inf_le_left le_sup_left) le_sup_right)
      (sup_le (le_trans inf_le_right le_sup_left) le_sup_right)
  -- The submodule `W = {(a₁, c₁, t) ∈ a × c × S | c₁ - a₁ = t * p}`.
  let prA : (↥a × ↥c) × S →ₗ[S] ↥a :=
    (LinearMap.fst S ↥a ↥c).comp (LinearMap.fst S (↥a × ↥c) S)
  let prC : (↥a × ↥c) × S →ₗ[S] ↥c :=
    (LinearMap.snd S ↥a ↥c).comp (LinearMap.fst S (↥a × ↥c) S)
  let prS : (↥a × ↥c) × S →ₗ[S] S := LinearMap.snd S (↥a × ↥c) S
  let φ : (↥a × ↥c) × S →ₗ[S] S :=
    ((c : Submodule S S).subtype.comp prC) - ((a : Submodule S S).subtype.comp prA) -
      ((LinearMap.mulRight S p).comp prS)
  let W : Submodule S ((↥a × ↥c) × S) := LinearMap.ker φ
  -- `h : W → S ⧸ I`, `(a₁, c₁, t) ↦ [c₁]`.
  let H0 : (↥a × ↥c) × S →ₗ[S] S ⧸ I :=
    (Submodule.mkQ (I : Submodule S S)).comp ((c : Submodule S S).subtype.comp prC)
  let h : W →ₗ[S] S ⧸ I := H0.comp W.subtype
  -- `g : W → S ⧸ (a ⊔ c)`, `(a₁, c₁, t) ↦ [t]`.
  let G0 : (↥a × ↥c) × S →ₗ[S] S ⧸ (a ⊔ c) :=
    (Submodule.mkQ ((a ⊔ c) : Submodule S S)).comp prS
  let gRaw : W →ₗ[S] S ⧸ (a ⊔ c) := G0.comp W.subtype
  let tor : Submodule S (S ⧸ (a ⊔ c)) := LinearMap.ker (LinearMap.lsmul S (S ⧸ (a ⊔ c)) p)
  -- Description of `W` and of the two maps on its elements.
  have key : ∀ (a1 : ↥a) (c1 : ↥c) (t : S),
      (⟨⟨a1, c1⟩, t⟩ : (↥a × ↥c) × S) ∈ W ↔ (c1 : S) - (a1 : S) = t * p := by
    intro a1 c1 t
    simp only [W, LinearMap.mem_ker, φ, prA, prC, prS, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    constructor
    · intro hh; linear_combination hh
    · intro hh; rw [hh]; ring
  have h_apply : ∀ (a1 : ↥a) (c1 : ↥c) (t : S)
      (hw : (⟨⟨a1, c1⟩, t⟩ : (↥a × ↥c) × S) ∈ W),
      h ⟨⟨⟨a1, c1⟩, t⟩, hw⟩ = Submodule.Quotient.mk (c1 : S) := by
    intro a1 c1 t hw; rfl
  have g_apply : ∀ (a1 : ↥a) (c1 : ↥c) (t : S)
      (hw : (⟨⟨a1, c1⟩, t⟩ : (↥a × ↥c) × S) ∈ W),
      gRaw ⟨⟨⟨a1, c1⟩, t⟩, hw⟩ = Submodule.Quotient.mk t := by
    intro a1 c1 t hw; rfl
  -- `g` lands in the `p`-torsion of `S ⧸ (a ⊔ c)`: `t * p = c₁ - a₁ ∈ a ⊔ c`.
  have gmem : ∀ w : W, gRaw w ∈ tor := by
    intro w
    obtain ⟨⟨⟨a1, c1⟩, t⟩, hw⟩ := w
    simp only [tor, LinearMap.mem_ker, LinearMap.lsmul_apply, g_apply a1 c1 t hw,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hrel := (key a1 c1 t).mp hw
    have hpt : (p • t : S) = (c1 : S) - (a1 : S) := by
      rw [smul_eq_mul, hrel]; ring
    rw [hpt]
    exact Submodule.sub_mem (a ⊔ c) (SetLike.le_def.mp le_sup_right c1.2)
      (SetLike.le_def.mp le_sup_left a1.2)
  let g : W →ₗ[S] ↥tor := gRaw.codRestrict tor gmem
  -- `h` factors through the kernel of `S ⧸ I → S ⧸ J`.
  have hmem : ∀ w : W, h w ∈ LinearMap.ker (Submodule.factor hIJ) := by
    intro w
    obtain ⟨⟨⟨a1, c1⟩, t⟩, hw⟩ := w
    rw [LinearMap.mem_ker, h_apply a1 c1 t hw, Submodule.factor, Submodule.mapQ_apply]
    simp only [LinearMap.id_apply]
    rw [Submodule.Quotient.mk_eq_zero, hJ]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have hrel := (key a1 c1 t).mp hw
      have heq : (c1 : S) = (a1 : S) + t * p := by linear_combination hrel
      rw [heq]
      exact Submodule.mem_sup.mpr ⟨a1, a1.2, t * p,
        Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, rfl⟩
    · exact SetLike.le_def.mp le_sup_left c1.2
  let Φ : W →ₗ[S] ↥(LinearMap.ker (Submodule.factor hIJ)) := h.codRestrict _ hmem
  -- Surjectivity of `h` onto that kernel.
  have hrange : h.range = LinearMap.ker (Submodule.factor hIJ) := by
    apply le_antisymm
    · rintro z ⟨w, rfl⟩
      exact hmem w
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      rw [LinearMap.mem_range]
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (I : Submodule S S) z
      rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      rw [hJ] at hz
      obtain ⟨hxa, hxc⟩ := Submodule.mem_inf.mp hz
      obtain ⟨y1, hy1, z1, hz1, hy1z1⟩ := Submodule.mem_sup.mp hxa
      obtain ⟨y2, hy2, z2, hz2, hy2z2⟩ := Submodule.mem_sup.mp hxc
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz1
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz2
      have hr' : r * p = z1 := by simpa using hr
      have hs' : s * p = z2 := by simpa using hs
      have h1 : (y1 : S) + r * p = x := by rw [← hr'] at hy1z1; exact hy1z1
      have h2 : (y2 : S) + s * p = x := by rw [← hs'] at hy2z2; exact hy2z2
      have hrel : (y2 : S) - (y1 : S) = (r - s) * p := by linear_combination h2 - h1
      refine ⟨⟨⟨⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩, r - s⟩,
        (key ⟨y1, hy1⟩ ⟨y2, hy2⟩ (r - s)).mpr hrel⟩, ?_⟩
      rw [h_apply ⟨y1, hy1⟩ ⟨y2, hy2⟩ (r - s) _]
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hyx : (y2 : S) - x = -(s * p) := by linear_combination h2
      rw [hyx]
      exact Submodule.neg_mem _ (SetLike.le_def.mp le_sup_right
        (Submodule.mem_span_singleton.mpr ⟨s, rfl⟩))
  have hsurj : Function.Surjective Φ := by
    intro z
    have hz : z.1 ∈ h.range := by rw [hrange]; exact z.2
    obtain ⟨w, hw⟩ := hz
    exact ⟨w, Subtype.ext (by simpa [Φ] using hw)⟩
  -- `ker g ≤ ker h`: if `t = u + v` with `u ∈ a`, `v ∈ c`, then `c₁ - v * p = a₁ + u * p ∈ a ⊓ c`.
  have hkg : g.ker ≤ Φ.ker := by
    intro w hw
    obtain ⟨⟨⟨a1, c1⟩, t⟩, hW⟩ := w
    rw [LinearMap.mem_ker] at hw ⊢
    have hgw : gRaw ⟨⟨⟨a1, c1⟩, t⟩, hW⟩ = 0 := by
      have h2 : ((g ⟨⟨⟨a1, c1⟩, t⟩, hW⟩ : ↥tor) : S ⧸ (a ⊔ c)) = 0 := congrArg Subtype.val hw
      simpa [g] using h2
    rw [g_apply a1 c1 t hW, Submodule.Quotient.mk_eq_zero] at hgw
    have hh0 : h ⟨⟨⟨a1, c1⟩, t⟩, hW⟩ = 0 := by
      rw [h_apply a1 c1 t hW, Submodule.Quotient.mk_eq_zero, hI]
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hgw
      have hrel := (key a1 c1 t).mp hW
      have htp : t * p = u * p + v * p := by rw [← huv]; ring
      have hkey : (c1 : S) - v * p = (a1 : S) + u * p := by
        have hc1 : (c1 : S) = (a1 : S) + t * p := by linear_combination hrel
        rw [hc1, htp]; ring
      have hmeminf : (a1 : S) + u * p ∈ (a ⊓ c : Ideal S) := by
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · exact Submodule.add_mem (a : Submodule S S) a1.2
            (by simpa [mul_comm] using Submodule.smul_mem (a : Submodule S S) p hu)
        · rw [← hkey]
          exact Submodule.sub_mem (c : Submodule S S) c1.2
            (by simpa [mul_comm] using Submodule.smul_mem (c : Submodule S S) p hv)
      refine Submodule.mem_sup.mpr ⟨(a1 : S) + u * p, hmeminf, v * p,
        Submodule.mem_span_singleton.mpr ⟨v, rfl⟩, ?_⟩
      rw [← hkey]; ring
    apply Subtype.ext
    simpa [Φ] using hh0
  -- `ℓ(S ⧸ I) = ℓ(S ⧸ J) + ℓ(K)` for `K = ker (S ⧸ I → S ⧸ J)`.
  have hlen : Module.length S (S ⧸ I) =
      Module.length S (S ⧸ J) +
        Module.length S ↥(LinearMap.ker (Submodule.factor hIJ)) := by
    have h0 : Module.length S (S ⧸ I) =
        Module.length S ↥(LinearMap.ker (Submodule.factor hIJ)) + Module.length S (S ⧸ J) :=
      Module.length_eq_add_of_exact (LinearMap.ker (Submodule.factor hIJ)).subtype
        (Submodule.factor hIJ) (Submodule.subtype_injective _) (Submodule.factor_surjective hIJ)
        (LinearMap.exact_subtype_ker_map _)
    rw [h0, add_comm]
  have heqΦ : Module.length S (W ⧸ Φ.ker) =
      Module.length S ↥Φ.range := LinearEquiv.length_eq (LinearMap.quotKerEquivRange Φ)
  have h2 : Module.length S ↥(LinearMap.ker (Submodule.factor hIJ)) =
      Module.length S (W ⧸ Φ.ker) := by
    rw [heqΦ, LinearMap.range_eq_top.mpr hsurj, Module.length_top]
  have h3 : Module.length S (W ⧸ Φ.ker) ≤ Module.length S (W ⧸ g.ker) :=
    Module.length_le_of_surjective (Submodule.factor hkg) (Submodule.factor_surjective hkg)
  have heqg : Module.length S (W ⧸ g.ker) = Module.length S ↥g.range :=
    LinearEquiv.length_eq (LinearMap.quotKerEquivRange g)
  have h4 : Module.length S (W ⧸ g.ker) ≤ Module.length S ↥tor :=
    le_trans (le_of_eq heqg)
      (Module.length_le_of_injective (Submodule.subtype g.range) (Submodule.subtype_injective g.range))
  have h5 : Module.length S ↥(LinearMap.ker (Submodule.factor hIJ)) ≤ Module.length S ↥tor := by
    rw [h2]; exact le_trans h3 h4
  rw [hlen]
  exact add_le_add_right h5 _


end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.nilpotent_length_ker_le_quot -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `ℓ(ker f) ≤ ℓ(coker f)` for a nilpotent endomorphism

For an endomorphism `f` of a module `M` over a (possibly noncommutative) ring `S` with `f ^ n = 0`,
the length of the kernel of `f` is at most the length of its cokernel `M ⧸ range f`.

The proof has two halves.

* If `ℓ(M ⧸ range f) = ⊤` there is nothing to prove.
* Otherwise the two short exact sequences
  `0 → ker f → M → range f → 0` and `0 → range f → M → M ⧸ range f → 0`
  give `ℓ(ker f) + ℓ(range f) = ℓ(M) = ℓ(range f) + ℓ(M ⧸ range f)`, and canceling `ℓ(range f)`
  yields the claim.  Cancellation is legal because `ℓ(range f) ≠ ⊤`: indeed, for the descending
  filtration `M = B₀ ⊇ B₁ ⊇ ⋯ ⊇ Bₙ = 0` with `Bᵢ = range (f ^ i)`, each `Bᵢ ⧸ Bᵢ₊₁` is a quotient
  of `range f / range f²`, which is a quotient of `M ⧸ range f` via `f`; hence all `Bᵢ` are of
  finite length by additivity.
-/

namespace Work.BW.RB

/-- Length is additive for a submodule and its quotient. -/
private lemma bwLocal671_rb_len_quot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
  Module.length_eq_add_of_exact (Submodule.subtype N) (Submodule.mkQ N)
    (Submodule.subtype_injective N) (Submodule.mkQ_surjective N)
    (LinearMap.exact_subtype_mkQ N)

/-- Length is additive for a pair of nested submodules `N ≤ P`: the quotient `P ⧸ N` is realized
as the image of `P` in `M ⧸ N`. -/
private lemma bwLocal671_rb_len_nested {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N P : Submodule R M} (h : N ≤ P) :
    Module.length R P = Module.length R N + Module.length R (Submodule.map (Submodule.mkQ N) P) := by
  set g : P →ₗ[R] M ⧸ N := (Submodule.mkQ N).comp P.subtype with hg
  have hker : LinearMap.ker g = N.comap P.subtype := by
    ext x
    simp [hg, LinearMap.mem_ker, Submodule.mem_comap]
  have hrange : LinearMap.range g = Submodule.map (Submodule.mkQ N) P := by
    rw [hg, LinearMap.range_comp, Submodule.range_subtype]
  have hstd := bwLocal671_rb_len_quot (R := R) (M := P) (LinearMap.ker g)
  rw [hker] at hstd
  have h1 : Module.length R (N.comap P.subtype) = Module.length R N :=
    (Submodule.comapSubtypeEquivOfLe h).length_eq
  have h2 : Module.length R (P ⧸ N.comap P.subtype) =
      Module.length R (Submodule.map (Submodule.mkQ N) P) := by
    have hh := (LinearMap.quotKerEquivRange g).length_eq
    rw [hker] at hh
    rw [hrange] at hh
    exact hh
  rw [h1, h2] at hstd
  exact hstd

/-- The image of `range f` under `f ^ i` is `range (f ^ (i+1))`. -/
private lemma bwLocal671_rb_map_range_pow {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    (f : M →ₗ[S] M) (i : ℕ) :
    Submodule.map (f^i) (LinearMap.range f) = LinearMap.range (f^(i+1)) := by
  rw [← LinearMap.range_comp f (f^i), pow_succ]
  rfl

/-- The ranges of the powers of an endomorphism form a descending chain. -/
private lemma bwLocal671_rb_range_pow_succ_le {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    (f : M →ₗ[S] M) (i : ℕ) :
    LinearMap.range (f^(i+1)) ≤ LinearMap.range (f^i) := by
  rw [pow_succ]
  exact LinearMap.range_comp_le_range f (f^i)

theorem nilpotent_length_ker_le_quot {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    (f : M →ₗ[S] M) (n : ℕ) (h : f ^ n = 0) :
    Module.length S (LinearMap.ker f) ≤ Module.length S (M ⧸ LinearMap.range f) := by
  by_cases hc : Module.length S (M ⧸ LinearMap.range f) = ⊤
  · rw [hc]; exact le_top
  set B : ℕ → Submodule S M := fun i => LinearMap.range (f ^ i) with hB
  have hB0 : B 0 = ⊤ := by simp [hB, pow_zero, Module.End.one_eq_id]
  have hB1 : B 1 = LinearMap.range f := by simp [hB]
  have hBn : B n = ⊥ := by simp [hB, h]
  have hmap : ∀ i, Submodule.map (f^i) (LinearMap.range f) = B (i+1) := by
    intro i
    rw [bwLocal671_rb_map_range_pow, hB]
  -- `Bᵢ ⧸ Bᵢ₊₁` is a quotient of `M ⧸ range f`, hence of length at most `ℓ(M ⧸ range f)`
  have hQle : ∀ i, Module.length S (Submodule.map (Submodule.mkQ (B (i+1))) (B i)) ≤
      Module.length S (M ⧸ B 1) := by
    intro i
    have hle : B 1 ≤ (B (i+1)).comap (f^i) := by
      rw [hB1, ← Submodule.map_le_iff_le_comap, hmap i]
    have hrange : LinearMap.range ((B 1).mapQ (B (i+1)) (f^i) hle) =
        Submodule.map (Submodule.mkQ (B (i+1))) (B i) :=
      Submodule.range_mapQ (B 1) (B (i+1)) (f^i) hle
    have h2 := Module.length_le_of_surjective ((B 1).mapQ (B (i+1)) (f^i) hle).rangeRestrict
      (LinearMap.surjective_rangeRestrict _)
    rwa [hrange] at h2
  -- additivity along the filtration
  have hstep : ∀ i, Module.length S (B i) =
      Module.length S (B (i+1)) +
        Module.length S (Submodule.map (Submodule.mkQ (B (i+1))) (B i)) := by
    intro i
    have hmono : B (i+1) ≤ B i := by
      rw [hB]
      exact bwLocal671_rb_range_pow_succ_le f i
    exact bwLocal671_rb_len_nested hmono
  -- hence all `Bᵢ` have finite length
  have hfin : ∀ k, k ≤ n → Module.length S (B (n - k)) ≠ ⊤ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hBn, Module.length_bot]
      simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hb : Module.length S (B (n - k)) ≠ ⊤ := ih hk'
      have hsub : n - (k + 1) + 1 = n - k := by omega
      have hq : Module.length S (Submodule.map (Submodule.mkQ (B (n - k)))
          (B (n - (k + 1)))) ≠ ⊤ := by
        have := hQle (n - (k + 1))
        rw [hsub] at this
        exact fun htop => hc (top_le_iff.mp (htop ▸ this))
      have hst := hstep (n - (k + 1))
      rw [hsub] at hst
      rw [hst]
      intro hcontra
      rcases ENat.add_eq_top.mp hcontra with hh | hh
      · exact hb hh
      · exact hq hh
  have hM : Module.length S M ≠ ⊤ := by
    have := hfin n le_rfl
    rwa [Nat.sub_self, hB0, Module.length_top] at this
  -- the two exact sequences
  have h1 : Module.length S M =
      Module.length S (LinearMap.ker f) + Module.length S (LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict f)
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have h2 : Module.length S M = Module.length S (LinearMap.range f) +
      Module.length S (M ⧸ LinearMap.range f) :=
    Module.length_eq_add_of_exact (Submodule.subtype _) (Submodule.mkQ _)
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  have hne : Module.length S (LinearMap.range f) ≠ ⊤ := by
    intro htop
    exact hM (by rw [h2, htop, top_add])
  -- cancel `ℓ(range f)`
  have key := h1.symm.trans h2
  rw [add_comm (Module.length S (LinearMap.ker f)) (Module.length S (LinearMap.range f))] at key
  exact (WithTop.add_left_cancel hne key).le

end Work.BW.RB

end
