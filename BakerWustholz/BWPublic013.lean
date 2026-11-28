/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic012
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.poly_natDegree_eventually_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A polynomial `Q` which is eventually nonnegative and eventually bounded above by a polynomial
`P` has `natDegree Q ≤ natDegree P`. (If `deg Q > deg P` then the leading coefficient of `Q` is
positive — otherwise `Q` would be negative for large `t` — so `Q - P → +∞`, contradicting
`Q ≤ P` eventually.) Used to compare the degrees of the ray Hilbert polynomials of `q` and of the
cut ideal `p + (Q)`, given only `dim (R/q)_{tD} ≤ dim (R/(p+(Q)))_{tD}` for large `t`. -/
theorem poly_natDegree_eventually_le {P Q : Polynomial ℚ}
    (h : ∀ᶠ t : ℕ in Filter.atTop, Q.eval (t : ℚ) ≤ P.eval (t : ℚ))
    (hQ : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ Q.eval (t : ℚ)) :
    Q.natDegree ≤ P.natDegree := by
  by_contra hcon
  rw [not_le] at hcon
  -- `Q` has degree at least `P.natDegree + 1 ≥ 1`, hence positive degree.
  have hdegQ : 0 < Q.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    omega
  -- If the leading coefficient of `Q` were negative, `Q` would be negative for large `t`,
  -- contradicting eventual nonnegativity.
  have hlcQ : 0 ≤ Q.leadingCoeff := by
    by_contra hneg
    rw [not_le] at hneg
    have h_ev : ∀ᶠ x : ℚ in Filter.atTop, Q.eval x < 0 :=
      (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos Q hdegQ hneg.le).eventually
        (Filter.eventually_lt_atBot 0)
    obtain ⟨t, ht1, ht2⟩ := (h_ev.natCast_atTop.and hQ).exists
    linarith
  have hdegP : P.degree < Q.degree := Polynomial.degree_lt_degree hcon
  -- `Q - P` has the same degree and leading coefficient as `Q`, so it tends to `+∞`.
  have hdegR : 0 < (Q - P).degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdegP]
    exact hdegQ
  have hlcR : 0 ≤ (Q - P).leadingCoeff := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hdegP]
    exact hlcQ
  have h_ev : ∀ᶠ x : ℚ in Filter.atTop, 0 < (Q - P).eval x :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (Q - P) hdegR hlcR).eventually
      (Filter.eventually_gt_atTop 0)
  obtain ⟨t, ht1, ht2⟩ := (h_ev.natCast_atTop.and h).exists
  rw [Polynomial.eval_sub] at ht1
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayDim_lt_of_lt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `rayDim_lt_of_lt`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

variable {N : ℕ}

/-! ### Multidegree bookkeeping for monomials -/

private lemma bwLocal595_mdeg_apply (v : Fin (N + 1) × Fin 2) (i : Fin (N + 1)) :
    mdeg N v i = if v.1 = i then 1 else 0 := by
  by_cases h : v.1 = i <;> simp [mdeg, h]

private lemma bwLocal595_weight_apply (m : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    Finsupp.weight (mdeg N) m i = ∑ v, m v * (if v.1 = i then 1 else 0) := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, bwLocal595_mdeg_apply, smul_eq_mul]

private lemma bwLocal595_exists_support_of_weight_apply_pos {m : Fin (N + 1) × Fin 2 →₀ ℕ}
    {e : Fin (N + 1) →₀ ℕ} (h : Finsupp.weight (mdeg N) m = e) {i : Fin (N + 1)}
    (hi : 1 ≤ e i) : ∃ j : Fin 2, m (i, j) ≠ 0 := by
  have hsum : e i = ∑ v, m v * (if v.1 = i then 1 else 0) := by
    rw [← h]; exact bwLocal595_weight_apply m i
  have hne : (∑ v, m v * (if v.1 = i then 1 else 0)) ≠ 0 := by omega
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmv : m v ≠ 0 := fun h0 => hv (by rw [h0, zero_mul])
  have hvi : v.1 = i := by
    by_contra hc
    exact hv (by rw [if_neg hc, mul_zero])
  refine ⟨v.2, ?_⟩
  rwa [show (i, v.2) = v from by rw [← hvi]]

private lemma bwLocal595_sum_smul_mdeg_apply (a : Fin (N + 1) → ℕ) (j : Fin (N + 1) → Fin 2) (i : Fin (N + 1)) :
    (∑ i' : Fin (N + 1), a i' • mdeg N (i', j i')) i = a i := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.smul_apply, bwLocal595_mdeg_apply, if_pos rfl, smul_eq_mul, mul_one]
  · intro i' _ hne
    rw [Finsupp.smul_apply, bwLocal595_mdeg_apply, if_neg hne, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### The multihomogeneous pieces as spans of monomials -/

private lemma bwLocal595_monomial_mem_homPiece {e : Fin (N + 1) →₀ ℕ}
    {m : Fin (N + 1) × Fin 2 →₀ ℕ} (h : Finsupp.weight (mdeg N) m = e) :
    (monomial m (1 : ℂ)) ∈ homPiece N e := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ h

private lemma bwLocal595_homPiece_eq_span (e : Fin (N + 1) →₀ ℕ) :
    homPiece N e = Submodule.span ℂ ((fun m => MvPolynomial.monomial m (1 : ℂ)) ''
      {m | Finsupp.weight (mdeg N) m = e}) := by
  rw [homPiece, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact MvPolynomial.restrictSupport_eq_span ℂ _

/-- If both variables of the `i`-th factor lie in an ideal `I`, and the `i`-th multidegree is
nonzero, then `I` contains the whole multihomogeneous piece. -/
private lemma bwLocal595_homPiece_le_of_both_X_mem {I : Ideal (MR N)} {i : Fin (N + 1)}
    (h0 : MvPolynomial.X (i, 0) ∈ I) (h1 : MvPolynomial.X (i, 1) ∈ I)
    {e : Fin (N + 1) →₀ ℕ} (he : 1 ≤ e i) : homPiece N e ≤ I.restrictScalars ℂ := by
  rw [bwLocal595_homPiece_eq_span, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨j, hj⟩ := bwLocal595_exists_support_of_weight_apply_pos hm he
  have hX : MvPolynomial.X (i, j) ∈ I := by
    fin_cases j
    · exact h0
    · exact h1
  have hdvd : MvPolynomial.X (i, j) ∣ MvPolynomial.monomial m (1 : ℂ) :=
    MvPolynomial.X_dvd_monomial.mpr (Or.inr hj)
  obtain ⟨c, hc⟩ := hdvd
  simpa [hc] using Ideal.mul_mem_right c I hX

private lemma bwLocal595_prod_notMem_of_notMem {I : Ideal (MR N)} (hp : I.IsPrime) {ι : Type*} {s : Finset ι}
    {f : ι → MR N} (h : ∀ i ∈ s, f i ∉ I) : ∏ i ∈ s, f i ∉ I := by
  classical
  refine Finset.prod_induction _ (fun x => x ∉ I) ?_ ?_ h
  · intro a b ha hb hab
    exact (hp.mem_or_mem hab).elim ha hb
  · intro h1
    exact (Ideal.ne_top_iff_one I).mp hp.ne_top h1

private theorem bwLocal595_exists_cut_element (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p q : Ideal (MR N)) (hp : p.IsPrime) (hq : q.IsPrime) (hpH : MultiHom N p)
    (hqH : MultiHom N q) (hpq : p < q) (hq0 : rayPoly N D q ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ Q ∈ homPiece N (k • D), Q ∈ q ∧ Q ∉ p := by
  classical
  have hne : p ≠ q := hpq.ne
  have hle : p ≤ q := hpq.le
  have hnotsub : ¬ (q : Set (MR N)) ⊆ p := by
    intro hsub
    exact hne (le_antisymm hle fun x hx => hsub hx)
  obtain ⟨f, hfq, hfp⟩ := Set.not_subset.mp hnotsub
  obtain ⟨d, hd⟩ : ∃ d : Fin (N + 1) →₀ ℕ,
      MvPolynomial.weightedHomogeneousComponent (mdeg N) d f ∉ p := by
    by_contra hc
    push Not at hc
    have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) f
    have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) f
    rw [finsum_eq_sum _ hfin] at hsum
    refine hfp (hsum ▸ Submodule.sum_mem _ fun d _ => hc d)
  set g : MR N := MvPolynomial.weightedHomogeneousComponent (mdeg N) d f with hgdef
  have hgq : g ∈ q := hqH f hfq d
  have hgne : g ≠ 0 := fun h => hd (h ▸ p.zero_mem)
  have hghom : MvPolynomial.IsWeightedHomogeneous (mdeg N) g d :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d f
  have hvar : ∀ i : Fin (N + 1), ∃ j : Fin 2, MvPolynomial.X (i, j) ∉ p := by
    intro i
    by_contra hc
    push Not at hc
    have hzero : ∀ t : ℕ, 1 ≤ t → rayHilb N D q t = 0 := by
      intro t ht
      have hpiece : homPiece N (t • D) ≤ q.restrictScalars ℂ := fun x hx =>
        hle (bwLocal595_homPiece_le_of_both_X_mem (hc 0) (hc 1) (by
          rw [Finsupp.smul_apply, smul_eq_mul]
          simpa using Nat.mul_le_mul ht (hD i)) hx)
      unfold rayHilb
      have htop : Submodule.comap (homPiece N (t • D)).subtype (q.restrictScalars ℂ) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact hpiece x.2
      rw [htop]
      haveI : Subsingleton (↥(homPiece N (t • D)) ⧸
          (⊤ : Submodule ℂ ↥(homPiece N (t • D)))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton
    have hpoly : IsRayPoly N D q 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [hzero t ht]; simp
    exact hq0 (rayPoly_eq hpoly)
  choose j hj using hvar
  let k : ℕ := 1 + ∑ i : Fin (N + 1), d i
  have hk : 1 ≤ k := by simp [k]
  have hkD : ∀ i, d i ≤ k * D i := by
    intro i
    have h1 : k ≤ k * D i := Nat.le_mul_of_pos_right k (by have := hD i; omega)
    have h2 : d i ≤ k := by
      have h3 : d i ≤ ∑ i : Fin (N + 1), d i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [k]
      omega
    exact le_trans h2 h1
  let M : MR N := ∏ i : Fin (N + 1), MvPolynomial.X (i, j i) ^ (k * D i - d i)
  have hMhom : MvPolynomial.IsWeightedHomogeneous (mdeg N) M
      (∑ i : Fin (N + 1), (k * D i - d i) • mdeg N (i, j i)) := by
    refine MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ ?_
    intro i _
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, j i)).pow _
  have hdeg : d + (∑ i : Fin (N + 1), (k * D i - d i) • mdeg N (i, j i)) = k • D := by
    ext i
    rw [Finsupp.add_apply, bwLocal595_sum_smul_mdeg_apply, Finsupp.smul_apply, smul_eq_mul]
    have := hkD i
    omega
  have hQhom : MvPolynomial.IsWeightedHomogeneous (mdeg N) (g * M) (k • D) := by
    have h := hghom.mul hMhom
    rwa [hdeg] at h
  have hMp : M ∉ p := by
    refine bwLocal595_prod_notMem_of_notMem hp ?_
    intro i _
    rcases Nat.eq_zero_or_pos (k * D i - d i) with h | h
    · rw [h, pow_zero]
      exact fun h1 => (Ideal.ne_top_iff_one p).mp hp.ne_top h1
    · exact fun hpow => hj i (hp.mem_of_pow_mem _ hpow)
  have hQmem : g * M ∈ homPiece N (k • D) := by
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact hQhom
  have hQq : g * M ∈ q := Ideal.mul_mem_right M q hgq
  have hQp : g * M ∉ p := fun hab => (hp.mem_or_mem hab).elim hd hMp
  exact ⟨k, hk, g * M, hQmem, hQq, hQp⟩

/-! ### Basic facts about the ray Hilbert polynomial -/

private lemma bwLocal595_isRayPoly_rayPoly_of_ne_zero {N : ℕ} {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)}
    (h : rayPoly N D I ≠ 0) : IsRayPoly N D I (rayPoly N D I) := by
  by_cases hh : ∃ q, IsRayPoly N D I q
  · unfold rayPoly
    rw [dif_pos hh]
    exact Classical.choose_spec hh
  · exact absurd (show rayPoly N D I = 0 from by
      unfold rayPoly; rw [dif_neg hh]) h

/-! ### The ray Hilbert function is antitone in the ideal -/

private lemma bwLocal595_rayHilb_anti {N : ℕ} (D : Fin (N + 1) →₀ ℕ) {I J : Ideal (MR N)} (hIJ : I ≤ J)
    (t : ℕ) : rayHilb N D J t ≤ rayHilb N D I t := by
  haveI := rayHilb_finite N (t • D)
  unfold rayHilb
  have hmono : Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ) ≤
      Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ) :=
    Submodule.comap_mono fun x hx => hIJ hx
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ))
  have h2 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ))
  have h3 : Module.finrank ℂ
        ↥(Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) ≤
      Module.finrank ℂ
        ↥(Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ)) :=
    Submodule.finrank_mono hmono
  omega

/-! ### From the exact sequence to the ray Hilbert polynomial of the cut ideal -/

private lemma bwLocal595_isRayPoly_cut {N : ℕ} {D : Fin (N + 1) →₀ ℕ} {k : ℕ} (hk : 1 ≤ k) {I : Ideal (MR N)}
    (hI : MultiHom N I) {Q : MR N} (hQ : Q ∈ homPiece N (k • D))
    (hreg : ∀ f, Q * f ∈ I → f ∈ I) {P : Polynomial ℚ} (hP : IsRayPoly N D I P) :
    IsRayPoly N D (I ⊔ Ideal.span {Q})
      (P - P.comp (Polynomial.X - Polynomial.C (k : ℚ))) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hP
  refine Filter.eventually_atTop.mpr ⟨T + k, fun t ht => ?_⟩
  have hkt : k ≤ t := by omega
  have hTt : T ≤ t := by omega
  have hTtk : T ≤ t - k := by omega
  have hcut := rayHilb_cut D k hk I hI Q hQ hreg (t - k)
  rw [Nat.sub_add_cancel hkt] at hcut
  have hsub : rayHilb N D (I ⊔ Ideal.span {Q}) t =
      rayHilb N D I t - rayHilb N D I (t - k) := by omega
  have hble : rayHilb N D I (t - k) ≤ rayHilb N D I t := by omega
  rw [hsub, Nat.cast_sub hble, hT t hTt, hT (t - k) hTtk]
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Nat.cast_sub hkt]

/-! ### The main theorem -/


/-! ### The ray Hilbert polynomial of a multihomogeneous ideal

The design of the multiplicity block feeds the ray Hilbert polynomial of `p` in through block A2
(`Submission.Work.BW.rayHilb_poly`).  Instead of that node, this file derives the needed input from
the *general* multigraded Hilbert–Samuel theorem `Work.RB.graded_hilbert` (a variable has weight a
basis vector, so the multigraded Hilbert function of a multigraded ideal is, for all sufficiently
large multidegrees, given by a polynomial in the multidegree); restricting that polynomial to the
ray `t ↦ t • D` (`D ≥ 1`) gives the univariate polynomial required by `IsRayPoly`.

If `Work.BW.rayHilb_poly` is available, `rayHilb_poly D hD p hpH` can be used in place of
`bwLocal595_isRayPoly_of_multigraded D hD p hpH` in `rayDim_lt_of_lt` below (it yields the same
`IsRayPoly N D p P0`). -/


/-- Substituting `X i ↦ a i * x` commutes with evaluating a multivariate polynomial at `x`. -/
private lemma bwLocal595_eval_eval₂Hom_ray (n : ℕ) (P : MvPolynomial (Fin n) ℚ) (a : Fin n → ℚ) (x : ℚ) :
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X) P).eval x
      = P.eval (fun i => a i * x) := by
  let φ : MvPolynomial (Fin n) ℚ →+* ℚ := (Polynomial.evalRingHom x).comp
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X))
  let ψ : MvPolynomial (Fin n) ℚ →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun i => a i * x)
  have hφψ : φ = ψ := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r; simp [φ, ψ]
    · intro i; simp [φ, ψ]
  exact congrFun (congrArg DFunLike.coe hφψ) P

/-- **Ray Hilbert polynomial from the general multigraded Hilbert–Samuel theorem.** If every
variable has weight a basis vector then the multigraded Hilbert function of a graded ideal is
eventually a polynomial in the multidegree, so its restriction to the ray `t ↦ t • D` with `D ≥ 1`
is eventually a polynomial in `t`. -/
private theorem bwLocal595_isRayPoly_of_multigraded {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) : ∃ P : Polynomial ℚ, IsRayPoly N D I P := by
  obtain ⟨P, M, hP⟩ := Work.RB.graded_hilbert (n := N + 1) (σ := Fin (N + 1) × Fin 2)
    (w := mdeg N) (fun v => ⟨v.1, rfl⟩) I (fun p hp d => hI p hp d)
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C ((D i : ℚ)) * Polynomial.X) P, ?_⟩
  rw [IsRayPoly]
  filter_upwards [Filter.eventually_ge_atTop M] with t ht
  have hdt : ∀ i : Fin (N + 1), M ≤ (t • D) i := by
    intro i
    rw [Finsupp.smul_apply, smul_eq_mul]
    calc M ≤ t := ht
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * D i := Nat.mul_le_mul_left t (hD i)
  have h1 := hP (t • D) hdt
  have h2 : (fun i : Fin (N + 1) => (((t • D) i : ℕ) : ℚ)) = fun i => (D i : ℚ) * (t : ℚ) := by
    funext i
    rw [Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h2] at h1
  have h3 : ((rayHilb N D I t : ℕ) : ℚ) =
      ((Module.finrank ℂ (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) (t • D) ⧸
        Submodule.comap (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) (t • D)).subtype
          (I.restrictScalars ℂ)) : ℕ) : ℚ) := rfl
  rw [h3, h1, bwLocal595_eval_eval₂Hom_ray]

/-- Block A3e, with the ray Hilbert polynomial of `p` supplied by block A2: if `P0` is a
polynomial eventually equal to `t ↦ dim (R/p)_{tD}`, then the ray dimension strictly drops when
passing from `p` to the strictly larger relevant prime `q`. -/
private theorem bwLocal595_rayDim_lt_of_isRayPoly {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p q : Ideal (MR N)) (hp : p.IsPrime) (hq : q.IsPrime) (hpH : MultiHom N p)
    (hqH : MultiHom N q) (hpq : p < q) (hq0 : rayPoly N D q ≠ 0) (P0 : Polynomial ℚ)
    (hP0 : IsRayPoly N D p P0) :
    rayDim N D q < rayDim N D p := by
  classical
  -- a multihomogeneous element of multidegree `k • D` in `q \ p`
  obtain ⟨k, hk, Q, hQmem, hQq, hQp⟩ := bwLocal595_exists_cut_element D hD p q hp hq hpH hqH hpq hq0
  -- `Q` is a non-zerodivisor modulo `p`
  have hreg : ∀ f, Q * f ∈ p → f ∈ p := fun f hf =>
    (hp.mem_or_mem hf).elim (fun h => absurd h hQp) id
  -- the cut ideal sits between `p` and `q`
  have hIQ : p ⊔ Ideal.span {Q} ≤ q :=
    sup_le hpq.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQq))
  -- the exact sequence gives the ray Hilbert polynomial of the cut ideal
  have hcut : IsRayPoly N D (p ⊔ Ideal.span {Q})
      (P0 - P0.comp (Polynomial.X - Polynomial.C (k : ℚ))) :=
    bwLocal595_isRayPoly_cut hk hpH hQmem hreg hP0
  have hqpoly : IsRayPoly N D q (rayPoly N D q) := bwLocal595_isRayPoly_rayPoly_of_ne_zero hq0
  have hdimp : rayDim N D p = P0.natDegree := by rw [rayDim, rayPoly_eq hP0]
  by_cases hr : P0.natDegree = 0
  · -- degenerate case: `P0` is a constant, so the cut ideal has vanishing ray Hilbert function
    exfalso
    have hz : P0 - P0.comp (Polynomial.X - Polynomial.C (k : ℚ)) = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr, Polynomial.C_comp, sub_self]
    rw [hz] at hcut
    have hqzero : IsRayPoly N D q 0 := by
      filter_upwards [hcut] with t ht
      have hI0 : rayHilb N D (p ⊔ Ideal.span {Q}) t = 0 := by
        have h := ht
        simp only [Polynomial.eval_zero] at h
        exact_mod_cast h
      have hle := bwLocal595_rayHilb_anti D hIQ t
      rw [hI0] at hle
      rw [Nat.eq_zero_of_le_zero hle]
      simp
    exact hq0 (rayPoly_eq hqzero)
  · -- main case: the degree of the ray Hilbert polynomial drops by one
    have hr1 : 0 < P0.natDegree := Nat.pos_of_ne_zero hr
    have hanti : ∀ᶠ t : ℕ in Filter.atTop,
        (rayPoly N D q).eval (t : ℚ) ≤
          (P0 - P0.comp (Polynomial.X - Polynomial.C (k : ℚ))).eval (t : ℚ) := by
      filter_upwards [hqpoly, hcut] with t ht1 ht2
      rw [← ht1, ← ht2]
      exact_mod_cast bwLocal595_rayHilb_anti D hIQ t
    have hnonneg : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ (rayPoly N D q).eval (t : ℚ) := by
      filter_upwards [hqpoly] with t ht
      rw [← ht]
      exact Nat.cast_nonneg _
    have hle := poly_natDegree_eventually_le hanti hnonneg
    rw [poly_shift_natDegree P0 k hk] at hle
    rw [rayDim, hdimp]
    omega


/-- Block A3e. A strictly larger relevant multihomogeneous prime has strictly smaller ray
dimension (cut `p` by an element of `q \ p`, made of multidegree `kD`, and use A3a). -/
theorem rayDim_lt_of_lt {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p q : Ideal (MR N)) (hp : p.IsPrime) (hq : q.IsPrime) (hpH : MultiHom N p)
    (hqH : MultiHom N q) (hpq : p < q) (hq0 : rayPoly N D q ≠ 0) :
    rayDim N D q < rayDim N D p := by
  obtain ⟨P0, hP0⟩ := bwLocal595_isRayPoly_of_multigraded D hD p hpH
  exact bwLocal595_rayDim_lt_of_isRayPoly D hD p q hp hq hpH hqH hpq hq0 P0 hP0

end Work.BW

end

/- SOURCE: Submission.Work.BW.homPiece_finrank -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## The multihomogeneous piece of the coordinate ring of `(P¹)^{N+1}`

We compute the `ℂ`-dimension of `homPiece N d = (weightedHomogeneousSubmodule ℂ (mdeg N) d)`,
the piece of `ℂ[X_{i,0}, X_{i,1} : i]` where both variables of the `i`-th factor have weight `eᵢ`.

`homPiece N d` is `restrictSupport ℂ S` for the set `S` of exponent vectors `D` whose weighted
degree is `d`; the monomials indexed by `S` form a basis. The weighted degree of `D` at the `i`-th
coordinate is `D (i,0) + D (i,1)` (`weight_mdeg_apply` below), so `S` is in bijection with
`∏ i, Fin (d i + 1)` (`homPieceIndexEquiv`), whose cardinality is `∏ i, (d i + 1)`.
-/

/-- The coefficient at `i` of the weighted degree of an exponent vector: the two variables of the
`i`-th factor both have weight `eᵢ`, so they contribute `D (i,0)` and `D (i,1)`. -/
lemma weight_mdeg_apply {N : ℕ} (D : (Fin (N + 1) × Fin 2) →₀ ℕ) (i : Fin (N + 1)) :
    (Finsupp.weight (mdeg N) D) i = D (i, 0) + D (i, 1) := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp only [mdeg, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Exponent vectors of monomials of weighted degree `d`: the monomials they index form a basis
of `homPiece N d`. -/
noncomputable def homIndexSet {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    Set ((Fin (N + 1) × Fin 2) →₀ ℕ) :=
  {D | Finsupp.weight (mdeg N) D = d}

/-- The monomials of `homPiece N d` are `∏ i, X_{i,0}^{a_i} X_{i,1}^{d i - a_i}` with
`a_i ∈ {0, …, d i}`; this is the corresponding bijection of exponent vectors. -/
noncomputable def homPieceIndexEquiv {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    homIndexSet d ≃ ((i : Fin (N + 1)) → Fin (d i + 1)) where
  toFun D := fun i => ⟨D.1 (i, 0), by
    have hD : Finsupp.weight (mdeg N) D.1 = d := D.2
    have h := DFunLike.congr_fun hD i
    rw [weight_mdeg_apply] at h
    omega⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun v : Fin (N + 1) × Fin 2 =>
      if v.2 = 0 then (a v.1 : ℕ) else d v.1 - a v.1), by
    ext i
    rw [weight_mdeg_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    have ha : (a i : ℕ) ≤ d i := by have := (a i).isLt; omega
    simp only [Fin.isValue, Fin.reduceEq, reduceIte]
    omega⟩
  left_inv D := by
    apply Subtype.ext
    ext v
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    obtain ⟨i, j⟩ := v
    fin_cases j
    · simp
    · simp
      have hD : Finsupp.weight (mdeg N) D.1 = d := D.2
      have h := DFunLike.congr_fun hD i
      rw [weight_mdeg_apply] at h
      omega
  right_inv a := by
    funext i
    apply Fin.ext
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    simp

/-- The multihomogeneous piece `homPiece N d` of the coordinate ring of `(P¹)^{N+1}` (variables
`X_{i,0}, X_{i,1}` for `i : Fin (N+1)`, both of weight `eᵢ`) has `ℂ`-dimension `∏ i, (d i + 1)`:
its monomial basis consists of `∏ i, X_{i,0}^{a_i} X_{i,1}^{b_i}` with `a_i + b_i = d i`.
This is the Hilbert-function computation behind `Work.BW.rayDeg_bot` (`H(⊥; D) = (N+1)! ∏ D_i`). -/
theorem homPiece_finrank {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    Module.finrank ℂ (homPiece N d) = ∏ i, (d i + 1) := by
  have hEq : homPiece N d = MvPolynomial.restrictSupport ℂ (homIndexSet d) := by
    change MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d
      = MvPolynomial.restrictSupport ℂ (homIndexSet d)
    rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
    rfl
  have hfin : Fintype ↥(homIndexSet d) :=
    Fintype.ofEquiv ((i : Fin (N + 1)) → Fin (d i + 1)) (homPieceIndexEquiv d).symm
  rw [hEq, Module.finrank_eq_card_basis
    (MvPolynomial.basisRestrictSupport ℂ (homIndexSet d))]
  rw [Fintype.card_congr (homPieceIndexEquiv d), Fintype.card_pi]
  simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayDeg_bot -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `rayDeg_bot`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-- `finrank` of a quotient by the zero submodule. -/
lemma finrank_quot_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    Module.finrank R (M ⧸ (⊥ : Submodule R M)) = Module.finrank R M :=
  LinearEquiv.finrank_eq <|
    (Submodule.quotEquivOfEq ⊥ (LinearMap.id : M →ₗ[R] M).ker
      (LinearMap.ker_id).symm).trans
      (LinearMap.quotKerEquivOfSurjective (LinearMap.id : M →ₗ[R] M) Function.surjective_id)

/-- The ray Hilbert function of the zero ideal is `t ↦ ∏ i (t * D i + 1)`. -/
lemma rayHilb_bot (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    rayHilb N D (⊥ : Ideal (MR N)) t = ∏ i, (t * D i + 1) := by
  rw [rayHilb]
  have hker : Submodule.comap (homPiece N (t • D)).subtype
      (Submodule.restrictScalars ℂ (⊥ : Ideal (MR N))) = ⊥ := by
    rw [Submodule.restrictScalars_bot, Submodule.comap_bot, Submodule.ker_subtype]
  rw [hker, finrank_quot_bot, homPiece_finrank]
  simp

/-- The polynomial `∏ i (D i · X + 1)`, the ray Hilbert polynomial of `⊥`. -/
noncomputable def rayBotPoly (N : ℕ) (D : Fin (N + 1) →₀ ℕ) : Polynomial ℚ :=
  ∏ i, (Polynomial.C (D i : ℚ) * Polynomial.X + 1)

lemma rayBotPoly_eval (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (x : ℚ) :
    (rayBotPoly N D).eval x = ∏ i, ((D i : ℚ) * x + 1) := by
  rw [rayBotPoly, Polynomial.eval_prod]
  simp

lemma isRayPoly_bot (N : ℕ) (D : Fin (N + 1) →₀ ℕ) :
    IsRayPoly N D (⊥ : Ideal (MR N)) (rayBotPoly N D) := by
  filter_upwards with t
  rw [rayHilb_bot, rayBotPoly_eval]
  push_cast
  exact Finset.prod_congr rfl fun i _ => by ring

lemma D_cast_ne_zero (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (i : Fin (N + 1)) : (D i : ℚ) ≠ 0 := by
  have := hD i
  exact_mod_cast (by omega : D i ≠ 0)

lemma rayBotFactor_ne_zero (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (i : Fin (N + 1)) : (Polynomial.C (D i : ℚ) * Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
  intro h
  have h1 : (Polynomial.C (D i : ℚ) * Polynomial.X + 1).coeff 1 = (D i : ℚ) := by
    simp [Polynomial.coeff_add, Polynomial.coeff_one]
  rw [h] at h1
  simp at h1
  exact D_cast_ne_zero N D hD i h1.symm

lemma rayBotPoly_ne_zero (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    rayBotPoly N D ≠ 0 := by
  rw [rayBotPoly, Finset.prod_ne_zero_iff]
  exact fun i _ => rayBotFactor_ne_zero N D hD i

lemma rayBotPoly_aux1 (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (i : Fin (N + 1)) : (Polynomial.C (D i : ℚ) * Polynomial.X).natDegree = 1 := by
  rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (D_cast_ne_zero N D hD i))
      Polynomial.X_ne_zero, Polynomial.natDegree_C, Polynomial.natDegree_X]

lemma rayBotFactor_natDegree (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (i : Fin (N + 1)) :
    (Polynomial.C (D i : ℚ) * Polynomial.X + 1).natDegree = 1 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (p := Polynomial.C (D i : ℚ) * Polynomial.X)
    (q := 1) (by rw [rayBotPoly_aux1 N D hD i, Polynomial.natDegree_one]; norm_num)]
  exact rayBotPoly_aux1 N D hD i

lemma rayBotPoly_natDegree (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    (rayBotPoly N D).natDegree = N + 1 := by
  rw [rayBotPoly, Polynomial.natDegree_prod Finset.univ _
    (fun i _ => rayBotFactor_ne_zero N D hD i)]
  trans ∑ _i : Fin (N + 1), (1 : ℕ)
  · exact Finset.sum_congr rfl (fun i _ => rayBotFactor_natDegree N D hD i)
  · simp

lemma rayBotFactor_leadingCoeff (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (i : Fin (N + 1)) :
    (Polynomial.C (D i : ℚ) * Polynomial.X + 1).leadingCoeff = (D i : ℚ) := by
  rw [Polynomial.leadingCoeff, rayBotFactor_natDegree N D hD i]
  simp [Polynomial.coeff_add, Polynomial.coeff_one]

lemma rayBotPoly_leadingCoeff (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    (rayBotPoly N D).leadingCoeff = ∏ i, (D i : ℚ) := by
  rw [rayBotPoly, Polynomial.leadingCoeff_prod]
  exact Finset.prod_congr rfl (fun i _ => rayBotFactor_leadingCoeff N D hD i)

/-- Block A3c. `H(G; D) = (N+1)! ∏ D_i`: the ray Hilbert function of `⊥` is `∏ (t D_i + 1)`. -/
theorem rayDeg_bot {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    rayPoly N D ⊥ ≠ 0 ∧ rayDim N D ⊥ = N + 1 ∧
      rayDeg N D ⊥ = ((N + 1).factorial : ℚ) * ∏ i, (D i : ℚ) := by
  have hpoly : rayPoly N D (⊥ : Ideal (MR N)) = rayBotPoly N D :=
    rayPoly_eq (isRayPoly_bot N D)
  refine ⟨?_, ?_, ?_⟩
  · rw [hpoly]; exact rayBotPoly_ne_zero N D hD
  · rw [rayDim, hpoly]; exact rayBotPoly_natDegree N D hD
  · rw [rayDeg, hpoly, rayBotPoly_natDegree N D hD, rayBotPoly_leadingCoeff N D hD]

end Work.BW

end

/- SOURCE: Submission.Work.BW.chain_first_stable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `chain_first_stable`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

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
  the minimal primes through `G`". `chain_first_stable` supplies it.
-/

namespace Work.BW

/-- The zero ideal is multihomogeneous. -/
private lemma bwLocal598_multiHom_bot {N : ℕ} : MultiHom N (⊥ : Ideal (MR N)) := by
  intro p hp d
  rw [Submodule.mem_bot] at hp
  subst hp
  simp

/-- All generators of `chainIdeal` lie in the single piece `homPiece N (fsD D)`, so the chain
ideal is multihomogeneous. -/
private lemma bwLocal598_chainIdeal_multiHom_aux {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (A B : ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) : MultiHom N (chainIdeal w θ D P A B) := by
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    MvPolynomial.weightedGradedAlgebra ℂ (mdeg N)
  have hgen : ∀ x ∈ chainGen w θ D P A B,
      SetLike.IsHomogeneousElem (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) x := by
    rintro x ⟨s, t, hs, ht, rfl⟩
    exact ⟨fsD D, (transl_basic (ptTheta θ s) (gone N)).2.2.2.1 (fsD D) _
      ((derH_basic w).1 t (fsD D) (homog D P) ((derH_basic w).2.2.2 D P hdeg).1)⟩
  have hI : (chainIdeal w θ D P A B).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    Ideal.homogeneous_span (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) _ hgen
  intro p hp d
  exact (MvPolynomial.mem_iff_weightedHomogeneousComponent_mem ℂ (mdeg N) hI p).mp hp d

/-- A partial sum over `range (r-1)` is bounded by the partial sum over `range r`. -/
private lemma bwLocal598_sum_range_sub {u : ℕ → ℕ} {r : ℕ} :
    (∑ m ∈ Finset.range (r - 1), u m) ≤ ∑ m ∈ Finset.range r, u m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.sub_le r 1))
    (fun _ _ _ => Nat.zero_le _)

/-- `chainIdeal` is monotone in its two budgets. -/
private lemma bwLocal598_chainIdeal_mono_aux {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B ≤ B') :
    chainIdeal w θ D P A B ≤ chainIdeal w θ D P A' B' := by
  refine Ideal.span_le.mpr ?_
  rintro F ⟨s, t, hs, ht, rfl⟩
  exact Ideal.subset_span ⟨s, t, le_trans hs hA, le_trans ht hB, rfl⟩

/-- An ideal meeting `G` has nonzero ray Hilbert polynomial: the ray Hilbert function is `≥ 1`
at every `t` (`hsc_rayHilb_pos_of_meetsG`), while a ray Hilbert polynomial exists by
`hsc_isRayPoly_of_multiHom`. -/
private lemma bwLocal598_rayPoly_ne_zero_of_meetsG_aux {N : ℕ} (D : Fin (N + 1) →₀ ℕ)
    (hD : ∀ i, 1 ≤ D i) (I : Ideal (MR N)) (hI : MultiHom N I) (hG : MeetsG N I) :
    rayPoly N D I ≠ 0 := by
  obtain ⟨P, hP⟩ := hsc_isRayPoly_of_multiHom D hD I hI
  have hspec : IsRayPoly N D I (rayPoly N D I) := by
    rw [rayPoly, dif_pos (show ∃ q, IsRayPoly N D I q from ⟨P, hP⟩)]
    exact Classical.choose_spec _
  intro h0
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hspec
  have h1 : ((rayHilb N D I a : ℕ) : ℚ) = 0 := by
    rw [ha a le_rfl, h0]
    simp
  have h2 : (1 : ℚ) ≤ ((rayHilb N D I a : ℕ) : ℚ) := by
    exact_mod_cast hsc_rayHilb_pos_of_meetsG D I hG a
  linarith

/-- §5.1(b) (dimension pigeonhole). Put `I_r = chainIdeal` with budgets `∑_{m<r-1} Sq m`,
`∑_{m<r-1} Tq m`, and `d_r` = the largest `rayDim` of a minimal prime of `I_r` through `G`. The
hypothesis puts the neutral point in `Z(I_{N+2})`, so every `I_r` (`r ≤ N+2`) has such primes;
`d_1 ≤ N` (a nonzero `P^h` lies in each), `d_{r+1} ≤ d_r` (`rayDim_lt_of_lt`), so a first `r ≤ N+1`
with `d_r = d_{r+1}` exists and `d_r ≤ N + 1 − r`. A minimal prime of `I_{r+1}` through `G` of
dimension `d_{r+1}` contains a minimal prime of `I_r` through `G`, which must equal it.
Deps: `derH_basic`, `transl_basic`, `multiHom_assPrime`, `rayDim_lt_of_lt`, `rayDeg_bot`,
`rayPoly_ne_zero_of_meetsG`. Size 1–2k. -/
theorem chain_first_stable {N q : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ) (hP : P ≠ 0)
    (D : Fin (N + 1) → ℕ) (hD : ∀ i, 1 ≤ D i) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (hθ : ∀ i, θ i ≠ 0) (Sq Tq : ℕ → ℕ)
    (hvan : ∀ s, s ≤ ∑ m ∈ Finset.range (N + 1), Sq m → ∀ t : Fin q → ℕ,
      ∑ k, t k ≤ ∑ m ∈ Finset.range (N + 1), Tq m →
      MvPolynomial.eval (ptTheta θ s) (applyW w t P) = 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ N + 1 ∧ ∃ 𝔓 : Ideal (MR N), 𝔓.IsPrime ∧ MeetsG N 𝔓 ∧
      𝔓 ∈ (chainIdeal w θ D P (∑ m ∈ Finset.range (r - 1), Sq m)
        (∑ m ∈ Finset.range (r - 1), Tq m)).minimalPrimes ∧
      chainIdeal w θ D P (∑ m ∈ Finset.range r, Sq m) (∑ m ∈ Finset.range r, Tq m) ≤ 𝔓 ∧
      (∀ p ∈ (chainIdeal w θ D P (∑ m ∈ Finset.range (r - 1), Sq m)
          (∑ m ∈ Finset.range (r - 1), Tq m)).minimalPrimes,
        MeetsG N p → rayDim N (fsD D) p ≤ rayDim N (fsD D) 𝔓) ∧
      rayDim N (fsD D) 𝔓 + r ≤ N + 1 := by
  classical
  have hDf : ∀ i, 1 ≤ fsD D i := fun i => by simpa [fsD] using hD i
  let A : ℕ → ℕ := fun r => ∑ m ∈ Finset.range (r - 1), Sq m
  let B : ℕ → ℕ := fun r => ∑ m ∈ Finset.range (r - 1), Tq m
  let I : ℕ → Ideal (MR N) := fun r => chainIdeal w θ D P (A r) (B r)
  have hIm : ∀ r, I r ≤ I (r + 1) :=
    fun r => bwLocal598_chainIdeal_mono_aux w θ D P (bwLocal598_sum_range_sub) (bwLocal598_sum_range_sub)
  have hIh : ∀ r, MultiHom N (I r) :=
    fun r => bwLocal598_chainIdeal_multiHom_aux w θ D P (A r) (B r) hdeg
  have hOnG : OnG N (conePt N (gone N)) := by
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · simp [conePt]
    · simp [conePt]
    · simp [conePt, gone]
  have hbot : ∀ r, r ≤ N + 2 → I r ≤ ptIdeal N (conePt N (gone N)) :=
    fun r hr => chainIdeal_le_ptIdeal_gone P D hdeg w θ Sq Tq r hr hvan
  haveI hpt : (ptIdeal N (conePt N (gone N))).IsPrime := by
    rw [ptIdeal]; exact RingHom.ker_isPrime _
  have hMP : ∀ r, r ≤ N + 2 → ∃ p, p ∈ (I r).minimalPrimes ∧ MeetsG N p := by
    intro r hr
    obtain ⟨p, hpmin, hple⟩ := Ideal.exists_minimalPrimes_le (hbot r hr)
    exact ⟨p, hpmin, ⟨conePt N (gone N), hOnG, hple⟩⟩
  have hMH : ∀ r, ∀ p ∈ (I r).minimalPrimes, MultiHom N p :=
    fun r p hp => hsc_multiHom_minimalPrimes (hIh r) hp
  have hRP : ∀ r, ∀ p ∈ (I r).minimalPrimes, MeetsG N p → rayPoly N (fsD D) p ≠ 0 :=
    fun r p hp hG => bwLocal598_rayPoly_ne_zero_of_meetsG_aux (fsD D) hDf p (hMH r p hp) hG
  have hray_mono : ∀ p q : Ideal (MR N), p.IsPrime → q.IsPrime → p ≤ q → MultiHom N p →
      MultiHom N q → rayPoly N (fsD D) q ≠ 0 → rayDim N (fsD D) q ≤ rayDim N (fsD D) p := by
    intro p q hpp hqp hpq hpm hqm hq0
    rcases eq_or_lt_of_le hpq with h | h
    · rw [← h]
    · exact le_of_lt (rayDim_lt_of_lt (fsD D) hDf p q hpp hqp hpm hqm h hq0)
  let finMin : ℕ → Finset (Ideal (MR N)) := fun r =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) (I r)).toFinset
  have hfinMin : ∀ r p, p ∈ finMin r ↔ p ∈ (I r).minimalPrimes :=
    fun r p => Set.Finite.mem_toFinset (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) (I r))
  let fDD : Ideal (MR N) → ℕ := fun p => if MeetsG N p then rayDim N (fsD D) p else 0
  let DD : ℕ → ℕ := fun r => (finMin r).sup fDD
  have hDD_le : ∀ r p, p ∈ (I r).minimalPrimes → MeetsG N p → rayDim N (fsD D) p ≤ DD r := by
    intro r p hp hG
    have hmem : p ∈ finMin r := (hfinMin r p).mpr hp
    have hle := Finset.le_sup (s := finMin r) (f := fDD) hmem
    simp only [DD, fDD, if_pos hG] at hle
    exact hle
  have hDD_spec : ∀ r, r ≤ N + 2 → ∃ p, p ∈ (I r).minimalPrimes ∧ MeetsG N p ∧
      rayDim N (fsD D) p = DD r := by
    intro r hr
    obtain ⟨p0, hp0min, hp0G⟩ := hMP r hr
    have hne : (finMin r).Nonempty := ⟨p0, (hfinMin r p0).mpr hp0min⟩
    obtain ⟨p, hpmem, hpsup⟩ := Finset.exists_mem_eq_sup (finMin r) hne fDD
    have hpm : p ∈ (I r).minimalPrimes := (hfinMin r p).mp hpmem
    by_cases hG : MeetsG N p
    · refine ⟨p, hpm, hG, ?_⟩
      show rayDim N (fsD D) p = (finMin r).sup fDD
      rw [hpsup]
      simp [fDD, hG]
    · have hzero : DD r = 0 := by
        show (finMin r).sup fDD = 0
        rw [hpsup]
        simp [fDD, hG]
      refine ⟨p0, hp0min, hp0G, ?_⟩
      have hle := hDD_le r p0 hp0min hp0G
      omega
  have hDD_mono : ∀ r, r ≤ N + 1 → DD (r + 1) ≤ DD r := by
    intro r hr
    obtain ⟨q, hqmin, hqG, hqdim⟩ := hDD_spec (r + 1) (by omega)
    have hqprime : q.IsPrime := hqmin.isPrime
    haveI : q.IsPrime := hqprime
    have hpq_le : I r ≤ q := le_trans (hIm r) hqmin.le
    obtain ⟨p, hpmin, hpq⟩ := Ideal.exists_minimalPrimes_le hpq_le
    have hpprime : p.IsPrime := hpmin.isPrime
    have hpG : MeetsG N p := hsc_meetsG_mono hpq hqG
    have hle : rayDim N (fsD D) q ≤ rayDim N (fsD D) p :=
      hray_mono p q hpprime hqprime hpq (hMH r p hpmin) (hMH (r + 1) q hqmin)
        (hRP (r + 1) q hqmin hqG)
    have h2 : rayDim N (fsD D) p ≤ DD r := hDD_le r p hpmin hpG
    omega
  have hDD_one : DD 1 ≤ N := by
    obtain ⟨p, hpmin, hpG, hpdim⟩ := hDD_spec 1 (by omega)
    have hpprime : p.IsPrime := hpmin.isPrime
    have hp0 : rayPoly N (fsD D) p ≠ 0 := hRP 1 p hpmin hpG
    have hpne : p ≠ ⊥ := by
      have hpth : ptTheta θ 0 = gone N := by funext i; simp [ptTheta, gone]
      have hapH : applyH w (0 : Fin q → ℕ) (homog D P) = homog D P := by simp [applyH]
      have hgen : homog D P ∈ chainGen w θ D P (A 1) (B 1) := by
        refine ⟨0, 0, Nat.zero_le _, by simp, ?_⟩
        rw [hpth, hapH, hsc_transl_gone]
      have hne : homog D P ≠ 0 := ((derH_basic w).2.2.2 D P hdeg).2.1 hP
      intro hpbot
      have hmem := hpmin.le (Ideal.subset_span hgen)
      rw [hpbot, Submodule.mem_bot] at hmem
      exact hne hmem
    have hlt := rayDim_lt_of_lt (fsD D) hDf ⊥ p Ideal.isPrime_bot hpprime bwLocal598_multiHom_bot (hMH 1 p hpmin)
      (bot_lt_iff_ne_bot.mpr hpne) hp0
    have hbd : rayDim N (fsD D) ⊥ = N + 1 := (rayDeg_bot (fsD D) hDf).2.1
    rw [hbd] at hlt
    omega
  have hex : ∃ r, 1 ≤ r ∧ r ≤ N + 1 ∧ DD r = DD (r + 1) := by
    by_contra hcon
    push_neg at hcon
    have hdec : ∀ r, 1 ≤ r → r ≤ N + 1 → DD (r + 1) < DD r := by
      intro r h1 h2
      exact lt_of_le_of_ne (hDD_mono r h2) (Ne.symm (hcon r h1 h2))
    have hchain : ∀ k, k ≤ N + 1 → DD (k + 1) + k ≤ DD 1 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have ihk := ih (by omega)
        have hstep := hdec (k + 1) (by omega) (by omega)
        omega
    have hfin := hchain (N + 1) le_rfl
    omega
  let r0 : ℕ := Nat.find hex
  have hr0 : 1 ≤ r0 ∧ r0 ≤ N + 1 ∧ DD r0 = DD (r0 + 1) := Nat.find_spec hex
  have hr0min : ∀ j, 1 ≤ j → j ≤ N + 1 → DD j = DD (j + 1) → r0 ≤ j :=
    fun j h1 h2 h3 => Nat.find_min' hex ⟨h1, h2, h3⟩
  have hdec' : ∀ j, 1 ≤ j → j < r0 → DD (j + 1) < DD j := by
    intro j hj1 hjlt
    have hne : DD j ≠ DD (j + 1) := by
      intro heq
      have := hr0min j hj1 (by omega) heq
      omega
    exact lt_of_le_of_ne (hDD_mono j (by omega)) (Ne.symm hne)
  have hchain2 : ∀ k, k + 1 ≤ r0 → DD (k + 1) + k ≤ DD 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hstep := hdec' (k + 1) (by omega) (by omega)
      omega
  have hfin2 : DD r0 + r0 ≤ N + 1 := by
    have hc := hchain2 (r0 - 1) (by omega)
    rw [Nat.sub_add_cancel hr0.1] at hc
    have h1 := hDD_one
    omega
  obtain ⟨q, hqmin, hqG, hqdim⟩ := hDD_spec (r0 + 1) (by omega)
  have hqprime : q.IsPrime := hqmin.isPrime
  haveI : q.IsPrime := hqprime
  have hpq_le : I r0 ≤ q := le_trans (hIm r0) hqmin.le
  obtain ⟨p, hpmin, hpq⟩ := Ideal.exists_minimalPrimes_le hpq_le
  have hpprime : p.IsPrime := hpmin.isPrime
  have hpG : MeetsG N p := hsc_meetsG_mono hpq hqG
  have hdimle : rayDim N (fsD D) q ≤ rayDim N (fsD D) p :=
    hray_mono p q hpprime hqprime hpq (hMH r0 p hpmin) (hMH (r0 + 1) q hqmin)
      (hRP (r0 + 1) q hqmin hqG)
  have hpdim_le : rayDim N (fsD D) p ≤ DD r0 := hDD_le r0 p hpmin hpG
  have hpdim : rayDim N (fsD D) p = DD r0 := by
    refine le_antisymm hpdim_le ?_
    rw [hr0.2.2, ← hqdim]
    exact hdimle
  have hpqeq : p = q := by
    by_contra hne
    have hlt : p < q := lt_of_le_of_ne hpq hne
    have hcontra := rayDim_lt_of_lt (fsD D) hDf p q hpprime hqprime (hMH r0 p hpmin)
      (hMH (r0 + 1) q hqmin) hlt (hRP (r0 + 1) q hqmin hqG)
    rw [hpdim] at hcontra
    rw [hr0.2.2, ← hqdim] at hcontra
    exact absurd hcontra (lt_irrefl _)
  refine ⟨r0, hr0.1, hr0.2.1, p, hpprime, hpG, hpmin, ?_, ?_, ?_⟩
  · rw [hpqeq]; exact hqmin.le
  · intro p' hp' hp'G
    have := hDD_le r0 p' hp' hp'G
    rw [hpdim]
    exact this
  · rw [hpdim]; exact hfin2

end Work.BW

end

/- SOURCE: Submission.Work.BW.subgroup_rayDegAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary definitions for `Work.BW.subgroup_rayDeg` (block B4)

The closure of `G' = G_a^ε × ker 𝒵` in `(P¹)^{N+1}`, where `𝒵 ⊂ ℤ^N` is spanned by the rows
of an integer matrix `M` (`ρ` rows, `N` columns), has `Hilbert function along the ray `tD`
equal to `(t D₀ + 1)^ε` times the number of classes of the box `∏ᵢ [0, t D_{i+1}]` in
`ℤ^N / 𝒵`.  This file sets up the lattice, the box, the class count and the characters
`y ↦ ∏ᵢ yᵢ^{vᵢ}`, together with the basic monomials of the coordinate ring.
-/

namespace Work.BW

open MvPolynomial

/-- `𝒵`, the `ℤ`-lattice spanned by the rows of `M` inside `ℤ^N`
(vectors are the rows of `M`, seen as elements of `Fin N → ℤ`). -/
def rowLat (N ρ : ℕ) (M : Fin ρ → Fin N → ℤ) : Submodule ℤ (Fin N → ℤ) :=
  Submodule.span ℤ (Set.range M)

/-- The box `∏ᵢ [0, mᵢ]` as a finite set of lattice points of `ℤ^N`. -/
noncomputable def boxPts (N : ℕ) (m : Fin N → ℕ) : Finset (Fin N → ℤ) :=
  (Finset.univ.pi (fun i : Fin N => Finset.range (m i + 1))).image
    (fun b => fun i => ((b i (Finset.mem_univ i) : ℕ) : ℤ))

/-- Number of classes of the box `∏ᵢ [0, mᵢ]` modulo the lattice `𝒵 = rowLat M`. -/
noncomputable def boxClassCount (N ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m : Fin N → ℕ) : ℕ := by
  classical
  exact ((boxPts N m).image (fun b => (Submodule.Quotient.mk b : (Fin N → ℤ) ⧸ rowLat N ρ M))).card

/-- The class of a lattice point in `ℤ^N ⧸ 𝒵`. -/
noncomputable def clsOf (N ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (z : Fin N → ℤ) :
    (Fin N → ℤ) ⧸ rowLat N ρ M :=
  Submodule.Quotient.mk z

/-- The torus part of an exponent vector `b : Fin (N+1) → ℕ` (the exponents of the
`X_{i,1}`, `i ≥ 1`). -/
def torPart {N : ℕ} (b : Fin (N + 1) → ℕ) : Fin N → ℤ := fun i => (b i.succ : ℤ)

/-- The monomial character `χ^v(y) = ∏ᵢ yᵢ^{vᵢ}`. -/
noncomputable def charFun {N : ℕ} (v : Fin N → ℤ) (y : Fin N → ℂ) : ℂ :=
  ∏ i, y i ^ (v i)

/-- The monomial `∏ᵢ X_{i,1}^{bᵢ} X_{i,0}^{dᵢ - bᵢ}` of `(P¹)^{N+1}`, with `X_{i,1}`-exponents
`b`; it is multihomogeneous of multidegree `d` whenever `bᵢ ≤ dᵢ` for all `i`. -/
noncomputable def mono (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ) : MR N :=
  ∏ i : Fin (N + 1), MvPolynomial.X (i, 1) ^ (b i) * MvPolynomial.X (i, 0) ^ (d i - b i)

/-- The `X_{i,1}`-exponents `b` of the monomials of multidegree `d`: the box `∏ᵢ [0, dᵢ]`
(elements of `Fin (N+1) → ℕ`). -/
noncomputable def degBox (N : ℕ) (d : Fin (N + 1) →₀ ℕ) : Finset (Fin (N + 1) → ℕ) :=
  (Finset.univ.pi (fun i : Fin (N + 1) => Finset.range (d i + 1))).image
    (fun b => fun i => b i (Finset.mem_univ i))

/-- Number of fibers `(b 0, class of the torus part)` realized by the exponent box `degBox N d`. -/
noncomputable def fibImg (N ρ : ℕ) (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) : ℕ := by
  classical
  exact ((degBox N d).image (fun b => (b 0, clsOf N ρ M (torPart b)))).card

/-- Number of classes of the torus box realized by exponent vectors with `b 0 = 0`. -/
noncomputable def clsImg (N ρ : ℕ) (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) : ℕ := by
  classical
  exact (((degBox N d).filter (fun b => b 0 = 0)).image (fun b => clsOf N ρ M (torPart b))).card

/-- The ideal of the closure of `G' = G_a^ε × ker 𝒵` is multihomogeneous (it is generated by
multihomogeneous elements, so the weighted homogeneous components of any of its elements
again lie in it). -/
theorem multiHom_subIdeal (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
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



/-- The class count of a box is at least one (the box contains the origin). -/
lemma one_le_boxClassCount {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (m : Fin N → ℕ) :
    1 ≤ boxClassCount N ρ M m := by
  classical
  have hne : (boxPts N m).Nonempty := by
    refine ⟨fun i => ((0 : ℕ) : ℤ), ?_⟩
    rw [boxPts]
    refine Finset.mem_image.mpr ⟨fun i _ => (0 : ℕ), ?_, rfl⟩
    simp [Finset.mem_pi]
  have hpos : 0 < ((boxPts N m).image
      (fun b => (Submodule.Quotient.mk b : (Fin N → ℤ) ⧸ rowLat N ρ M))).card :=
    Finset.card_pos.mpr (hne.image _)
  rw [boxClassCount]
  exact hpos

end Work.BW

end

/- SOURCE: Submission.Work.BW.charPoly_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The monomial `∏ᵢ X_{(i.succ,1)}^{aᵢ} · X_{(i.succ,0)}^{bᵢ}` is weighted homogeneous for the
weight `w (j,c) = εⱼ` (the first coordinate of the index), of total weight
`∑ᵢ (aᵢ + bᵢ) • ε_{i.succ}`. -/
theorem charPoly_homPiece {N : ℕ} (a b : Fin N → ℕ) :
    (∏ i : Fin N, (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N + 1) × Fin 2)) ^ (a i)
        * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N + 1) × Fin 2)) ^ (b i)) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℂ
        (fun v : Fin (N + 1) × Fin 2 => Finsupp.single v.1 1)
        (∑ i : Fin N, (a i + b i) • (Finsupp.single i.succ 1 : Fin (N + 1) →₀ ℕ)) := by
  classical
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  apply MvPolynomial.IsWeightedHomogeneous.prod
  intro i _
  have h1 : MvPolynomial.IsWeightedHomogeneous
      (fun v : Fin (N + 1) × Fin 2 => Finsupp.single v.1 1)
      (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N + 1) × Fin 2) :
        MvPolynomial (Fin (N + 1) × Fin 2) ℂ)
      (Finsupp.single i.succ 1 : Fin (N + 1) →₀ ℕ) :=
    MvPolynomial.isWeightedHomogeneous_X ℂ _ _
  have h2 : MvPolynomial.IsWeightedHomogeneous
      (fun v : Fin (N + 1) × Fin 2 => Finsupp.single v.1 1)
      (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N + 1) × Fin 2) :
        MvPolynomial (Fin (N + 1) × Fin 2) ℂ)
      (Finsupp.single i.succ 1 : Fin (N + 1) →₀ ℕ) :=
    MvPolynomial.isWeightedHomogeneous_X ℂ _ _
  have hmul := (h1.pow (a i)).mul (h2.pow (b i))
  simpa [add_nsmul] using hmul

end Work.BW

end

/- SOURCE: Submission.Work.BW.charPoly_zpow_prod -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a nonzero complex number and an integer exponent, the power splits as the product of the
powers with the nonnegative part of the exponent and the inverse of the power with the
nonnegative part of the negated exponent.  Consequently the whole product over `i` splits too. -/
theorem charPoly_zpow_prod {N : ℕ} (z : Fin N → ℂ) (k : Fin N → ℤ) (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin N, z i ^ (k i)) =
      (∏ i : Fin N, z i ^ ((k i).toNat)) * (∏ i : Fin N, z i ^ ((-(k i)).toNat))⁻¹ := by
  have key : ∀ i, z i ^ (k i) = z i ^ ((k i).toNat) * (z i ^ ((-(k i)).toNat))⁻¹ := by
    intro i
    have hh : ((k i).toNat : ℤ) - ((-(k i)).toNat : ℤ) = k i := by
      have := Int.toNat_sub_toNat_neg (k i); linarith
    have h1 : z i ^ (k i) = z i ^ (((k i).toNat : ℤ) - ((-(k i)).toNat : ℤ)) := by rw [hh]
    rw [h1, zpow_sub₀ (hz i), div_eq_mul_inv]
    simp only [zpow_natCast]
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end Work.BW

end

/- SOURCE: Submission.Work.BW.charPoly_algebra -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For an integer `k`, the natural absolute value splits as the sum of the nonnegative
part of `k` and the nonnegative part of `-k`. -/
private lemma bwLocal602_natAbs_eq_toNat_add_toNat_neg (k : ℤ) : k.natAbs = k.toNat + (-k).toNat := by
  have h1 : ((k.natAbs : ℤ) = (k.toNat : ℤ) + ((-k).toNat : ℤ)) := by
    rcases lt_or_ge 0 k with hk | hk
    · rw [Int.natAbs_of_nonneg (le_of_lt hk), Int.toNat_of_nonneg (le_of_lt hk),
        Int.toNat_of_nonpos (by omega)]
      ring
    · rw [Int.ofNat_natAbs_of_nonpos hk, Int.toNat_of_nonpos hk,
        Int.toNat_of_nonneg (by omega)]
      ring
  exact_mod_cast h1

/-
Key algebraic identity underlying the characterization of the characteristic polynomial.

Writing `A = ∏ i, z i ^ (k i).toNat`, `B = ∏ i, z i ^ (-(k i)).toNat`,
`C = ∏ i, z i ^ (k i).natAbs` and `D = ∏ i, z i ^ (k i)` (integer powers), the two per-index
identities `k.natAbs = k.toNat + (-k).toNat` and `k = k.toNat - (-k).toNat` give `C = A * B`
and `D = A / B` (using `z i ≠ 0`), whence `C * (D - 1) = A * B * (A / B - 1) = A * (A - B)`.
-/
theorem charPoly_algebra {N : ℕ} (z : Fin N → ℂ) (k : Fin N → ℤ) (hz : ∀ i, z i ≠ 0) :
    (∏ i : Fin N, z i ^ ((k i).toNat)) *
        ((∏ i : Fin N, z i ^ ((k i).toNat)) - (∏ i : Fin N, z i ^ ((-(k i)).toNat)))
      = (∏ i : Fin N, z i ^ ((k i).natAbs)) *
        ((∏ i : Fin N, z i ^ (k i)) - 1) := by
  have hnat : ∀ i : Fin N, (k i).natAbs = (k i).toNat + (-(k i)).toNat :=
    fun i => bwLocal602_natAbs_eq_toNat_add_toNat_neg (k i)
  -- `C = A * B`
  have hC : (∏ i : Fin N, z i ^ ((k i).natAbs)) =
      (∏ i : Fin N, z i ^ ((k i).toNat)) * (∏ i : Fin N, z i ^ ((-(k i)).toNat)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [hnat i, pow_add])
  -- `D = A / B`
  have hD : (∏ i : Fin N, z i ^ (k i)) =
      (∏ i : Fin N, z i ^ ((k i).toNat)) / (∏ i : Fin N, z i ^ ((-(k i)).toNat)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k i)]
    rw [zpow_sub₀ (hz i), zpow_natCast, zpow_natCast]
  have hB : (∏ i : Fin N, z i ^ ((-(k i)).toNat)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact pow_ne_zero _ (hz i)
  rw [hC, hD]
  field_simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.charPoly_spec -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-! # Existence of Philippon's characteristic polynomial class

For every row `j` of an integral matrix `M` we produce an element `F` of the ideal
`subIdeal N ρ ε M` (the multihomogeneous ideal of the closure of `G' = G_a^ε × ker 𝒵`) whose
value at the cone point `conePt N y` of an affine point `y ∈ G` is exactly

`(∏ᵢ yᵢ^{|M_{ji}|}) · ((∏ᵢ yᵢ^{M_{ji}}) − 1)`.

Writing `pᵢ = (M_{ji}).toNat` and `qᵢ = (−M_{ji}).toNat` momentarily, the two monomials

`U = ∏ᵢ X_{(i+1,1)}^{pᵢ} X_{(i+1,0)}^{qᵢ}`,  `V = ∏ᵢ X_{(i+1,1)}^{qᵢ} X_{(i+1,0)}^{pᵢ}`

are multihomogeneous of the same multidegree `∑ᵢ (pᵢ+qᵢ) e_{i+1}`, and

`U − V` vanishes at `conePt N y` for every `y ∈ G'` (there `∏ᵢ yᵢ^{M_{ji}} = 1`, i.e.
`∏ᵢ yᵢ^{pᵢ} = ∏ᵢ yᵢ^{qᵢ}`).  Hence `G := U − V ∈ subIdeal N ρ ε M`, and since `subIdeal` is
an ideal, also `F := (∏ᵢ X_{(i+1,1)}^{pᵢ}) · G ∈ subIdeal N ρ ε M`.  Its value at `conePt N y` is

`(∏ᵢ yᵢ^{pᵢ}) · ((∏ᵢ yᵢ^{pᵢ}) − (∏ᵢ yᵢ^{qᵢ}))`,

which (for `yᵢ ≠ 0`) is the asserted expression, by `charPoly_algebra`. -/

theorem charPoly_spec {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (j : Fin ρ) :
    ∃ F : MR N, F ∈ subIdeal N ρ ε M ∧ ∀ y : Fin (N + 1) → ℂ, InG y →
      MvPolynomial.eval (conePt N y) F =
        (∏ i : Fin N, (y i.succ) ^ ((M j i).natAbs)) *
          ((∏ i : Fin N, (y i.succ) ^ (M j i)) - 1) := by
  -- `U` and `V`: the two monomials whose difference vanishes on `G'`.
  set U : MR N := ∏ i : Fin N,
      (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat)
      * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((-(M j i)).toNat) with hU
  set V : MR N := ∏ i : Fin N,
      (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((-(M j i)).toNat)
      * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat) with hV
  -- `P1 = ∏ᵢ X_{(i+1,1)}^{pᵢ}`, the multiplier that turns `U - V` into the wanted value.
  set P1 : MR N := ∏ i : Fin N,
      (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat) with hP1
  set d : Fin (N+1) →₀ ℕ :=
      ∑ i : Fin N, ((M j i).toNat + (-(M j i)).toNat) • (Finsupp.single i.succ 1 : Fin (N+1) →₀ ℕ)
    with hd
  set G : MR N := U - V with hG
  -- Multihomogeneity of a monomial `∏ᵢ X_{(i+1,1)}^{aᵢ} X_{(i+1,0)}^{bᵢ}`.
  have key : ∀ (a b : Fin N → ℕ),
      (∏ i : Fin N, (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ (a i)
        * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ (b i)) ∈
      homPiece N (∑ i : Fin N, (a i + b i) • (Finsupp.single i.succ 1 : Fin (N+1) →₀ ℕ)) := by
    intro a b
    exact (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ
      (fun v : Fin (N+1) × Fin 2 => Finsupp.single v.1 1) _ _).mpr (charPoly_homPiece a b)
  have hUdeg : U ∈ homPiece N d := by
    rw [hU, hd]
    exact key (fun i => (M j i).toNat) (fun i => (-(M j i)).toNat)
  have hVdeg : V ∈ homPiece N d := by
    rw [hV, hd]
    have h := key (fun i => (-(M j i)).toNat) (fun i => (M j i).toNat)
    rw [show (∑ i : Fin N, ((-(M j i)).toNat + (M j i).toNat) •
              (Finsupp.single i.succ 1 : Fin (N+1) →₀ ℕ))
          = (∑ i : Fin N, ((M j i).toNat + (-(M j i)).toNat) •
              (Finsupp.single i.succ 1 : Fin (N+1) →₀ ℕ)) from
          Finset.sum_congr rfl (fun i _ => congrArg
            (fun t : ℕ => t • (Finsupp.single i.succ 1 : Fin (N+1) →₀ ℕ))
            (add_comm ((M j i).toNat) ((-(M j i)).toNat)).symm)] at h
    exact h
  have hGdeg : G ∈ homPiece N d := by
    rw [hG]; exact Submodule.sub_mem _ hUdeg hVdeg
  -- `U - V` vanishes at the cone point of every point of `G'`.
  have hGvan : ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) G = 0 := by
    intro y hy
    have hz : ∀ i : Fin N, y i.succ ≠ 0 := hy.2.1
    have h1 : (∏ i : Fin N, y i.succ ^ ((M j i).toNat))
        * (∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat))⁻¹ = 1 := by
      rw [← charPoly_zpow_prod (fun i => y i.succ) (fun i => M j i) hz]
      exact hy.2.2 j
    have hB : (∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hz i))
    have hpq : (∏ i : Fin N, y i.succ ^ ((M j i).toNat))
        = (∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat)) := by
      have h2 : (∏ i : Fin N, y i.succ ^ ((M j i).toNat))
            * (∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat))⁻¹
            * (∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat))
          = 1 * (∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat)) := by
        rw [h1]
      rwa [mul_assoc, inv_mul_cancel₀ hB, mul_one, one_mul] at h2
    rw [hG, hU, hV, map_sub]
    rw [show MvPolynomial.eval (conePt N y) (∏ i : Fin N,
          (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat)
          * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((-(M j i)).toNat))
        = ∏ i : Fin N, y i.succ ^ ((M j i).toNat) from by simp [conePt]]
    rw [show MvPolynomial.eval (conePt N y) (∏ i : Fin N,
          (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((-(M j i)).toNat)
          * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat))
        = ∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat) from by simp [conePt]]
    rw [hpq, sub_self]
  have hGmem : G ∈ subIdeal N ρ ε M :=
    Ideal.subset_span (show G ∈ {F : MR N | (∃ d, F ∈ homPiece N d) ∧
        ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) F = 0} from ⟨⟨d, hGdeg⟩, hGvan⟩)
  refine ⟨P1 * G, ?_, ?_⟩
  · exact Ideal.mul_mem_left _ _ hGmem
  · intro y hy
    rw [hP1, hG, hU, hV, map_mul, map_sub]
    rw [show MvPolynomial.eval (conePt N y) (∏ i : Fin N,
          (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat))
        = ∏ i : Fin N, y i.succ ^ ((M j i).toNat) from by simp [conePt]]
    rw [show MvPolynomial.eval (conePt N y) (∏ i : Fin N,
          (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat)
          * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((-(M j i)).toNat))
        = ∏ i : Fin N, y i.succ ^ ((M j i).toNat) from by simp [conePt]]
    rw [show MvPolynomial.eval (conePt N y) (∏ i : Fin N,
          (MvPolynomial.X ((i.succ, (1 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((-(M j i)).toNat)
          * (MvPolynomial.X ((i.succ, (0 : Fin 2)) : Fin (N+1) × Fin 2)) ^ ((M j i).toNat))
        = ∏ i : Fin N, y i.succ ^ ((-(M j i)).toNat) from by simp [conePt]]
    exact charPoly_algebra (fun i => y i.succ) (fun i => M j i) hy

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_scale_of_isWeightedHomogeneous -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Scaling of a weighted homogeneous polynomial under `X_v ↦ λ_{v.1} * x_v`

The multidegree weighting `mdeg N` assigns weight `e_i` to both variables of the `i`-th
factor of `(P¹)^{N+1}`, so that the weight of an exponent vector `dd` is its `i`-th
partial degree `∑_j dd (i,j)` in the monomial `∏_v X_v ^ (dd v)`.

Consequently, substituting `x_v ↦ λ_{v.1} * x_v` into a polynomial that is weighted
homogeneous of multidegree `d` multiplies its value by `∏_i λ_i ^ (d i)`.
-/

namespace Work.BW

open MvPolynomial

/-- The multidegree of `dd` at `i` is the sum of its multiplicities in the `i`-th factor. -/
private lemma bwLocal604_mapDomain_fst_apply {N : ℕ} (d : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    (d.mapDomain Prod.fst) i = ∑ j : Fin 2, d (i, j) := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_subset (Finset.subset_univ d.support)]
  · rw [Fintype.sum_prod_type]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  · intro x _ hx; rw [Finsupp.notMem_support_iff.mp hx]; simp

/-- The `mdeg N`-weight of an exponent vector is the pushforward of its multiplicities
along the first projection. -/
private lemma bwLocal604_weight_mdeg_eq_mapDomain {N : ℕ} (d : Fin (N + 1) × Fin 2 →₀ ℕ) :
    Finsupp.weight (mdeg N) d = d.mapDomain Prod.fst := by
  ext i
  rw [Finsupp.weight_eq_sum]
  simp only [mdeg, Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sum,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ d.support)]
  intro x _ hx; rw [Finsupp.notMem_support_iff.mp hx]; simp

/-- The product `∏_i λ_i ^ (D i)` can be computed over the support of `D`. -/
private lemma bwLocal604_finsupp_prod_pow_eq_prod {N : ℕ} (lam : Fin (N + 1) → ℂ) (D : Fin (N + 1) →₀ ℕ) :
    D.prod (fun i e => lam i ^ e) = ∏ i : Fin (N + 1), lam i ^ (D i) := by
  rw [Finsupp.prod]
  exact Finset.prod_subset (Finset.subset_univ D.support)
    (fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx, pow_zero])

/-- Evaluating a weighted homogeneous polynomial at the scaled point `λ · x`
multiplies its value by the weight `∏_i λ_i ^ (d i)`. -/
theorem eval_scale_of_isWeightedHomogeneous {N : ℕ} {G : MR N} {d : Fin (N + 1) →₀ ℕ}
    (hG : MvPolynomial.IsWeightedHomogeneous (mdeg N) G d) (lam : Fin (N + 1) → ℂ)
    (x : Fin (N + 1) × Fin 2 → ℂ) :
    MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => lam v.1 * x v) G =
      (∏ i : Fin (N + 1), lam i ^ (d i)) * MvPolynomial.eval x G := by
  rw [MvPolynomial.as_sum G, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun dd hdd => ?_
  have hwt : Finsupp.weight (mdeg N) dd = d := hG (Finsupp.mem_support_iff.mp hdd)
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hD : dd.mapDomain Prod.fst = d := (bwLocal604_weight_mdeg_eq_mapDomain dd).symm.trans hwt
  have h3 : dd.prod (fun v e => (lam v.1 * x v) ^ e)
      = (∏ i : Fin (N + 1), lam i ^ (d i)) * dd.prod (fun v e => x v ^ e) := by
    have h1 : dd.prod (fun v e => (lam v.1 * x v) ^ e)
        = dd.prod (fun v e => (lam v.1) ^ e * (x v) ^ e) :=
      Finsupp.prod_congr (fun v _ => by rw [mul_pow])
    rw [h1, Finsupp.prod_mul]
    congr 1
    rw [← hD, ← bwLocal604_finsupp_prod_pow_eq_prod lam (dd.mapDomain Prod.fst)]
    exact (Finsupp.prod_mapDomain_index (fun i => pow_zero (lam i))
      (fun i a b => pow_add (lam i) a b)).symm
  rw [h3]; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.primLen_bot -/
section


namespace Work.BW

/-- The multiplicity of the zero ideal at its (only) minimal prime `⊥` is `1`: the localization of
`R = ℂ[X]` at `⊥` is the fraction field of `R` (a domain), so `(R/⊥)_⊥ = R_⊥` is a one-dimensional
module over a division ring, whose `Module.length` is `1`. -/
theorem primLen_bot (N : ℕ) :
    ((primLen (⊥ : Ideal (MR N)) (⊥ : Ideal (MR N))).toNat : ℚ) = 1 := by
  -- `⊥` is prime in the domain `MR N = ℂ[X_{ij}]`.
  have hpr : (⊥ : Ideal (MR N)).IsPrime := inferInstance
  rw [primLen, dif_pos hpr]
  -- The image of `⊥` under the structure map into the localization at `⊥` is again `⊥`.
  rw [Ideal.map_bot]
  -- `A ⧸ ⊥ ≃ₗ[A] A` and `Module.length` is invariant under linear equivalences.
  rw [(Submodule.quotEquivOfEqBot
    (⊥ : Ideal (Localization.AtPrime (⊥ : Ideal (MR N)))) rfl).length_eq]
  -- Localizing a domain at `⊥` yields its fraction field, which is a field.
  have hFR : IsFractionRing (MR N) (Localization.AtPrime (⊥ : Ideal (MR N))) := by
    simpa [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal (MR N)).primeCompl)
  letI : Field (Localization.AtPrime (⊥ : Ideal (MR N))) := IsFractionRing.toField (MR N)
  -- A division ring is one-dimensional over itself, so its `Module.length` is `1`.
  have hlen : Module.length (Localization.AtPrime (⊥ : Ideal (MR N)))
      (Localization.AtPrime (⊥ : Ideal (MR N))) = 1 := by
    rw [Module.length_eq_finrank, Module.finrank_self]
    norm_num
  rw [hlen]
  norm_num

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.Basic -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Ray Hilbert function: foundational API

This file develops the elementary API of the multigraded pieces `homPiece N d` of
`MR N = ℂ[X_{ij} : i ∈ Fin (N+1), j ∈ Fin 2]` and of the ray Hilbert function
`rayHilb N D I t = dim_ℂ (R/I)_{tD}`.
-/

namespace Work.BW

open MvPolynomial

noncomputable section

variable {N : ℕ}

/-! ## The multigraded pieces -/

lemma rb_weight_mdeg_apply (e : Fin (N + 1) × Fin 2 →₀ ℕ) (j : Fin (N + 1)) :
    Finsupp.weight (mdeg N) e j = e (j, 0) + e (j, 1) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  simp only [mdeg, Finset.sum_apply', Fin.sum_univ_two]
  simp [Finsupp.smul_apply, Finsupp.single_apply, Finset.sum_ite_eq', mul_add,
    Finset.sum_add_distrib]

lemma rb_weight_mdeg_eq_iff (e : Fin (N + 1) × Fin 2 →₀ ℕ) (d : Fin (N + 1) →₀ ℕ) :
    Finsupp.weight (mdeg N) e = d ↔ ∀ j, e (j, 0) + e (j, 1) = d j := by
  constructor
  · intro h j; rw [← rb_weight_mdeg_apply e j, h]
  · intro h; ext j; rw [rb_weight_mdeg_apply, h]

lemma rb_mem_homPiece_iff (d : Fin (N + 1) →₀ ℕ) (p : MR N) :
    p ∈ homPiece N d ↔ IsWeightedHomogeneous (mdeg N) p d :=
  MvPolynomial.mem_weightedHomogeneousSubmodule ℂ (mdeg N) d p

/-- The exponent vector with `(i,0) ↦ a i` and `(i,1) ↦ d i - a i`. -/
def rb_expOf (d : Fin (N + 1) →₀ ℕ) (a : (i : Fin (N + 1)) → Fin (d i + 1)) :
    Fin (N + 1) × Fin 2 →₀ ℕ :=
  ∑ i, Finsupp.single (i, 0) (a i : ℕ) + ∑ i, Finsupp.single (i, 1) (d i - a i)

lemma rb_sum_single_same (c : Fin (N + 1) → ℕ) (j : Fin (N + 1)) (w : Fin 2) :
    (∑ i, Finsupp.single (i, w) (c i)) (j, w) = c j := by
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

lemma rb_sum_single_ne (c : Fin (N + 1) → ℕ) (j : Fin (N + 1)) {v w : Fin 2} (h : v ≠ w) :
    (∑ i, Finsupp.single (i, v) (c i)) (j, w) = 0 := by
  simp [Finsupp.single_apply, Finset.sum_ite_eq', Prod.ext_iff, h]

lemma rb_expOf_apply_zero (d : Fin (N + 1) →₀ ℕ)
    (a : (i : Fin (N + 1)) → Fin (d i + 1)) (j : Fin (N + 1)) :
    rb_expOf d a (j, 0) = a j := by
  rw [rb_expOf, Finsupp.add_apply, rb_sum_single_same]
  rw [rb_sum_single_ne (c := fun i => d i - a i) j (by decide : (1 : Fin 2) ≠ 0), add_zero]

lemma rb_expOf_apply_one (d : Fin (N + 1) →₀ ℕ)
    (a : (i : Fin (N + 1)) → Fin (d i + 1)) (j : Fin (N + 1)) :
    rb_expOf d a (j, 1) = d j - a j := by
  rw [rb_expOf, Finsupp.add_apply]
  rw [rb_sum_single_ne (c := fun i => (a i : ℕ)) j (by decide : (0 : Fin 2) ≠ 1), zero_add]
  rw [rb_sum_single_same]

lemma rb_weight_expOf (d : Fin (N + 1) →₀ ℕ) (a : (i : Fin (N + 1)) → Fin (d i + 1)) :
    Finsupp.weight (mdeg N) (rb_expOf d a) = d := by
  rw [rb_weight_mdeg_eq_iff]
  intro j
  rw [rb_expOf_apply_zero, rb_expOf_apply_one]
  omega

lemma expOf_injective (d : Fin (N + 1) →₀ ℕ) :
    Function.Injective (fun a : (i : Fin (N + 1)) → Fin (d i + 1) => rb_expOf d a) := by
  intro a a' h
  funext j
  apply Fin.ext
  have h' := congr_arg (fun e => e (j, 0)) h
  simpa [rb_expOf_apply_zero] using h'

lemma expOf_surjective (d : Fin (N + 1) →₀ ℕ) (e : Fin (N + 1) × Fin 2 →₀ ℕ)
    (he : Finsupp.weight (mdeg N) e = d) : ∃ a, rb_expOf d a = e := by
  refine ⟨fun j => Fin.mk (e (j, 0)) (by
    have h : e (j, 0) + e (j, 1) = d j := by rw [← rb_weight_mdeg_apply e j, he]
    omega), ?_⟩
  apply Finsupp.ext
  intro v
  obtain ⟨j, c⟩ := v
  fin_cases c
  · show (rb_expOf d (fun j => Fin.mk (e (j, 0)) (by
      have h : e (j, 0) + e (j, 1) = d j := by rw [← rb_weight_mdeg_apply e j, he]
      omega))) (j, 0) = e (j, 0)
    simp [rb_expOf_apply_zero]
  · have h : e (j, 0) + e (j, 1) = d j := by rw [← rb_weight_mdeg_apply e j, he]
    show (rb_expOf d (fun j => Fin.mk (e (j, 0)) (by
      have h : e (j, 0) + e (j, 1) = d j := by rw [← rb_weight_mdeg_apply e j, he]
      omega))) (j, 1) = e (j, 1)
    rw [rb_expOf_apply_one]
    simp only [Fin.val_mk]
    omega

/-- Bijection between tuples `a i ≤ d i` and exponent vectors of weight `d`. -/
def rb_mdegEquiv (d : Fin (N + 1) →₀ ℕ) :
    ((i : Fin (N + 1)) → Fin (d i + 1)) ≃
      {e : Fin (N + 1) × Fin 2 →₀ ℕ | Finsupp.weight (mdeg N) e = d} :=
  Equiv.ofBijective
    (fun a => (⟨rb_expOf d a, rb_weight_expOf d a⟩ :
      {e : Fin (N + 1) × Fin 2 →₀ ℕ | Finsupp.weight (mdeg N) e = d}))
    ⟨fun a a' h => expOf_injective d (congrArg Subtype.val h), fun e => by
      obtain ⟨a, ha⟩ := expOf_surjective d e.1 e.2
      exact ⟨a, Subtype.ext ha⟩⟩

instance rbInstFintypeWeightSet (d : Fin (N + 1) →₀ ℕ) :
    Fintype {e : Fin (N + 1) × Fin 2 →₀ ℕ | Finsupp.weight (mdeg N) e = d} :=
  Fintype.ofEquiv _ (rb_mdegEquiv d)

lemma rb_homPiece_eq_restrictSupport (d : Fin (N + 1) →₀ ℕ) :
    homPiece N d =
      MvPolynomial.restrictSupport ℂ {e : Fin (N + 1) × Fin 2 →₀ ℕ |
        Finsupp.weight (mdeg N) e = d} := by
  rw [homPiece, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    MvPolynomial.restrictSupport]

/-- The multihomogeneous piece of multidegree `d` is finite dimensional, of dimension
`∏ᵢ (dᵢ + 1)`. -/
theorem rb_finrank_homPiece (d : Fin (N + 1) →₀ ℕ) :
    Module.finrank ℂ (homPiece N d) = ∏ i, (d i + 1) := by
  rw [rb_homPiece_eq_restrictSupport,
    Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ
      {e : Fin (N + 1) × Fin 2 →₀ ℕ | Finsupp.weight (mdeg N) e = d})]
  rw [← Fintype.card_congr (rb_mdegEquiv d), Fintype.card_pi]
  simp

instance rbInstModuleFiniteHomPiece (d : Fin (N + 1) →₀ ℕ) : Module.Finite ℂ (homPiece N d) := by
  rw [rb_homPiece_eq_restrictSupport]
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ _)

lemma rb_finrank_homPiece_smul (D : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    Module.finrank ℂ (homPiece N (t • D)) = ∏ i, (t * D i + 1) := by
  rw [rb_finrank_homPiece]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Finsupp.smul_apply]

/-! ## The ray Hilbert function -/

lemma rb_rayHilb_bot (D : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    rayHilb N D ⊥ t = ∏ i, (t * D i + 1) := by
  have h1 : (⊥ : Ideal (MR N)).restrictScalars ℂ = ⊥ := rfl
  rw [rayHilb, h1, Submodule.comap_bot, Submodule.ker_subtype]
  have h2 := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℂ (homPiece N (t • D)))
  rw [finrank_bot, add_zero] at h2
  rw [h2, rb_finrank_homPiece_smul]

/-- The ray Hilbert function is antitone in the ideal. -/
lemma rb_rayHilb_le_rayHilb {D : Fin (N + 1) →₀ ℕ} {I J : Ideal (MR N)} (h : I ≤ J) (t : ℕ) :
    rayHilb N D J t ≤ rayHilb N D I t := by
  have hsub : Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ) ≤
      Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ) := by
    intro x hx
    simp only [Submodule.mem_comap] at hx ⊢
    exact h hx
  have h1 := Submodule.finrank_quotient_add_finrank
    (N := Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ))
  have h2 := Submodule.finrank_quotient_add_finrank
    (N := Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ))
  have h3 : Module.finrank ℂ ↥(Submodule.comap (homPiece N (t • D)).subtype
      (I.restrictScalars ℂ)) ≤
      Module.finrank ℂ ↥(Submodule.comap (homPiece N (t • D)).subtype
        (J.restrictScalars ℂ)) := Submodule.finrank_mono hsub
  rw [rayHilb, rayHilb]
  omega

/-! ## `IsRayPoly`, `rayPoly` -/

theorem IsRayPoly.rb_unique {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)} {q q' : Polynomial ℚ}
    (h : IsRayPoly N D I q) (h' : IsRayPoly N D I q') : q = q' := by
  rw [IsRayPoly] at h h'
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 h'
  have hsub : Set.Ici (max a b) ⊆ {t : ℕ | q.eval (t : ℚ) = q'.eval (t : ℚ)} := by
    intro t ht
    simp only [Set.mem_ofPred_eq]
    rw [← ha t (le_trans (le_max_left a b) ht), ← hb t (le_trans (le_max_right a b) ht)]
  have hinj : Set.InjOn (fun t : ℕ => (t : ℚ)) (Set.Ici (max a b)) :=
    fun s _ t _ h => Nat.cast_injective h
  have himg := Set.Infinite.image hinj (Set.Ici_infinite (max a b))
  refine Polynomial.eq_of_infinite_eval_eq q q' (Set.Infinite.mono ?_ himg)
  rintro x ⟨t, ht, rfl⟩
  exact hsub ht

theorem rb_rayPoly_spec {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)}
    (h : ∃ q, IsRayPoly N D I q) : IsRayPoly N D I (rayPoly N D I) := by
  rw [rayPoly, dif_pos h]
  exact Classical.choose_spec h

theorem rb_rayPoly_eq_iff {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)} (h : ∃ q, IsRayPoly N D I q)
    {q : Polynomial ℚ} : rayPoly N D I = q ↔ IsRayPoly N D I q := by
  constructor
  · intro he; rw [← he]; exact rb_rayPoly_spec h
  · intro hq; exact IsRayPoly.rb_unique (rb_rayPoly_spec h) hq

theorem rb_rayPoly_ne_zero_iff {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)} :
    rayPoly N D I ≠ 0 ↔ ∃ q : Polynomial ℚ, IsRayPoly N D I q ∧ q ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    have hc' : ∀ q : Polynomial ℚ, IsRayPoly N D I q → q = 0 := by
      intro q hq
      by_contra hq0
      exact hc ⟨q, hq, hq0⟩
    rw [rayPoly] at h
    split at h
    · next hh => exact h (hc' _ (Classical.choose_spec hh))
    · next hh => exact h rfl
  · rintro ⟨q, hq, hq0⟩ h
    exact hq0 (IsRayPoly.rb_unique hq ((rb_rayPoly_eq_iff ⟨q, hq⟩).1 h))

/-! ## `⊥`: the ray polynomial is `∏ᵢ (t Dᵢ + 1)` -/

/-- The polynomial `t ↦ ∏ᵢ (t Dᵢ + 1)`. -/
noncomputable def rb_botPoly (N : ℕ) (D : Fin (N + 1) →₀ ℕ) : Polynomial ℚ :=
  ∏ i, (Polynomial.C (D i : ℚ) * Polynomial.X + 1)

lemma rb_botPoly_eval (D : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    (rb_botPoly N D).eval (t : ℚ) = ((∏ i, (t * D i + 1) : ℕ) : ℚ) := by
  rw [rb_botPoly, Polynomial.eval_prod]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

theorem rb_isRayPoly_bot (D : Fin (N + 1) →₀ ℕ) : IsRayPoly N D ⊥ (rb_botPoly N D) := by
  rw [IsRayPoly]
  refine Filter.Eventually.of_forall fun t => ?_
  rw [rb_rayHilb_bot, rb_botPoly_eval]

lemma rb_natDegree_C_mul_X_add_one (a : ℚ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
    have h1 : n ≠ 1 := by omega
    have h0 : n ≠ 0 := by omega
    simp [h1, h0]
  · apply Polynomial.le_natDegree_of_ne_zero (n := 1)
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
    simp [ha]

lemma rb_leadingCoeff_C_mul_X_add_one (a : ℚ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + 1 : Polynomial ℚ).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, rb_natDegree_C_mul_X_add_one a ha]
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
  simp [ha]

lemma rb_C_mul_X_add_one_ne_zero (a : ℚ) :
    (Polynomial.C a * Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
  intro h
  have := congr_arg (fun p : Polynomial ℚ => p.coeff 0) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one,
    Polynomial.coeff_zero] at this
  simp at this

lemma rb_natDegree_botPoly (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    (rb_botPoly N D).natDegree = N + 1 := by
  rw [rb_botPoly, Polynomial.natDegree_prod _ _ (fun i _ => rb_C_mul_X_add_one_ne_zero _)]
  rw [Finset.sum_congr rfl (fun i _ => rb_natDegree_C_mul_X_add_one _ (by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hD i))))]
  simp

lemma rb_leadingCoeff_botPoly (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    (rb_botPoly N D).leadingCoeff = ∏ i, (D i : ℚ) := by
  rw [rb_botPoly, Polynomial.leadingCoeff_prod]
  exact Finset.prod_congr rfl fun i _ => rb_leadingCoeff_C_mul_X_add_one _ (by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hD i)))

lemma rb_botPoly_ne_zero (D : Fin (N + 1) →₀ ℕ) : rb_botPoly N D ≠ 0 := by
  rw [rb_botPoly]
  exact Finset.prod_ne_zero_iff.2 fun i _ => rb_C_mul_X_add_one_ne_zero _

/-- **A3c**: `H(G; D) = (N+1)! ∏ Dᵢ`. -/
theorem rb_rayDeg_bot (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) :
    rayPoly N D ⊥ ≠ 0 ∧ rayDim N D ⊥ = N + 1 ∧
      rayDeg N D ⊥ = ((N + 1).factorial : ℚ) * ∏ i, (D i : ℚ) := by
  have hq := rb_isRayPoly_bot (N := N) D
  have hpoly : rayPoly N D ⊥ = rb_botPoly N D := (rb_rayPoly_eq_iff ⟨_, hq⟩).2 hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hpoly]; exact rb_botPoly_ne_zero D
  · rw [rayDim, hpoly, rb_natDegree_botPoly D hD]
  · rw [rayDeg, hpoly, rb_natDegree_botPoly D hD, rb_leadingCoeff_botPoly D hD]

/-- A polynomial that is non-negative at all large natural numbers has non-negative leading
coefficient. -/
lemma rb_leadingCoeff_nonneg_of_eventually {q : Polynomial ℚ}
    (h : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ q.eval (t : ℚ)) : 0 ≤ q.leadingCoeff := by
  by_contra hc
  rw [not_le] at hc
  rcases eq_or_ne q 0 with rfl | hq
  · simp at hc
  have hdeg : 0 ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq
  rcases eq_or_lt_of_le hdeg with h0 | hpos
  · have hcoeff : q.coeff 0 = q.leadingCoeff := by
      rw [Polynomial.leadingCoeff]
      congr 1
      exact (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0.symm)).symm
    have hqC : q = Polynomial.C q.leadingCoeff :=
      (Polynomial.eq_C_of_degree_le_zero (le_of_eq h0.symm)).trans
        (congrArg Polynomial.C hcoeff)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    have := hN N le_rfl
    rw [hqC, Polynomial.eval_C] at this
    linarith
  · have htend : Filter.Tendsto (fun t : ℚ => q.eval t) Filter.atTop Filter.atBot :=
      q.tendsto_atBot_of_leadingCoeff_nonpos hpos (le_of_lt hc)
    have hevN : ∀ᶠ t : ℕ in Filter.atTop, q.eval (t : ℚ) < 0 :=
      (htend.comp tendsto_natCast_atTop_atTop) (Filter.eventually_lt_atBot 0)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hevN
    have h1 := hN (max N M) (le_max_left _ _)
    have h2 := hM (max N M) (le_max_right _ _)
    linarith

/-! ## Monotonicity of `rayDim` -/

/-- If two polynomials are non-negative at all large natural numbers and one dominates the other
there, then its degree is at most the other's. -/
lemma rb_natDegree_le_of_eventually_le {p q : Polynomial ℚ}
    (hp : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ p.eval (t : ℚ))
    (h : ∀ᶠ t : ℕ in Filter.atTop, p.eval (t : ℚ) ≤ q.eval (t : ℚ)) :
    p.natDegree ≤ q.natDegree := by
  by_contra hc
  rw [not_le] at hc
  have hp_ne : p ≠ 0 := by
    rintro rfl
    simp at hc
  have hpdeg : 0 < p.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    exact lt_of_le_of_lt (Nat.zero_le _) hc
  have hlc : 0 < p.leadingCoeff := by
    have h1 : 0 ≤ p.leadingCoeff := rb_leadingCoeff_nonneg_of_eventually hp
    have h2 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hqp : q.degree < p.degree := by
    calc q.degree ≤ ((q.natDegree : ℕ) : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ < ((p.natDegree : ℕ) : WithBot ℕ) := by exact_mod_cast hc
      _ = p.degree := (Polynomial.degree_eq_natDegree hp_ne).symm
  have hsub : (p - q).leadingCoeff = p.leadingCoeff :=
    Polynomial.leadingCoeff_sub_of_degree_lt hqp
  have hsubdeg : 0 < (p - q).degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hqp]
    exact hpdeg
  have htend : Filter.Tendsto (fun t : ℚ => (p - q).eval t) Filter.atTop Filter.atTop :=
    (p - q).tendsto_atTop_of_leadingCoeff_nonneg hsubdeg (le_of_lt (by rw [hsub]; exact hlc))
  have hev : ∀ᶠ t : ℕ in Filter.atTop, 0 < (p - q).eval (t : ℚ) :=
    (htend.comp tendsto_natCast_atTop_atTop) (Filter.eventually_gt_atTop 0)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 h
  have h1 := hT (max T S) (le_max_left _ _)
  have h2 := hS (max T S) (le_max_right _ _)
  rw [Polynomial.eval_sub] at h1
  linarith

/-- `rayDim` is antitone in the ideal: a larger multihomogeneous ideal (with ray polynomials) has
no larger ray dimension. -/
theorem rb_rayDim_anti {D : Fin (N + 1) →₀ ℕ} {I J : Ideal (MR N)} (hIJ : I ≤ J)
    (hI : ∃ q, IsRayPoly N D I q) (hJ : ∃ q, IsRayPoly N D J q) :
    rayDim N D J ≤ rayDim N D I := by
  refine rb_natDegree_le_of_eventually_le ?_ ?_
  · filter_upwards [rb_rayPoly_spec hJ] with t ht
    rw [← ht]; positivity
  · filter_upwards [rb_rayPoly_spec hI, rb_rayPoly_spec hJ] with t ht1 ht2
    rw [← ht1, ← ht2]
    exact_mod_cast rb_rayHilb_le_rayHilb hIJ t


end

end Work.BW

end

/- SOURCE: Submission.Work.BW.GradedHilbDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Multigraded Hilbert functions along a ray: definitions

We set up the multigrading of the coordinate ring `MR N = ℂ[X_{i,j}]` of `(P¹)^{N+1}` by the
group `Fin (N+1) →₀ ℤ` (variable `(i,j)` has weight `e_i`), the notion of a compatible grading of
an `MR N`-module, and the "binomial kernel" function `kFun` which describes the Hilbert function
of a graded module (the `X^u`-coefficient of `P · ∏(1-X_i)^{-β_i}`).
-/

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-! ### The multigrading -/

/-- The weight of the variable `(i,j)`: the `i`-th basis vector of `Fin (N+1) →₀ ℤ`. -/
noncomputable def wZ (N : ℕ) : Fin (N + 1) × Fin 2 → (Fin (N + 1) →₀ ℤ) :=
  fun v => Finsupp.single v.1 1

/-- The graded piece of `MR N` of multidegree `u`. -/
noncomputable def pieceZ (N : ℕ) (u : Fin (N + 1) →₀ ℤ) : Submodule ℂ (MR N) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ (wZ N) u

theorem mem_pieceZ (N : ℕ) (u : Fin (N + 1) →₀ ℤ) (p : MR N) :
    p ∈ pieceZ N u ↔ p.IsWeightedHomogeneous (wZ N) u := Iff.rfl

/-- Cast a multidegree in `ℕ^{N+1}` to one in `ℤ^{N+1}`. -/
noncomputable def castF {N : ℕ} (D : Fin (N + 1) →₀ ℕ) : Fin (N + 1) →₀ ℤ :=
  D.mapRange Nat.cast (by simp)

@[simp]
theorem castF_apply {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (i : Fin (N + 1)) :
    castF D i = (D i : ℤ) := rfl

theorem castF_smul {N : ℕ} (t : ℕ) (D : Fin (N + 1) →₀ ℕ) :
    castF (t • D) = t • castF D := by
  ext i; simp [castF_apply]

/-- Dimension of the graded piece of a quotient by a multihomogeneous ideal. -/
noncomputable def hilbIdeal (N : ℕ) (J : Ideal (MR N)) (u : Fin (N + 1) →₀ ℤ) : ℕ :=
  Module.finrank ℂ ((pieceZ N u) ⧸
    Submodule.comap (pieceZ N u).subtype (J.restrictScalars ℂ))

/-! ### Gradings of modules -/

/-- A `ℤ^{N+1}`-grading of a module over `MR N`, compatible with the grading of the ring. -/
structure IsGrading (N : ℕ) {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M) : Prop where
  /-- the pieces form a direct sum decomposition -/
  isInternal : DirectSum.IsInternal piece
  /-- multiplication by a variable shifts the grading -/
  smul_mem : ∀ (v : Fin (N + 1) × Fin 2) (u : Fin (N + 1) →₀ ℤ) {m : M},
    m ∈ piece u → (MvPolynomial.X v : MR N) • m ∈ piece (u + wZ N v)
  /-- all pieces of negative multidegree vanish -/
  eq_bot_of_neg : ∀ u : Fin (N + 1) →₀ ℤ, (∃ i, u i < 0) → piece u = ⊥

/-! ### The binomial kernel -/

/-- `cbeta β k` = coefficient of `X^k` in `(1-X)^{-β}`, i.e. `binom (k+β-1) (β-1)` for `k ≥ 0`,
and `0` for `k < 0`. -/
noncomputable def cbeta (β : ℕ) (k : ℤ) : ℚ :=
  if k < 0 then 0
  else if β = 0 then (if k = 0 then 1 else 0)
  else (Nat.choose (k.toNat + β - 1) (β - 1) : ℚ)

theorem cbeta_of_neg {β : ℕ} {k : ℤ} (hk : k < 0) : cbeta β k = 0 := by
  rw [cbeta]; exact if_pos hk

/-- `cbeta β k` for `β > 0` and `k ≥ 0`. -/
theorem cbeta_pos {β : ℕ} (hβ : 0 < β) {k : ℤ} (hk : 0 ≤ k) :
    cbeta β k = (Nat.choose (k.toNat + β - 1) (β - 1) : ℚ) := by
  rw [cbeta, if_neg (not_lt.mpr hk), if_neg (ne_of_gt hβ)]

/-- `cbeta 0 k = 0` for `k ≠ 0`. -/
theorem cbeta_zero_of_ne_zero {k : ℤ} (hk : k ≠ 0) : cbeta 0 k = 0 := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact cbeta_of_neg h
  · rw [cbeta, if_neg (not_lt.mpr (le_of_lt h)), if_pos rfl, if_neg (ne_of_gt h)]

theorem cbeta_zero_zero : cbeta 0 0 = 1 := by
  rw [cbeta, if_neg (by norm_num : ¬ ((0:ℤ) < 0)), if_pos rfl, if_pos rfl]

/-- The binomial identity behind the Hilbert–Serre recursion. -/
theorem cbeta_sub_cbeta {β : ℕ} (hβ : 1 ≤ β) (k : ℤ) :
    cbeta β k - cbeta β (k - 1) = cbeta (β - 1) k := by
  by_cases hk : k ≤ 0
  · rcases lt_or_eq_of_le hk with h | h
    · rw [cbeta_of_neg h, cbeta_of_neg (by omega : k - 1 < 0), cbeta_of_neg h, sub_zero]
    · subst h
      rw [cbeta_of_neg (by norm_num : (0:ℤ) - 1 < 0), sub_zero]
      rcases eq_or_lt_of_le hβ with h1 | h2
      · subst h1; rw [cbeta_zero_zero, cbeta_pos (by norm_num) (le_refl (0:ℤ))]; norm_num
      · rw [cbeta_pos (by omega) (le_refl (0:ℤ)), cbeta_pos (by omega) (le_refl (0:ℤ))]
        simp
  · push_neg at hk
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have hk1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have hk2 : ((j : ℤ) + 1 - 1).toNat = j := by omega
    rcases eq_or_lt_of_le hβ with h1 | h2
    · subst h1
      rw [cbeta_pos (by norm_num : (0:ℕ) < 1) (by omega : (0:ℤ) ≤ (j:ℤ) + 1),
        cbeta_pos (by norm_num : (0:ℕ) < 1) (by omega : (0:ℤ) ≤ (j:ℤ) + 1 - 1),
        cbeta_zero_of_ne_zero (by omega : (j : ℤ) + 1 ≠ 0), hk1, hk2]
      simp
    · have hb2 : 2 ≤ β := by omega
      rw [cbeta_pos (by omega) (by omega : (0:ℤ) ≤ (j:ℤ) + 1),
        cbeta_pos (by omega) (by omega : (0:ℤ) ≤ (j:ℤ) + 1 - 1),
        cbeta_pos (by omega) (by omega : (0:ℤ) ≤ (j:ℤ) + 1), hk1, hk2]
      have e1 : j + 1 + β - 1 = j + β := by omega
      have e3 : j + 1 + (β - 1) - 1 = j + β - 1 := by omega
      have e4 : j + β - 1 + 1 = j + β := by omega
      have hb : β - 2 + 1 = β - 1 := by omega
      have hb2' : β - 1 - 1 = β - 2 := by omega
      rw [e1, e3, hb2', ← e4, ← hb, Nat.choose_succ_succ]
      push_cast
      ring

/-! ### `kFun` -/

/-- The "kernel" function attached to a finitely supported `P` and a multiplicity vector `β`:
the coefficient of `X^u` in `P(X) · ∏_i (1-X_i)^{-β_i}`, i.e. the (truncated) polynomial
function `u ↦ ∑_v P_v ∏_i binom(u_i - v_i + β_i - 1, β_i - 1)`. -/
noncomputable def kFun (N : ℕ) (β : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℚ) (u : Fin (N + 1) →₀ ℤ) : ℚ :=
  ∑ v ∈ P.support, P.coeff v * ∏ i, cbeta (β i) (u i - (v i : ℤ))

/-- The defining sum, over any finset containing the support. -/
theorem kFun_congr_support (N : ℕ) (β : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℚ)
    (u : Fin (N + 1) →₀ ℤ) {s : Finset (Fin (N + 1) →₀ ℕ)} (hs : P.support ⊆ s) :
    kFun N β P u = ∑ v ∈ s, P.coeff v * ∏ i, cbeta (β i) (u i - (v i : ℤ)) := by
  rw [kFun]
  have h := Finset.sum_subset (f := fun v => P.coeff v * ∏ i, cbeta (β i) (u i - (v i : ℤ))) hs
    (fun v _ hv => by rw [MvPolynomial.notMem_support_iff.mp hv, zero_mul])
  exact h

theorem kFun_zero (N : ℕ) (β : Fin (N + 1) → ℕ) (u : Fin (N + 1) →₀ ℤ) :
    kFun N β 0 u = 0 := by
  simp [kFun]

theorem kFun_add (N : ℕ) (β : Fin (N + 1) → ℕ) (P Q : MvPolynomial (Fin (N + 1)) ℚ)
    (u : Fin (N + 1) →₀ ℤ) : kFun N β (P + Q) u = kFun N β P u + kFun N β Q u := by
  classical
  have hPQ : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [kFun_congr_support N β (P + Q) u hPQ]
  have step1 : ∀ v ∈ P.support ∪ Q.support,
      (P + Q).coeff v * ∏ i, cbeta (β i) (u i - (v i : ℤ)) =
      P.coeff v * ∏ i, cbeta (β i) (u i - (v i : ℤ)) +
      Q.coeff v * ∏ i, cbeta (β i) (u i - (v i : ℤ)) := by
    intro v _
    rw [MvPolynomial.coeff_add, add_mul]
  rw [Finset.sum_congr rfl step1, Finset.sum_add_distrib]
  congr 1
  · rw [kFun_congr_support N β P u Finset.subset_union_left]
  · rw [kFun_congr_support N β Q u Finset.subset_union_right]

theorem kFun_neg (N : ℕ) (β : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℚ)
    (u : Fin (N + 1) →₀ ℤ) : kFun N β (-P) u = -kFun N β P u := by
  have h := kFun_add N β (-P) P u
  rw [neg_add_cancel, kFun_zero] at h
  linarith [h]

theorem kFun_sub (N : ℕ) (β : Fin (N + 1) → ℕ) (P Q : MvPolynomial (Fin (N + 1)) ℚ)
    (u : Fin (N + 1) →₀ ℤ) : kFun N β (P - Q) u = kFun N β P u - kFun N β Q u := by
  rw [sub_eq_add_neg, kFun_add, kFun_neg]
  ring

/-- If some coordinate of `u` is negative then `kFun β P u = 0`. -/
theorem kFun_eq_zero_of_neg (N : ℕ) (β : Fin (N + 1) → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℚ) (u : Fin (N + 1) →₀ ℤ) (i : Fin (N + 1))
    (hi : u i < 0) : kFun N β P u = 0 := by
  rw [kFun]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hz : cbeta (β i) (u i - (v i : ℤ)) = 0 := by
    apply cbeta_of_neg
    have : (0:ℤ) ≤ (v i : ℤ) := Int.natCast_nonneg _
    omega
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

/-- The recursion identity of the Hilbert–Serre argument: subtracting `e_i` from the argument and
subtracting one from `β i` agree. -/
theorem kFun_diff (N : ℕ) (β : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℚ)
    (u : Fin (N + 1) →₀ ℤ) (i : Fin (N + 1)) (hβ : 1 ≤ β i) :
    kFun N β P (u - Finsupp.single i 1) =
      kFun N β P u - kFun N (Function.update β i (β i - 1)) P u := by
  classical
  simp only [kFun]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsub_i : (u - Finsupp.single i (1 : ℤ)) i = u i - 1 := by
    rw [Finsupp.sub_apply, Finsupp.single_eq_same]
  have hsub_j : ∀ j ≠ i, (u - Finsupp.single i (1 : ℤ)) j = u j := by
    intro j hj
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hj, sub_zero]
  have hupd_i : Function.update β i (β i - 1) i = β i - 1 := Function.update_self _ _ _
  have hupd_j : ∀ j ≠ i, Function.update β i (β i - 1) j = β j :=
    fun j hj => Function.update_of_ne hj _ _
  rw [← Finset.prod_erase_mul Finset.univ
        (fun j => cbeta (β j) ((u - Finsupp.single i (1 : ℤ)) j - (v j : ℤ)))
        (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ
        (fun j => cbeta (β j) (u j - (v j : ℤ))) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ
        (fun j => cbeta (Function.update β i (β i - 1) j) (u j - (v j : ℤ)))
        (Finset.mem_univ i)]
  have hA : (∏ j ∈ Finset.univ.erase i,
        cbeta (β j) ((u - Finsupp.single i (1 : ℤ)) j - (v j : ℤ)))
      = ∏ j ∈ Finset.univ.erase i, cbeta (β j) (u j - (v j : ℤ)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hsub_j j (Finset.mem_erase.mp hj).1]
  have hA' : (∏ j ∈ Finset.univ.erase i,
        cbeta (Function.update β i (β i - 1) j) (u j - (v j : ℤ)))
      = ∏ j ∈ Finset.univ.erase i, cbeta (β j) (u j - (v j : ℤ)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hupd_j j (Finset.mem_erase.mp hj).1]
  rw [hA, hA', hsub_i, hupd_i]
  rw [← mul_sub]
  congr 1
  rw [← mul_sub]
  congr 1
  have harg : u i - 1 - (v i : ℤ) = u i - (v i : ℤ) - 1 := by ring
  rw [harg, ← cbeta_sub_cbeta hβ (u i - (v i : ℤ))]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.BWGradedBase -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Base lemmas for the multigraded Hilbert-function machinery

This file collects the elementary facts about the multigrading of `MR N = ℂ[X_{i,j}]` by
`Fin (N+1) →₀ ℤ` (variable `(i,j)` has weight `e_i`) that the graded prime-series argument needs:

* the weight/component dictionary between the `ℤ`-grading `wZ` and the `ℕ`-grading `mdeg`;
* the notion `MultiHomZ` of a *homogeneous* ideal for the `ℤ`-grading, equivalent to `MultiHom`;
* multiplication with a homogeneous element, and how it interacts with the graded pieces
  (`comp_mul_of_mem`), which is the technical heart of the colon computation;
* the fact that the graded pieces are finite dimensional, so that `hilbIdeal` is a `finrank`.
-/

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-! ## `castF` and weights -/

theorem castF_add (a b : Fin (N + 1) →₀ ℕ) : castF (a + b) = castF a + castF b := by
  ext i; simp [castF_apply]

theorem castF_zero : castF (0 : Fin (N + 1) →₀ ℕ) = 0 := by
  ext i; simp [castF_apply]

theorem castF_injective : Function.Injective (castF (N := N)) := by
  intro a b h
  ext i
  have := congrArg (fun f : Fin (N + 1) →₀ ℤ => f i) h
  simp only [castF_apply] at this
  exact_mod_cast this

theorem castF_mdeg (v : Fin (N + 1) × Fin 2) : castF (mdeg N v) = wZ N v := by
  simp [mdeg, wZ, castF, Finsupp.mapRange_single]

/-- The weight of a monomial for the `ℤ`-grading is the `castF` of its weight for the
`ℕ`-grading. -/
theorem weight_wZ (c : (Fin (N + 1) × Fin 2) →₀ ℕ) :
    Finsupp.weight (wZ N) c = castF (Finsupp.weight (mdeg N) c) := by
  induction c using Finsupp.induction with
  | zero => simp [castF_zero]
  | single_add a b f _ _ ih =>
    rw [map_add (Finsupp.weight (wZ N)), map_add (Finsupp.weight (mdeg N)), castF_add, ih,
      Finsupp.weight_single, Finsupp.weight_single, castF_smul, castF_mdeg]

/-- The `ℕ`-graded and `ℤ`-graded pieces of the polynomial ring agree. -/
theorem homPiece_eq_pieceZ (d : Fin (N + 1) →₀ ℕ) : homPiece N d = pieceZ N (castF d) := by
  ext p
  rw [homPiece, pieceZ, mem_weightedHomogeneousSubmodule, mem_weightedHomogeneousSubmodule]
  constructor
  · intro h c hc
    rw [weight_wZ, h hc]
  · intro h c hc
    exact castF_injective ((weight_wZ c).symm.trans (h hc))

/-- The weighted homogeneous component for the `ℕ`-grading `d` is the component for the
`ℤ`-grading `castF d`. -/
theorem comp_castF (d : Fin (N + 1) →₀ ℕ) (p : MR N) :
    weightedHomogeneousComponent (mdeg N) d p =
      weightedHomogeneousComponent (wZ N) (castF d) p := by
  rw [weightedHomogeneousComponent_apply, weightedHomogeneousComponent_apply]
  refine Finset.sum_congr ?_ (fun c _ => rfl)
  ext c
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun h => by rw [weight_wZ, h], fun h => castF_injective ((weight_wZ c).symm.trans h)⟩

/-- A component of a polynomial in a degree that is not in the image of `castF` vanishes. -/
theorem comp_eq_zero_of_not_mem_range {u : Fin (N + 1) →₀ ℤ}
    (h : ∀ d : Fin (N + 1) →₀ ℕ, castF d ≠ u) (p : MR N) :
    weightedHomogeneousComponent (wZ N) u p = 0 := by
  rw [weightedHomogeneousComponent_apply]
  have hempty : p.support.filter (fun c => Finsupp.weight (wZ N) c = u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c _ hc
    exact h (Finsupp.weight (mdeg N) c) ((weight_wZ c).symm.trans hc)
  rw [hempty, Finset.sum_empty]

/-- The multigraded piece of degree `u` vanishes unless `u` is an `ℕ`-multidegree. -/
theorem pieceZ_eq_bot_of_not_mem_range {u : Fin (N + 1) →₀ ℤ}
    (h : ∀ d : Fin (N + 1) →₀ ℕ, castF d ≠ u) : pieceZ N u = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_pieceZ] at hp
  ext m
  by_contra hm
  exact h (Finsupp.weight (mdeg N) m) ((weight_wZ m).symm.trans (hp hm))

/-! ## Homogeneous ideals for the `ℤ`-grading -/

/-- An ideal is *multihomogeneous* for the `ℤ`-grading, i.e. closed under taking
`ℤ`-homogeneous components. -/
def MultiHomZ (N : ℕ) (J : Ideal (MR N)) : Prop :=
  ∀ p ∈ J, ∀ u : Fin (N + 1) →₀ ℤ, weightedHomogeneousComponent (wZ N) u p ∈ J

/-- The colon of an ideal by a principal ideal. -/
noncomputable abbrev colonSpan (J : Ideal (MR N)) (x : MR N) : Ideal (MR N) :=
  Submodule.colon J ↑(Ideal.span {x})

theorem mem_colonSpan {J : Ideal (MR N)} {x a : MR N} :
    a ∈ colonSpan J x ↔ a * x ∈ J :=
  Ideal.mem_colon_span_singleton

theorem multiHom_iff_multiHomZ (J : Ideal (MR N)) : MultiHom N J ↔ MultiHomZ N J := by
  constructor
  · intro hM p hp u
    by_cases h : ∃ d : Fin (N + 1) →₀ ℕ, castF d = u
    · obtain ⟨d, rfl⟩ := h
      rw [← comp_castF d p]
      exact hM p hp d
    · push_neg at h
      rw [comp_eq_zero_of_not_mem_range h]
      exact J.zero_mem
  · intro hZ p hp d
    rw [comp_castF d p]
    exact hZ p hp (castF d)

/-! ## Multiplying by a homogeneous element -/

/-- The product of homogeneous elements is homogeneous of the sum of the degrees. -/
theorem pieceZ_mul (u v : Fin (N + 1) →₀ ℤ) :
    pieceZ N u * pieceZ N v ≤ pieceZ N (u + v) :=
  weightedHomogeneousSubmodule_mul (wZ N) u v

/-- **Key computation.** Multiplication by an element homogeneous of degree `u₀` shifts the
`u`-component by `u₀`. -/
theorem comp_mul_of_mem {u₀ : Fin (N + 1) →₀ ℤ} {x : MR N} (hx : x ∈ pieceZ N u₀)
    (a : MR N) (u : Fin (N + 1) →₀ ℤ) :
    weightedHomogeneousComponent (wZ N) u (x * a) =
      x * weightedHomogeneousComponent (wZ N) (u - u₀) a := by
  classical
  have hfin : Function.HasFiniteSupport fun e => weightedHomogeneousComponent (wZ N) e a :=
    weightedHomogeneousComponent_finsupp (w := wZ N) a
  have key : weightedHomogeneousComponent (wZ N) u
        (x * ∑ᶠ m, weightedHomogeneousComponent (wZ N) m a) =
      ∑ᶠ m, weightedHomogeneousComponent (wZ N) u
        (x * weightedHomogeneousComponent (wZ N) m a) := by
    have := map_finsum ((weightedHomogeneousComponent (wZ N) u).comp (LinearMap.mulLeft ℂ x)) hfin
    simpa [LinearMap.comp_apply, LinearMap.mulLeft_apply] using this
  conv_lhs => rw [← sum_weightedHomogeneousComponent (wZ N) a]
  rw [key, finsum_eq_single _ (u - u₀)]
  · have hmem : x * weightedHomogeneousComponent (wZ N) (u - u₀) a ∈ pieceZ N (u₀ + (u - u₀)) :=
      pieceZ_mul u₀ (u - u₀)
        (Submodule.mul_mem_mul hx (weightedHomogeneousComponent_mem (wZ N) a (u - u₀)))
    rw [show u₀ + (u - u₀) = u from by abel] at hmem
    rw [weightedHomogeneousComponent_of_mem hmem]
    simp
  · intro e he
    have hmem : x * weightedHomogeneousComponent (wZ N) e a ∈ pieceZ N (u₀ + e) :=
      pieceZ_mul u₀ e (Submodule.mul_mem_mul hx (weightedHomogeneousComponent_mem (wZ N) a e))
    rw [weightedHomogeneousComponent_of_mem hmem, if_neg]
    intro hh
    exact he (by rw [hh]; abel)

/-! ## Closure of `MultiHomZ` -/

theorem MultiHomZ.sup {J J' : Ideal (MR N)} (hJ : MultiHomZ N J) (hJ' : MultiHomZ N J') :
    MultiHomZ N (J ⊔ J') := by
  intro p hp u
  obtain ⟨j, hj, j', hj', rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add]
  exact (J ⊔ J').add_mem (Submodule.mem_sup_left (hJ j hj u))
    (Submodule.mem_sup_right (hJ' j' hj' u))

theorem MultiHomZ.span_singleton {x : MR N} {u : Fin (N + 1) →₀ ℤ} (hx : x ∈ pieceZ N u) :
    MultiHomZ N (Ideal.span {x}) := by
  intro p hp v
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  rw [mul_comm a x, comp_mul_of_mem hx a v]
  exact Ideal.mem_span_singleton'.mpr ⟨_, by rw [mul_comm]⟩

/-- The colon `(J : x)` of a homogeneous ideal by a homogeneous element is homogeneous. -/
theorem MultiHomZ.colon {J : Ideal (MR N)} (hJ : MultiHomZ N J) {x : MR N}
    {u : Fin (N + 1) →₀ ℤ} (hx : x ∈ pieceZ N u) :
    MultiHomZ N (colonSpan J x) := by
  intro p hp v
  rw [mem_colonSpan] at hp ⊢
  have h := hJ (p * x) hp (v + u)
  rw [mul_comm p x, comp_mul_of_mem hx p (v + u),
    show v + u - u = v from by abel, mul_comm] at h
  exact h

/-- `J` is contained in its colon by `x`. -/
theorem le_colonSpan (J : Ideal (MR N)) (x : MR N) : J ≤ colonSpan J x := by
  intro a ha
  rw [mem_colonSpan]
  exact J.mul_mem_right x ha

/-! ## Finite dimensionality of the graded pieces -/

/-- `∑ᵢ (mdeg N v)ᵢ = 1`: the `ℕ`-weight of a variable is a unit vector. -/
theorem sum_mdeg (v : Fin (N + 1) × Fin 2) : ∑ i, mdeg N v i = 1 := by
  simp [mdeg]

/-- The total degree of a monomial of `ℕ`-multidegree `d` is the sum of the entries of `d`. -/
theorem weight_one_eq_sum_mdeg (m : (Fin (N + 1) × Fin 2) →₀ ℕ) :
    Finsupp.weight (fun _ : Fin (N + 1) × Fin 2 => (1 : ℕ)) m =
      ∑ i, Finsupp.weight (mdeg N) m i := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add (Finsupp.weight (fun _ : Fin (N + 1) × Fin 2 => (1 : ℕ))),
      map_add (Finsupp.weight (mdeg N)), ih, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finset.sum_add_distrib, smul_eq_mul]
    rw [← Finset.mul_sum, sum_mdeg a]

/-- The monomials of a given `ℕ`-multidegree span a finitely generated piece. -/
theorem homPiece_fg (d : Fin (N + 1) →₀ ℕ) : (homPiece N d).FG := by
  have hfin : {m : (Fin (N + 1) × Fin 2) →₀ ℕ | Finsupp.weight (mdeg N) m = d}.Finite :=
    (Finsupp.finite_of_nat_weight_eq (fun _ : Fin (N + 1) × Fin 2 => (1 : ℕ))
      (by intro x; simp) (∑ i, d i)).subset (by
        intro m hm
        simp only [Set.mem_setOf_eq] at hm ⊢
        rw [weight_one_eq_sum_mdeg, hm])
  rw [homPiece, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single]
  exact Submodule.fg_span (hfin.image _)

/-- The multigraded pieces of the polynomial ring are finite dimensional. -/
theorem finite_pieceZ (u : Fin (N + 1) →₀ ℤ) : Module.Finite ℂ ↥(pieceZ N u) := by
  by_cases h : ∃ d : Fin (N + 1) →₀ ℕ, castF d = u
  · obtain ⟨d, rfl⟩ := h
    rw [← homPiece_eq_pieceZ d]
    exact Module.Finite.of_fg (homPiece_fg d)
  · rw [pieceZ_eq_bot_of_not_mem_range fun d hd => h ⟨d, hd⟩]
    infer_instance

/-! ## Lengths of localizations -/

/-- Length of `R/J` localized at the prime `q`, i.e. of `S ⧸ J·S` over `S = R_q`. -/
noncomputable def locLenAt {R : Type*} [CommRing R] (q : Ideal R) (hq : q.IsPrime)
    (J : Ideal R) : ℕ∞ :=
  letI := hq
  Module.length (Localization.AtPrime q)
    (Localization.AtPrime q ⧸ J.map (algebraMap R (Localization.AtPrime q)))

theorem primLen_eq_locLenAt {R : Type*} [CommRing R] (I p : Ideal R) (hp : p.IsPrime) :
    primLen I p = locLenAt p hp I := by
  rw [primLen, dif_pos hp]
  rfl

/-- The Hilbert function of the top ideal is zero. -/
theorem hilbIdeal_top (u : Fin (N + 1) →₀ ℤ) : hilbIdeal N ⊤ u = 0 := by
  rw [hilbIdeal]
  have h : Submodule.comap (pieceZ N u).subtype
      ((⊤ : Ideal (MR N)).restrictScalars ℂ) = ⊤ := by simp
  rw [h]
  exact Module.finrank_zero_of_subsingleton

theorem locLenAt_eq_zero_of_not_le {R : Type*} [CommRing R] (q : Ideal R) (hq : q.IsPrime)
    (J : Ideal R) (h : ¬ J ≤ q) : locLenAt q hq J = 0 := by
  letI := hq
  obtain ⟨a, haJ, haq⟩ := Set.not_subset.mp h
  have hunit : IsUnit (algebraMap R (Localization.AtPrime q) a) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q a).mpr haq
  have htop : J.map (algebraMap R (Localization.AtPrime q)) = ⊤ :=
    (J.map (algebraMap R (Localization.AtPrime q))).eq_top_of_isUnit_mem
      (Ideal.mem_map_of_mem _ haJ) hunit
  rw [show locLenAt q hq J = Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ J.map (algebraMap R (Localization.AtPrime q))) from rfl, htop]
  exact Module.length_eq_zero

theorem locLenAt_self {R : Type*} [CommRing R] (q : Ideal R) (hq : q.IsPrime) :
    locLenAt q hq q = 1 := by
  letI := hq
  haveI := IsLocalization.AtPrime.isLocalRing (Localization.AtPrime q) q
  have hmax : q.map (algebraMap R (Localization.AtPrime q))
      = IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)
  rw [show locLenAt q hq q = Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ q.map (algebraMap R (Localization.AtPrime q))) from rfl, hmax,
    Module.length_eq_one_iff]
  exact isSimpleModule_iff_quot_maximal.mpr
    ⟨IsLocalRing.maximalIdeal _, IsLocalRing.maximalIdeal.isMaximal _,
      ⟨LinearEquiv.refl _ _⟩⟩

theorem sum_ite_eq_card {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c] :
    (∑ i, (if c i then (1 : ℕ∞) else 0)) = ((Finset.univ.filter c).card : ℕ∞) := by
  have h : (∑ i : ι, (if c i then (1 : ℕ) else 0)) = (Finset.univ.filter c).card := by
    rw [Finset.card_filter]
  rw [← h]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.A4 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Block A4 (Philippon 1986, 3.3): the `S H` bookkeeping

`Srel N D J` is the total `length × H(·; D)` over the minimal primes of `J` meeting the cone over
`G = G_a × G_m^N`: Philippon's `S^𝒰 H(J; D)` for `𝒰` the cone points.  The main theorem of this
block (`refined_bezout`) is the inequality `S^𝒰 H(I; D) ≤ H(0; D)` for an ideal `I` generated by
polynomials of multidegree exactly `D`.

## State (2026, session notes)

`Srel` is *not* bounded by `Sfun`-type sums without the cone restriction: the unrestricted sum
`Sfun N D J` over **all** minimal primes can exceed `rayDeg N D ⊥`.  Counterexample (`N = 1`,
`D = (1,1)`, so `rayDeg N D ⊥ = 2`): `J = (x_{0,0} y_{0,0}, x_{1,0} y_{1,0})` has the four minimal
primes `(X_{0,0},X_{0,1})`, `(X_{0,0},X_{1,1})`, `(X_{1,0},X_{0,1})`, `(X_{1,0},X_{1,1})`, each of
`primLen` `1` and `rayDeg` `1`, so `Sfun N D J = 4 > 2 = rayDeg N D ⊥`.  Those four primes are all
**non**-admissible (each contains a cone coordinate), which is exactly why the statement below is
stated with the cone restriction.  In particular the earlier versions of `Sfun_cut`/`Sfun_spanned_le`
in this file were FALSE and have been removed.

What remains is: (i) the bookkeeping around `Srel`, (ii) the base case `Srel_bot`, and (iii) the
main estimate `Srel_spanned_le` (see its docstring for the route).

## The one-step cut is FALSE

The naive crux "adding a generator of multidegree exactly `D` does not increase `Srel`" fails.
Counterexample (project lead).  `N = 3`, `D = (1,1,1,1)`, `l_i = X_{i,1} - X_{i,0}`, `J` spanned by
the degree-`D` multiples of `l_0l_2, l_0l_3, l_1l_2, l_1l_3`; its admissible minimal primes are
`(l_0,l_1)`, `(l_2,l_3)`.  In the chart `X_{i,0} = 1` at the all-ones point (coordinates `x,y,z,w`)
one has `J = (x,y) ∩ (z,w) = (xz,xw,yz,yw)` and the two degree-`D` elements
`g_1 = l_0X_{10}X_{20}X_{30} + l_2X_{00}X_{10}X_{30}`, `g_2 = l_1X_{00}X_{20}X_{30} +
l_3X_{00}X_{10}X_{20}` satisfy `g_1 ~ x+z`, `g_2 ~ y+w`.  Then `Srel (J+(g_1)) = 2`, while
`Srel (J+(g_1)+(g_2)) = 3` (the only admissible minimal prime of the latter is the point with local
ring `ℂ[x,y]/(x²,xy,y²)`, of length `3`), so the cut inequality `Srel (J+(g_1)+(g_2)) ≤
Srel (J+(g_1))` is false.  This is the classical non-Cohen–Macaulay excess.  It does not contradict
`refined_bezout` (`3 ≤ rayDeg N D ⊥ = 24`).
-/

namespace Work.BW

open MvPolynomial

noncomputable section

variable {N : ℕ}

/-- A point of the cone over `G` lying on the minimal prime `p`. -/
def OnGPrime (N : ℕ) (p : Ideal (MR N)) : Prop :=
  ∃ x, OnG N x ∧ p ≤ ptIdeal N x

/-- Philippon's `S H(J; D)`: the sum of `length × H(·; D)` over all minimal primes of `J`. -/
noncomputable def Sfun (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) : ℚ :=
  ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ J.minimalPrimes), ((primLen J p).toNat : ℚ) * rayDeg N D p

/-- The left-hand side of Philippon's inequality: only the minimal primes meeting the cone over
`G` are counted. -/
noncomputable def Srel (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) : ℚ :=
  ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ J.minimalPrimes ∧ OnGPrime N p),
    ((primLen J p).toNat : ℚ) * rayDeg N D p

/-! ## Non-negativity of `rayDeg` -/

/-- `rayDeg` is non-negative. -/
lemma rayDeg_nonneg (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) : 0 ≤ rayDeg N D J := by
  rw [rayDeg]
  by_cases h : rayPoly N D J = 0
  · rw [h]; simp
  · obtain ⟨q, hq, hq0⟩ := (rb_rayPoly_ne_zero_iff).1 h
    rw [(rb_rayPoly_eq_iff ⟨q, hq⟩).2 hq]
    refine mul_nonneg (by positivity) (rb_leadingCoeff_nonneg_of_eventually ?_)
    filter_upwards [hq] with t ht
    rw [← ht]
    positivity

/-! ## Comparing the restricted sum with the total -/

/-- For `f ≥ 0`, the `finsum` indexed by the stronger proposition `P ∧ Q` is at most the one
indexed by `P`. -/
lemma finsum_prop_le (P Q : Prop) [Decidable P] [Decidable Q] {f : ℚ} (hf : 0 ≤ f) :
    (∑ᶠ (_ : P ∧ Q), f) ≤ ∑ᶠ (_ : P), f := by
  by_cases h : P <;> by_cases h' : Q <;> simp_all

lemma hasFiniteSupport_Srel (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) :
    Function.HasFiniteSupport (fun p : Ideal (MR N) =>
      ∑ᶠ (_ : p ∈ J.minimalPrimes ∧ OnGPrime N p),
        ((primLen J p).toNat : ℚ) * rayDeg N D p) := by
  rw [Function.HasFiniteSupport]
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset (fun p hp => ?_)
  by_contra h
  have h' : ¬ J.IsMinimalPrime p := h
  simp [h'] at hp

lemma hasFiniteSupport_Sfun (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) :
    Function.HasFiniteSupport (fun p : Ideal (MR N) =>
      ∑ᶠ (_ : p ∈ J.minimalPrimes), ((primLen J p).toNat : ℚ) * rayDeg N D p) := by
  rw [Function.HasFiniteSupport]
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset (fun p hp => ?_)
  by_contra h
  have h' : ¬ J.IsMinimalPrime p := h
  simp [h'] at hp

/-- Counting only the minimal primes that meet the cone over `G` can only decrease the sum. -/
lemma Srel_le_Sfun (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) :
    Srel N D J ≤ Sfun N D J := by
  classical
  rw [Srel, Sfun]
  refine finsum_le_finsum' (hasFiniteSupport_Srel D J) (hasFiniteSupport_Sfun D J)
    (fun p => ?_)
  exact finsum_prop_le _ _ (mul_nonneg (by positivity) (rayDeg_nonneg D p))

/-! ## The zero ideal -/

lemma minimalPrimes_bot : (⊥ : Ideal (MR N)).minimalPrimes = {⊥} :=
  Ideal.minimalPrimes_eq_subsingleton_self

/-- The cone over `G` is non-empty (e.g. at the point with all coordinates `1`). -/
lemma OnGPrime_bot : OnGPrime N (⊥ : Ideal (MR N)) := by
  refine ⟨conePt N (fun _ => 1), ⟨?_, fun i => ⟨?_, ?_⟩⟩, bot_le⟩
  · simp [conePt]
  · simp [conePt]
  · simp [conePt]

/-- `Sfun` at the zero ideal: only the prime `⊥` contributes. -/
lemma Sfun_bot (D : Fin (N + 1) →₀ ℕ) :
    Sfun N D ⊥ = ((primLen (⊥ : Ideal (MR N)) ⊥).toNat : ℚ) * rayDeg N D ⊥ := by
  rw [Sfun, minimalPrimes_bot]
  simp

/-- **Base case.** `Srel` at the zero ideal is `H(0; D)`: the only minimal prime of `⊥` is `⊥`
itself (`minimalPrimes_bot`), it is admissible (`OnGPrime_bot`), and its multiplicity is `1`
(`primLen_bot`). -/
lemma Srel_bot (D : Fin (N + 1) →₀ ℕ) :
    Srel N D (⊥ : Ideal (MR N)) = rayDeg N D ⊥ := by
  have hpb := primLen_bot (N := N)
  rw [Srel, minimalPrimes_bot]
  simp only [Set.mem_singleton_iff]
  rw [finsum_eq_single _ (⊥ : Ideal (MR N))]
  · simp [OnGPrime_bot, hpb]
  · intro p hp
    simp [hp]

/-! ## Bookkeeping for the cutting lemma -/

/-- Meeting the cone is monotone downwards: an ideal contained in an admissible ideal is
admissible.  This is what makes the cutting lemma a statement about each admissible parent
separately: a minimal prime of `J ⊔ (g)` is contained in a minimal prime of `J` (below), so if it
is admissible then so is its parent. -/
lemma OnGPrime_anti {p q : Ideal (MR N)} (hpq : p ≤ q) (hq : OnGPrime N q) : OnGPrime N p := by
  obtain ⟨x, hx, hqx⟩ := hq
  exact ⟨x, hx, le_trans hpq hqx⟩

/-- Every minimal prime of `J ⊔ (g)` contains a minimal prime of `J`. -/
lemma minimalPrimes_sup_le (J : Ideal (MR N)) (g : MR N) {q : Ideal (MR N)}
    (hq : q ∈ (J ⊔ Ideal.span {g}).minimalPrimes) : ∃ p ∈ J.minimalPrimes, p ≤ q := by
  obtain ⟨hqle, hqprime⟩ := hq.le, hq.isPrime
  exact Ideal.exists_minimalPrimes_le (le_trans le_sup_left hqle)

/-- The span of a set of multihomogeneous elements is multihomogeneous. -/
lemma multiHom_span (D : Fin (N + 1) →₀ ℕ) (g : Finset (MR N))
    (hg : ∀ P ∈ g, P ∈ homPiece N D) : MultiHom N (Ideal.span (↑g : Set (MR N))) := by
  have h : ∀ g : Finset (MR N), (∀ P ∈ g, P ∈ homPiece N D) →
      MultiHom N (Ideal.span (↑g : Set (MR N))) := by
    intro g
    induction g using Finset.induction with
    | empty =>
        intro _
        rw [Finset.coe_empty, Ideal.span_empty]
        intro p hp d
        have hp0 : p = 0 := by simpa using hp
        rw [hp0]
        simp
    | insert a g ha ih =>
        intro hg
        have ha_mem : a ∈ homPiece N D := hg a (Finset.mem_insert_self a g)
        have hg' : ∀ P ∈ g, P ∈ homPiece N D := fun P hP => hg P (Finset.mem_insert_of_mem hP)
        rw [Finset.coe_insert, Ideal.span_insert, multiHom_iff_multiHomZ]
        refine MultiHomZ.sup ?_ ?_
        · refine MultiHomZ.span_singleton (u := castF D) ?_
          rw [← homPiece_eq_pieceZ]
          exact ha_mem
        · exact (multiHom_iff_multiHomZ _).mp (ih hg')
  exact h g hg

/-- A set of polynomials of multidegree exactly `D` spans an ideal generated by finitely many
such polynomials. -/
lemma exists_finset_span (D : Fin (N + 1) →₀ ℕ) (s : Set (MR N))
    (hs : ∀ P ∈ s, P ∈ homPiece N D) :
    ∃ g : Finset (MR N), (∀ P ∈ g, P ∈ homPiece N D) ∧
      Ideal.span s = Ideal.span (↑g : Set (MR N)) := by
  classical
  set I : Ideal (MR N) := Ideal.span s with hIdef
  set K : Submodule ℂ (MR N) := I.restrictScalars ℂ ⊓ (homPiece N D : Submodule ℂ (MR N))
    with hKdef
  have hI : I = Ideal.span (↑K : Set (MR N)) := by
    refine le_antisymm ?_ ?_
    · rw [hIdef, Ideal.span_le]
      intro P hP
      exact Ideal.subset_span ⟨Ideal.subset_span hP, hs P hP⟩
    · rw [Ideal.span_le]
      intro P hP
      exact hP.1
  haveI : Module.Finite ℂ ↥K := by
    rw [hKdef]
    infer_instance
  obtain ⟨S, hSfin, hSspan⟩ := Submodule.fg_def.mp ((Module.Finite.iff_fg).mp ‹Module.Finite ℂ ↥K›)
  obtain ⟨g, hg⟩ := hSfin.exists_finset
  have hgeq : (↑g : Set (MR N)) = S := Set.ext (fun a => hg a)
  refine ⟨g, ?_, ?_⟩
  · intro P hP
    have hP_S : P ∈ S := (hg P).1 hP
    have hmem : P ∈ K := by
      rw [← hSspan]
      exact Submodule.subset_span hP_S
    rw [hKdef] at hmem
    exact hmem.2
  · rw [hI, hgeq]
    have h1 : (↑K : Set (MR N)) =
        ↑(Submodule.span ℂ (S : Set (MR N)) : Submodule ℂ (MR N)) := by
      rw [hSspan]
    have hspan_sub : (Submodule.span ℂ (S : Set (MR N)) : Set (MR N)) ⊆
        ↑(Ideal.span (S : Set (MR N))) := by
      intro y hy
      have hle : Submodule.span ℂ (S : Set (MR N)) ≤
          (Ideal.span (S : Set (MR N))).restrictScalars ℂ :=
        Submodule.span_le.mpr (fun z hz => Ideal.subset_span hz)
      exact hle hy
    have hS_sub : (S : Set (MR N)) ⊆
        ↑(Ideal.span (↑(Submodule.span ℂ (S : Set (MR N)) : Submodule ℂ (MR N)) : Set (MR N))) :=
      fun z hz => Ideal.subset_span (Submodule.subset_span hz)
    have h2 : Ideal.span
          (↑(Submodule.span ℂ (S : Set (MR N)) : Submodule ℂ (MR N)) : Set (MR N)) =
        Ideal.span (S : Set (MR N)) :=
      le_antisymm (Ideal.span_le.mpr hspan_sub) (Ideal.span_le.mpr hS_sub)
    rw [h1, h2]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.exists_generic_chain -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Generic chains of elements of a piece `W ≤ homPiece N D`

Given a `ℂ`-subspace `W` of the multihomogeneous piece `homPiece N D`, with `I = Ideal.span W`, we
produce a chain `g 0, …, g (d-1)` of elements of `W` (`d = finrank ℂ W`, so the chain is exactly as
long as a basis) which

* generates `I` as an ideal, and
* is *generic*: at every step `k`, `g k` lies in no minimal prime of the ideal generated by the
  predecessors `g 0, …, g (k-1)` unless that prime already contains `I`.

This is the "generic chain" used in Philippon's construction of the descending chain of ideals (see
`Submission/Work/BW/RB/A4.lean`): the elements of the chain are chosen successively, each avoiding
the (finitely many) primes not containing `I` and also avoiding the span of the previous ones, so
that the chain is a basis of `W` at the end.

## The construction

The avoidance step is a "prime avoidance" over the infinite field `ℂ`: `ℂ`-subspace of `R` is never
the union of finitely many proper subspaces, so if `x` has to avoid a finite set of primes not
containing `I` (each of which cannot contain all of `W`, since otherwise `I = span W` would be
contained in it) and also the span of the previously chosen elements, such an `x` exists.  Adding
`x` to the chain preserves linear independence (`LinearIndependent.finSnoc`), so after `finrank ℂ W`
steps the chain is a basis, hence spans `W`, hence generates `I`.
-/

namespace Work.BW.RB

open Work.BW

noncomputable section

variable {N : ℕ}

/-! ## Auxiliary lemmas -/

/-- The predecessors of the last index in `Fin.snoc g x` are exactly all of `g`. -/
lemma egc_range_snoc_preds {N n : ℕ} (g : Fin n → MR N) (x : MR N) :
    (Fin.snoc g x) '' {j : Fin (n + 1) | j.1 < n} = Set.range g := by
  have hset : {j : Fin (n + 1) | j.1 < n} = Fin.castSucc '' (Set.univ : Set (Fin n)) := by
    ext j; constructor
    · intro hj; exact ⟨⟨j.1, hj⟩, trivial, rfl⟩
    · rintro ⟨k, -, rfl⟩; exact k.2
  rw [hset, ← Set.image_comp, Set.image_univ, Fin.snoc_comp_castSucc]

/-- The predecessors of `Fin.castSucc i` in `Fin.snoc g x` are exactly the predecessors of `i` in
`g`. -/
lemma egc_range_snoc_preds_lt {N n : ℕ} (g : Fin n → MR N) (x : MR N) (i : Fin n) :
    (Fin.snoc g x) '' {j : Fin (n + 1) | j.1 < i.1} = g '' {j : Fin n | j.1 < i.1} := by
  have hset : {j : Fin (n + 1) | j.1 < i.1} = Fin.castSucc '' {j : Fin n | j.1 < i.1} := by
    ext j; constructor
    · intro hj; exact ⟨⟨j.1, lt_trans hj i.2⟩, hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact hk
  rw [hset, ← Set.image_comp, Fin.snoc_comp_castSucc]

/-- The ideal generated by the predecessors of `Fin.castSucc i` in `Fin.snoc g x` is the ideal
generated by the predecessors of `i` in `g`. -/
lemma egc_span_preds_snoc_castSucc {N n : ℕ} (g : Fin n → MR N) (x : MR N) (i : Fin n) :
    (Ideal.span (↑((Finset.univ.filter (fun j : Fin (n + 1) => j.1 < (Fin.castSucc i).1)).image
        (Fin.snoc g x)) : Set (MR N)))
      = (Ideal.span (↑((Finset.univ.filter (fun j : Fin n => j.1 < i.1)).image g) :
          Set (MR N))) := by
  congr 1
  rw [Finset.coe_image, Finset.coe_image, Finset.coe_filter, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  exact egc_range_snoc_preds_lt g x i

/-- The ideal generated by the predecessors of the last index in `Fin.snoc g x` is the ideal
generated by `g`. -/
lemma egc_span_preds_snoc_last {N n : ℕ} (g : Fin n → MR N) (x : MR N) :
    (Ideal.span (↑((Finset.univ.filter (fun j : Fin (n + 1) => j.1 < (Fin.last n).1)).image
        (Fin.snoc g x)) : Set (MR N))) = Ideal.span (Set.range g) := by
  congr 1
  rw [Finset.coe_image, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  exact egc_range_snoc_preds g x

/-- A `ℂ`-subspace of a multihomogeneous piece is finite dimensional. -/
lemma egc_moduleFinite_of_le_homPiece {D : Fin (N + 1) →₀ ℕ} {W : Submodule ℂ (MR N)}
    (hW : W ≤ (homPiece N D : Submodule ℂ (MR N))) : Module.Finite ℂ ↥W := by
  have h1 : Module.Finite ℂ ↥(homPiece N D : Submodule ℂ (MR N)) := inferInstance
  have h2 : Module.Finite ℂ ↥(Submodule.comap (homPiece N D : Submodule ℂ (MR N)).subtype
      (W.restrictScalars ℂ)) := inferInstance
  exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hW)

/-- **Avoidance.** Given a proper subspace `S < W` of a `ℂ`-space `W` and finitely many ideals `p`
with `W ⊄ p`, there is `x ∈ W` outside `S` and outside every `p`.

Indeed the `W ∩ p` and `S` are proper subspaces of `W`, and over the infinite field `ℂ` a finite
union of proper subspaces never exhausts `W` (`Submodule.exists_forall_notMem_of_forall_ne_top`). -/
lemma egc_exists_avoid_sub_ideals (W S : Submodule ℂ (MR N)) (hSW : S ≤ W) (hne : S ≠ W)
    (T : Finset (Ideal (MR N))) (hT : ∀ p ∈ T, ¬ W ≤ p.restrictScalars ℂ) :
    ∃ x ∈ W, x ∉ S ∧ ∀ p ∈ T, x ∉ p := by
  classical
  let q : ({p : Ideal (MR N) // p ∈ T} ⊕ Unit) → Submodule ℂ ↥W := fun i =>
    match i with
    | Sum.inl p => Submodule.comap W.subtype (p.1.restrictScalars ℂ)
    | Sum.inr _ => Submodule.comap W.subtype S
  have hq : ∀ i, q i ≠ ⊤ := by
    rintro (⟨p, hp⟩ | ⟨⟩)
    · intro htop
      refine hT p hp (fun x hx => ?_)
      have hmem : (⟨x, hx⟩ : ↥W) ∈ q (Sum.inl ⟨p, hp⟩) := by rw [htop]; trivial
      simpa [q] using hmem
    · intro htop
      refine hne (le_antisymm hSW (fun x hx => ?_))
      have hmem : (⟨x, hx⟩ : ↥W) ∈ q (Sum.inr ()) := by rw [htop]; trivial
      simpa [q] using hmem
  obtain ⟨z, hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top q hq
  refine ⟨z.1, z.2, ?_, ?_⟩
  · intro hzS
    have hmem : z ∈ q (Sum.inr ()) := by
      show z ∈ Submodule.comap W.subtype S
      rw [Submodule.mem_comap]
      exact hzS
    exact hz (Sum.inr ()) (by simpa [q] using hmem)
  · intro p hp hzp
    have hmem : z ∈ q (Sum.inl ⟨p, hp⟩) := by
      show z ∈ Submodule.comap W.subtype (p.restrictScalars ℂ)
      rw [Submodule.mem_comap]
      exact hzp
    exact hz (Sum.inl ⟨p, hp⟩) (by simpa [q] using hmem)

/-! ## The generic chain -/

theorem exists_generic_chain {N : ℕ} (D : Fin (N + 1) →₀ ℕ)
    (W : Submodule ℂ (MR N)) (hW : W ≤ (homPiece N D : Submodule ℂ (MR N)))
    (I : Ideal (MR N)) (hI : I = Ideal.span (↑W : Set (MR N))) :
    ∃ g : Fin (Module.finrank ℂ W) → MR N,
      (∀ k, g k ∈ W) ∧
      (∀ k : Fin (Module.finrank ℂ W),
        ∀ p ∈ (Ideal.span (↑((Finset.univ.filter
            (fun j : Fin (Module.finrank ℂ W) => j.1 < k.1)).image g) : Set (MR N))).minimalPrimes,
          ¬ I ≤ p → g k ∉ p) ∧
      Ideal.span (Set.range g) = I := by
  classical
  have hfinW : Module.Finite ℂ ↥W := egc_moduleFinite_of_le_homPiece hW
  -- The inductive construction of a "good" chain of every length `k ≤ finrank ℂ W`.
  have key : ∀ k : ℕ, k ≤ Module.finrank ℂ ↥W → ∃ g : Fin k → MR N,
      (∀ j, g j ∈ W) ∧ LinearIndependent ℂ g ∧
      (∀ j : Fin k, ∀ p : Ideal (MR N),
        p ∈ (Ideal.span (↑((Finset.univ.filter (fun i : Fin k => i.1 < j.1)).image g) :
          Set (MR N))).minimalPrimes → ¬ I ≤ p → g j ∉ p) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
    | succ n ih =>
      intro hk
      have hn : n ≤ Module.finrank ℂ ↥W := Nat.le_of_succ_le hk
      have hnd : n < Module.finrank ℂ ↥W := Nat.lt_of_succ_le hk
      obtain ⟨g, hgW, hgind, hgav⟩ := ih hn
      -- the span of the chain so far is proper
      have hne : Submodule.span ℂ (Set.range g) ≠ W := by
        intro heq
        have hfr : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range g)) = n := by
          rw [finrank_span_eq_card hgind, Fintype.card_fin]
        rw [heq] at hfr
        omega
      have hSW : Submodule.span ℂ (Set.range g) ≤ W :=
        Submodule.span_le.mpr (fun x hx => by obtain ⟨j, rfl⟩ := hx; exact hgW j)
      -- the primes of the ideal generated by the chain so far that do not contain `I`
      have hfinJ : (Ideal.span (Set.range g)).minimalPrimes.Finite :=
        Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) _
      set T : Finset (Ideal (MR N)) := hfinJ.toFinset.filter (fun p => ¬ I ≤ p) with hTdef
      have hTmem : ∀ p : Ideal (MR N),
          p ∈ T ↔ p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ ¬ I ≤ p := by
        intro p
        rw [hTdef, Finset.mem_filter, Set.Finite.mem_toFinset]
      have hT : ∀ p ∈ T, ¬ W ≤ p.restrictScalars ℂ := by
        intro p hp hWp
        exact ((hTmem p).mp hp).2 (by
          rw [hI]
          exact Ideal.span_le.mpr (fun x hx => hWp hx))
      obtain ⟨x, hxW, hxS, hxT⟩ :=
        egc_exists_avoid_sub_ideals W (Submodule.span ℂ (Set.range g)) hSW hne T hT
      refine ⟨Fin.snoc g x, ?_, ?_, ?_⟩
      · intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · rw [Fin.snoc_castSucc]; exact hgW i
        · rw [Fin.snoc_last]; exact hxW
      · exact LinearIndependent.finSnoc hgind hxS
      · intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · intro p hp hnI
          rw [egc_span_preds_snoc_castSucc g x i] at hp
          rw [Fin.snoc_castSucc]
          exact hgav i p hp hnI
        · intro p hp hnI
          rw [egc_span_preds_snoc_last g x] at hp
          rw [Fin.snoc_last]
          exact hxT p ((hTmem p).mpr ⟨hp, hnI⟩)
  obtain ⟨g, hgW, hgind, hgav⟩ := key (Module.finrank ℂ ↥W) le_rfl
  refine ⟨g, hgW, hgav, ?_⟩
  -- a linearly independent family of `finrank ℂ W` elements of `W` spans `W`
  have hspan_eq : Submodule.span ℂ (Set.range g) = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro x ⟨j, rfl⟩
      exact hgW j
    · rw [finrank_span_eq_card hgind, Fintype.card_fin]
  have hle1 : Ideal.span (Set.range g) ≤ Ideal.span (↑W : Set (MR N)) :=
    Ideal.span_le.mpr (fun x hx => by
      obtain ⟨j, rfl⟩ := hx
      exact Ideal.subset_span (hgW j))
  have hle2 : Ideal.span (↑W : Set (MR N)) ≤ Ideal.span (Set.range g) := by
    refine Ideal.span_le.mpr (fun x hx => ?_)
    have hx' : x ∈ Submodule.span ℂ (Set.range g) := by rw [hspan_eq]; exact hx
    have hsub : Submodule.span ℂ (Set.range g) ≤
        (Ideal.span (Set.range g)).restrictScalars ℂ :=
      Submodule.span_le.mpr (fun y hy => Ideal.subset_span hy)
    exact hsub hx'
  rw [hI]
  exact le_antisymm hle1 hle2

end

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.chain_height_of_avoid -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD 09-29 20:00: Srel_spanned_le route (design agent, DESIGN.md below). The hunmixed route through srel_cut_unmixed is ABANDONED: its hypothesis fails along the generic chain (embedded primes over non-I-containing minimal primes). New route: at each chain step cut ONLY the height-(r+1) minimal primes, which is locally a complete intersection, so there are no embedded primes there (via the proved unmixed_of_height_eq_card at a maximal ideal chosen by the Jacobson property). The five lemmas under BW/RB/ are dispatched top-level: span_assPrime_le_mem_minimalPrimes (1), primLen_sup_span_le_sum_loc (2), chain_height_of_avoid (3), srel_chain_step (4; uses 1,2), srel_le_of_generic_chain (5; uses 3,4). Lemma 2 also needs locLenAt_sup_inf_le (in flight under H36-L1661). Import sibling stubs as needed. Srel_spanned_le then follows in a few lines from exists_generic_chain + lemma 5 (Srel_bot for the ⊥ span).

# `Work.BW.Srel_spanned_le`: design (2026-09-29)

## Ruling

`Srel_spanned_le` **as stated is TRUE**. The route is a variant of (a): the generic chain plus a
cut that is *graded by height*.

The planned hypothesis `hunmixed` of `RB.srel_cut_unmixed` at the chain ideals `J_r` **cannot be
discharged in general**. That hypothesis asks, at every admissible maximal ideal, that every
associated prime of `R/J_r` be minimal. It is false along the chain, so do not wait on that route.

What makes it false is a minimal prime of `J_r` that contains `I` and has height `< r`. There is no
Cohen–Macaulay control at such a prime, and embedded primes of `J_r` can sit on top of it.

Example (local picture at the admissible point `((1:1),(1:1))`, with `N = 1`):
- `l₀ = X₀₁ - X₀₀` and `l₁ = X₁₁ - X₁₀`.
- `I` is spanned by the degree-`D` part of `l₀·(l₀,l₁)²`, with `D = (3,2)`.
- For generic `g₁, g₂ ∈ I_D`, locally `J₂ = l₀·(q₁,q₂)`, where `(q₁,q₂)` is `(l₀,l₁)`-primary.
- So `(l₀,l₁) ∈ Ass(J₂)` is embedded over the minimal prime `(l₀)`, and `J₂ ≠ I` (`dim I_D > 2`).

Mathlib has **no** Cohen–Macaulay or unmixedness theory. The only unmixedness available is the
project's own `RB.unmixed_of_height_eq_card` (via `unmixed_regSeq`). It covers ideals of height =
number of generators in `ℂ[σ]_𝔪`, with `𝔪` maximal. That is enough, because unmixedness is only
needed *locally*, at primes where it does hold.

## Key observation

Cut only the primes of height `r+1`. Let `q` be a minimal prime of `J_{r+1} = J_r + (g)` of height
`r+1`, and let `p ≤ q` be a minimal prime of `J_r`.

- If `g ∈ p`, then `J_{r+1} ≤ p ≤ q`, so `p = q`. That contradicts `ht p ≤ r` (Krull).
- So `g ∉ p`. Since `g ∈ I`, this gives `I ≰ p`, and genericity gives `ht p = r`.

So below `q`, `J_r` is `r` elements generating an ideal all of whose minimal primes have height `r`.
Such an ideal is a complete intersection, hence unmixed there (Macaulay). The existing
`unmixed_of_height_eq_card` applies after moving to a maximal ideal `𝔪 ⊇ q` that avoids the
lower-height minimal primes. Hilbert's Nullstellensatz provides that `𝔪`: `MR N` is a Jacobson ring.

Components of `I` of height `h` are then collected at step `h`, when they first appear as minimal
primes of `J_h` of height `h` containing `I`. Components of `J_r` that contain `I` are **never cut
again**, so their bad local structure never matters.

## The argument (telescoping)

Setup:
- `W = span_ℂ s ≤ homPiece N D` and `I = span s ≠ ⊥`.
- `exists_generic_chain` gives `g 0, …, g (k-1) ∈ W` with `span = I`.
- Each `g j` avoids the minimal primes of `J_j = (g i : i < j)` that do not contain `I`.

For `s ≤ k` put:
- `A s = ∑_{p ∈ Min J_s, adm, I ≰ p} ℓ_p(J_s)·H(p)`
- `B s = ∑_{q ∈ Min J_s, adm, ht q = s, I ≤ q} ℓ_q(J_s)·H(q)`

1. **Heights** (`chain_height_of_avoid`). Every `p ∈ Min J_s` with `I ≰ p` has `ht p = s`, by
   induction plus Krull.
2. **Step** (`srel_chain_step`, for `s < k`). The admissible height-`(s+1)` minimal primes of
   `J_{s+1}` weigh at most `A s`. They are exactly the index sets of `A(s+1)` and `B(s+1)` (by 1),
   so `A(s+1) + B(s+1) ≤ A s`. Proof:
   - (a) The key observation above.
   - (b) Local unmixedness at `q` (`span_assPrime_le_mem_minimalPrimes`).
   - (c) The local multiplicity inequality (`primLen_sup_span_le_sum_loc`):
     `ℓ_q(J+(g)) ≤ ∑_{p ≤ q} ℓ_p(J)·ℓ_q(p+(g))`.
   - (d) Swap the sums. For each `p`, `∑_{q ≥ p} ℓ_q(p+(g)) H(q) ≤ Srel(p+(g)) ≤ Srel p = H(p)`,
     by `finset_sum_le_srel`, `srel_cut_prime` and `srel_self_of_isPrime`, all already proved.
3. **Base.** `A 0 = rayDeg ⊥`, since `Min ⊥ = {⊥}` and `I ≰ ⊥`, using `OnGPrime_bot` and
   `primLen_bot`.
4. **Telescoping.** `A k + ∑_{s=1}^k B s ≤ A 0`.
5. **Collection.** `Srel I ≤ ∑_{s=1}^k B s`. Take an admissible `q ∈ Min I` of height `h`, with
   `1 ≤ h ≤ k`.
   - `q ∈ Min J_h`: `q` contains some `p ∈ Min J_h`. If `I ≤ p`, then `p = q` by minimality over
     `I`. Otherwise `ht p = h = ht q`, so `p = q`.
   - `ℓ_q(I) ≤ ℓ_q(J_h)`, by `primLen_mono` and `primLen_ne_top`.

If `span s = ⊥`, `Srel_bot` closes the goal directly.

## Lemmas (namespace `Work.BW.RB`; each checked to elaborate against `RB.A4` on the box)

| file | role | depends on |
|---|---|---|
| `span_assPrime_le_mem_minimalPrimes.stmt` | local CI unmixedness at a prime `q` (Jacobson → maximal `𝔪` → `unmixed_of_height_eq_card` → transport back) | `unmixed_of_height_eq_card`, Mathlib `isJacobsonRing_iff_prime_eq`, `IsLocalization.minimalPrimes_comap`, `IsLocalization.height_map_of_disjoint` |
| `primLen_sup_span_le_sum_loc.stmt` | `primLen_sup_span_le_sum` with `hunmixed` localized to `q` (same documented proof; the old node follows from it) | `locLenAt_sup_inf_le` (still sorry, delegated), `locLenAt_primary_cut_le`, Lasker |
| `chain_height_of_avoid.stmt` | heights `= s` along an avoiding chain | Krull `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`, `Ideal.height_add_one_le_of_lt_of_isPrime` |
| `srel_chain_step.stmt` | `A(s+1)+B(s+1) ≤ A s` in height-graded form | the two above + `srel_cut_prime`, `finset_sum_le_srel`, `mem_minimalPrimes_sup_span_of_le` |
| `srel_le_of_generic_chain.stmt` | telescoping + collection | all of the above, `primLen_mono`, `primLen_ne_top`, `Srel_bot` pieces |

Then `Srel_spanned_le` needs these steps:
1. `by_cases h : Ideal.span s = ⊥`; in that case `rw [h]; exact (Srel_bot D).le`.
2. Otherwise `exists_generic_chain D (Submodule.span ℂ s) (Submodule.span_le.2 hs) (Ideal.span s) _`.
   The side goal is `Ideal.span s = Ideal.span ↑(Submodule.span ℂ s)`, proved by `le_antisymm` with
   `Ideal.span_mono Submodule.subset_span` and `Ideal.span_le` plus
   `Submodule.span_le.2 Ideal.subset_span` in `restrictScalars`.
3. Rewrite `↑((univ.filter (·.1 < j.1)).image g) = g '' {i | i.1 < j.1}` with `Finset.coe_image`,
   `Finset.coe_filter` and `simp`.
4. Apply `srel_le_of_generic_chain`.

Parallelism: nodes 1, 2 and 3 are independent. Node 4 needs 1 and 2, and node 5 needs 3 and 4.
`RB.srel_cut_unmixed` becomes unnecessary for `Srel_spanned_le`; cancel it unless something else
consumes it. Its sorry `primLen_sup_span_le_sum` is subsumed by node 2.

## Risks

- **Node 1, transport.** Moving associated and minimal primes between `R` and `R_𝔪`, and getting
  the height of `J R_𝔪` equal to `r` when `J.height < r` globally. The public
  `height_map_localization_eq_of_mem_minimalPrimes` needs `ht r₀ = ht J`, which fails here. Use the
  private helpers' arguments directly: `≤` via a minimal prime `r₀ ≤ 𝔪` of height `r`, and `≥` via
  `IsLocalization.height_under`. This is bookkeeping, not mathematics.
- **Node 2** inherits the one real remaining algebra sorry, `locLenAt_sup_inf_le`. The mathematics
  is sound (dimension-1 associativity formula, with equality in fact). Its proof must run the
  primary-decomposition induction with `ℕ∞` lengths; finiteness of each partial intersection's cut
  at `q` follows from `primLen_ne_top`, because `q` is minimal over each `Q_i' + (P)`.
- **Node 4** is finsum-swapping bookkeeping over finite index sets. Use `finsum_cond_eq_sum` with
  `Ideal.finite_minimalPrimes_of_isNoetherianRing`, as `srel_cut_unmixed` already does.
- There is no dependence on Cohen–Macaulay theory beyond the existing `unmixed_regSeq` at maximal
  ideals.
-/

namespace Work.BW.RB

open Work.BW

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

/-- Heights along an avoiding chain.  If each `g j` avoids every minimal prime of
`J_j = (g i : i < j)` that does not contain `I`, then for every `s ≤ k` every minimal prime of
`J_s` not containing `I` has height exactly `s`.

Route: induction on `s`, as in `chainProp_exists` (`RB/exists_chain_height_eq.lean`).
* `s = 0`: `J_0 = ⊥`, whose only minimal prime is `⊥`, of height `0`.
* Step `s → s+1` (`s < k`): `J_{s+1} = J_s ⊔ span {g ⟨s, _⟩}`, because
  `g '' {i | i.1 < s+1} = g '' {i | i.1 < s} ∪ {g ⟨s,_⟩}`.  Let `p ∈ Min J_{s+1}` with `I ≰ p`.
  - `≥`: `p` contains some `p' ∈ Min J_s` (`Ideal.exists_minimalPrimes_le`), and `I ≰ p'`
    because `p' ≤ p`.  So `p'.height = s` and `g ⟨s,_⟩ ∉ p'` by `hav`, whence `p' < p` and
    `p.height ≥ s + 1` (`Ideal.height_add_one_le_of_lt_of_isPrime`, with `p'.height` finite by
    `height_ne_top`).
  - `≤`: Krull, `Ideal.height_le_card_of_mem_minimalPrimes_span_finset` applied to the finset
    `(univ.filter (·.1 < s+1)).image g`, of card `≤ s+1`. -/
theorem chain_height_of_avoid {N k : ℕ} (I : Ideal (MR N)) (g : Fin k → MR N)
    (hav : ∀ j : Fin k, ∀ p ∈ (Ideal.span (g '' {i : Fin k | i.1 < j.1})).minimalPrimes,
      ¬ I ≤ p → g j ∉ p) :
    ∀ s : ℕ, s ≤ k → ∀ p ∈ (Ideal.span (g '' {i : Fin k | i.1 < s})).minimalPrimes,
      ¬ I ≤ p → p.height = (s : ℕ∞) := by
  intro s
  induction s with
  | zero =>
    intro _ p hp hnI
    have hbot : (Ideal.span (g '' {i : Fin k | i.1 < 0}) : Ideal (MR N)) = ⊥ := by
      rw [show {i : Fin k | i.1 < 0} = (∅ : Set (Fin k)) from by
        ext i; simp, Set.image_empty, Ideal.span_empty]
    rw [hbot] at hp
    have hpbot : p = ⊥ := by
      have h : p ∈ minimalPrimes (MR N) := hp
      rwa [IsDomain.minimalPrimes_eq_singleton_bot] at h
    rw [hpbot, Ideal.height_bot]
    simp
  | succ n ih =>
    intro hs p hp hnI
    have hnk : n < k := by omega
    have hs' : n ≤ k := by omega
    have ih' := ih hs'
    have hset : {i : Fin k | i.1 < n + 1} = {i : Fin k | i.1 < n} ∪ {⟨n, hnk⟩} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro hi
        rcases Nat.lt_or_ge i.1 n with h | h
        · exact Or.inl h
        · refine Or.inr (Fin.ext ?_)
          show i.1 = n
          omega
      · rintro (h | rfl)
        · omega
        · simp
    have hstep : (Ideal.span (g '' {i : Fin k | i.1 < n + 1}) : Ideal (MR N))
        = Ideal.span (g '' {i : Fin k | i.1 < n}) ⊔ Ideal.span {g ⟨n, hnk⟩} := by
      rw [hset, Set.image_union, Set.image_singleton, Ideal.span_union]
    have hpJ : p ∈ (Ideal.span (g '' {i : Fin k | i.1 < n}) ⊔
        Ideal.span {g ⟨n, hnk⟩}).minimalPrimes := by
      rw [← hstep]; exact hp
    haveI : p.IsPrime := hpJ.isPrime
    have hJle : (Ideal.span (g '' {i : Fin k | i.1 < n}) : Ideal (MR N)) ≤ p :=
      le_trans le_sup_left hpJ.le
    obtain ⟨p', hp'mem, hp'le⟩ := Ideal.exists_minimalPrimes_le hJle
    have hp'nI : ¬ I ≤ p' := fun h => hnI (h.trans hp'le)
    have hp'ht : p'.height = (n : ℕ∞) := ih' p' hp'mem hp'nI
    have hgnp' : g ⟨n, hnk⟩ ∉ p' := hav ⟨n, hnk⟩ p' hp'mem hp'nI
    have hgp : g ⟨n, hnk⟩ ∈ p :=
      hpJ.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hlt : p' < p := lt_of_le_of_ne hp'le (fun he => hgnp' (he ▸ hgp))
    haveI : p'.IsPrime := hp'mem.isPrime
    have hlow : ((n + 1 : ℕ) : ℕ∞) ≤ p.height := by
      have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [hp'ht] at h
      simpa using h
    have hup : p.height ≤ ((n + 1 : ℕ) : ℕ∞) := by
      have hw : (↑((Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).image g) : Set (MR N))
          = g '' {i : Fin k | i.1 < n + 1} := by
        ext y
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_image, Set.mem_ofPred_eq]
      have hspan : (Ideal.span (↑((Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).image g) :
            Set (MR N))) = Ideal.span (g '' {i : Fin k | i.1 < n + 1}) := by
        rw [hw]
      have hpmem : p ∈ (Ideal.span (↑((Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).image g) :
          Set (MR N))).minimalPrimes := by
        rw [hspan]; exact hp
      have hfil : (Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).card ≤ n + 1 := by
        have h1 : ((Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).image (fun i => i.1)).card
            = (Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).card :=
          Finset.card_image_of_injective _ Fin.val_injective
        rw [← h1]
        refine (Finset.card_le_card ?_).trans (le_of_eq (Finset.card_range (n + 1)))
        intro m hm
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        obtain ⟨i, hi, rfl⟩ := hm
        exact Finset.mem_range.mpr hi
      have hcard : ((Finset.univ.filter (fun i : Fin k => i.1 < n + 1)).image g).card ≤ n + 1 :=
        (Finset.card_image_le (s := Finset.univ.filter (fun i : Fin k => i.1 < n + 1))
          (f := g)).trans hfil
      exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hpmem).trans
        (Nat.cast_le.mpr hcard)
    exact le_antisymm hup hlow

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.poly_sub_comp_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- The `(deg q - 1)`-th Hasse derivative of `q` is the linear polynomial
`q.coeff (deg q - 1) + deg(q) * leadingCoeff(q) * X`; evaluating at `-1` gives
`q.coeff (deg q - 1) - deg(q) * leadingCoeff(q)`. -/
private lemma bwLocal612_hasseDeriv_pred_eval (q : Polynomial ℚ) (hq : 1 ≤ q.natDegree) :
    (hasseDeriv (q.natDegree - 1) q).eval (-1) =
      q.coeff (q.natDegree - 1) - (q.natDegree : ℚ) * q.leadingCoeff := by
  have h2 : (hasseDeriv (q.natDegree - 1) q).natDegree < 2 := by
    rw [natDegree_hasseDeriv]; omega
  rw [eval_eq_sum_range' h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
  rw [hasseDeriv_coeff, hasseDeriv_coeff]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.zero_add]
  have hn1 : 1 + (q.natDegree - 1) = q.natDegree := by omega
  have hchoose : (q.natDegree).choose (q.natDegree - 1) = q.natDegree := by
    nth_rewrite 1 [show q.natDegree = (q.natDegree - 1) + 1 by omega]
    rw [Nat.choose_succ_self_right]
    omega
  rw [hn1, hchoose, coeff_natDegree]
  ring

theorem poly_sub_comp_one (q : Polynomial ℚ) (hq : 1 ≤ q.natDegree) :
    (q - q.comp (Polynomial.X - Polynomial.C 1)).natDegree = q.natDegree - 1 ∧
    (q - q.comp (Polynomial.X - Polynomial.C 1)).leadingCoeff =
      (q.natDegree : ℚ) * q.leadingCoeff := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hq
    omega
  have hcomp_eq : q.comp (X - C 1) = taylor (-1) q := by
    rw [taylor_apply]
    congr 1
    simp [sub_eq_add_neg]
  have hcomp_nd : (q.comp (X - C 1)).natDegree = q.natDegree := by
    rw [hcomp_eq, natDegree_taylor]
  have hcomp_lc : (q.comp (X - C 1)).leadingCoeff = q.leadingCoeff := by
    rw [hcomp_eq, leadingCoeff_taylor]
  have hcomp_coeff : (q.comp (X - C 1)).coeff (q.natDegree - 1) =
      q.coeff (q.natDegree - 1) - (q.natDegree : ℚ) * q.leadingCoeff := by
    rw [hcomp_eq, taylor_coeff]
    exact bwLocal612_hasseDeriv_pred_eval q hq
  have hle : (q - q.comp (X - C 1)).natDegree ≤ q.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hNn : q.natDegree ≤ N := by omega
    rcases lt_or_eq_of_le hNn with h | h
    · rw [coeff_sub,
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
        coeff_eq_zero_of_natDegree_lt (by rw [hcomp_nd]; omega :
          (q.comp (X - C 1)).natDegree < N),
        sub_zero]
    · subst h
      have hc : (q.comp (X - C 1)).coeff q.natDegree = (q.comp (X - C 1)).leadingCoeff := by
        rw [← hcomp_nd]; exact coeff_natDegree
      rw [coeff_sub, coeff_natDegree, hc, hcomp_lc, sub_self]
  have hcoeff : (q - q.comp (X - C 1)).coeff (q.natDegree - 1) =
      (q.natDegree : ℚ) * q.leadingCoeff := by
    rw [coeff_sub, hcomp_coeff]
    ring
  have hne : (q - q.comp (X - C 1)).coeff (q.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : q.natDegree ≠ 0))
      (by rw [Ne, leadingCoeff_eq_zero]; exact hq0)
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle hne
  exact ⟨hnd, by rw [← coeff_natDegree, hnd]; exact hcoeff⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayDeg_hyperplane -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `rayDeg_hyperplane`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

open MvPolynomial Finsupp

/-! ### Supporting lemmas (helpers for `rayDeg_hyperplane`) -/

/-- **The exact sequence of Philippon 3.1 at `d = D`.** Cutting the multihomogeneous ideal `I` of
`R = ℂ[X_{i0}, X_{i1}]` by a non-zerodivisor `P` of multidegree `D` produces the exact sequence
`0 → (R/I)_{(t-1)D} →·P (R/I)_{tD} → (R/(I,P))_{tD} → 0`, hence the identity of ray Hilbert
functions `dim (R/I)_{tD} = dim (R/(I,P))_{tD} + dim (R/I)_{(t-1)D}` for `t ≥ 1`. -/
private theorem bwLocal613_rayHilb_cut_one {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) (hI : MultiHom N I)
    (P : MR N) (hP : P ∈ homPiece N D) (hreg : ∀ f, P * f ∈ I → f ∈ I) (t : ℕ) (ht : 1 ≤ t) :
    rayHilb N D I t = rayHilb N D (I ⊔ Ideal.span {P}) t + rayHilb N D I (t - 1) := by
  set J : Ideal (MR N) := I ⊔ Ideal.span {P} with hJdef
  set A : Submodule ℂ (MR N) := homPiece N (t • D) with hAdef
  set B : Submodule ℂ (MR N) := homPiece N ((t - 1) • D) with hBdef
  set X : Submodule ℂ ↥A := Submodule.comap A.subtype (I.restrictScalars ℂ) with hXdef
  set Y : Submodule ℂ ↥B := Submodule.comap B.subtype (I.restrictScalars ℂ) with hYdef
  set C : Submodule ℂ ↥A := Submodule.comap A.subtype (J.restrictScalars ℂ) with hCdef
  haveI hAfin : Module.Finite ℂ ↥A := by rw [hAdef]; exact moduleFinite_homPiece N (t • D)
  haveI hBfin : Module.Finite ℂ ↥B := by rw [hBdef]; exact moduleFinite_homPiece N ((t - 1) • D)
  -- `(t-1)D + D = tD`
  have hdeg : (t - 1) • D + D = t • D := by
    conv_rhs => rw [← Nat.sub_add_cancel ht]
    rw [add_smul, one_smul]
  have hdeg' : D + (t - 1) • D = t • D := by rw [add_comm D ((t - 1) • D), hdeg]
  -- the map `f ↦ P * f`, from the `(t-1)D` piece to the `tD` piece
  have hmulA : ∀ f : ↥B, P * (f : MR N) ∈ A := by
    intro f
    have hfB : (f : MR N) ∈ homPiece N ((t - 1) • D) := by simpa [hBdef] using f.2
    have hsub : homPiece N (D + (t - 1) • D) = homPiece N (t • D) := congrArg (homPiece N) hdeg'
    have h2 : homPiece N D * homPiece N ((t - 1) • D) ≤ homPiece N (t • D) := by
      rw [← hsub]
      exact weightedHomogeneousSubmodule_mul (mdeg N) D ((t - 1) • D)
    have h3 : P * (f : MR N) ∈ homPiece N (t • D) := h2 (Submodule.mul_mem_mul hP hfB)
    rwa [hAdef]
  let μ : ↥B →ₗ[ℂ] ↥A :=
    { toFun := fun f => ⟨P * (f : MR N), hmulA f⟩
      map_add' := by
        intro f g
        ext
        simp only [Submodule.coe_add]
        rw [mul_add]
      map_smul' := by
        intro c f
        ext
        simp only [Submodule.coe_smul, RingHom.id_apply]
        rw [mul_smul_comm] }
  have hμcoe : ∀ w : ↥B, A.subtype (μ w) = P * (w : MR N) := fun w => rfl
  have hμcoe' : ∀ w : ↥B, ((μ w : ↥A) : MR N) = P * (w : MR N) := fun w => rfl
  let ν : ↥B →ₗ[ℂ] (↥A ⧸ X) := X.mkQ.comp μ
  have hνapply : ∀ f, ν f = X.mkQ (μ f) := fun f => rfl
  -- the kernel of `ν` is `Y`
  have hker : ν.ker = Y := by
    ext f
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have h1 : μ f ∈ X := by
        have h2 : X.mkQ (μ f) = 0 := by rw [← hνapply f]; exact h
        rw [Submodule.mkQ_apply] at h2
        exact (Submodule.Quotient.mk_eq_zero X).mp h2
      have h3 : ((μ f : ↥A) : MR N) ∈ I := by
        have h4 := h1; rw [hXdef, Submodule.mem_comap] at h4; exact h4
      have h5 : P * (f : MR N) ∈ I := by rw [← hμcoe' f]; exact h3
      have h6 : (f : MR N) ∈ I := hreg _ h5
      rw [hYdef, Submodule.mem_comap]; exact h6
    · intro h
      have h1 : (f : MR N) ∈ I := by
        have h2 := h; rw [hYdef, Submodule.mem_comap] at h2; exact h2
      have h2 : P * (f : MR N) ∈ I := Ideal.mul_mem_left I P h1
      refine (Submodule.Quotient.mk_eq_zero X).mpr ?_
      rw [hXdef, Submodule.mem_comap, hμcoe f]
      exact h2
  -- `X ⊔ μ.range = C`, by the graded decomposition
  have hsup : X ⊔ μ.range = C := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro x hx
      have h1 : (x : MR N) ∈ I := by
        have h2 := hx; rw [hXdef, Submodule.mem_comap] at h2; exact h2
      rw [hCdef, Submodule.mem_comap, hJdef]
      exact Ideal.mem_sup_left h1
    · rintro x ⟨f, rfl⟩
      rw [hCdef, Submodule.mem_comap, hJdef, hμcoe f]
      refine Ideal.mem_sup_right ?_
      rw [Ideal.mem_span_singleton']
      exact ⟨(f : MR N), by rw [mul_comm]⟩
    · intro x hx
      have hxJ : (x : MR N) ∈ J := by
        have h2 := hx; rw [hCdef, Submodule.mem_comap] at h2; exact h2
      rw [hJdef, Submodule.mem_sup] at hxJ
      obtain ⟨y, hyI, z, hzP, hyz⟩ := hxJ
      rw [Ideal.mem_span_singleton'] at hzP
      obtain ⟨a, ha⟩ := hzP
      have hxa : (x : MR N) = y + P * a := by rw [← hyz, ← ha]; ring
      have hxhom : (x : MR N).IsWeightedHomogeneous (mdeg N) (t • D) := by
        have h2 : (x : MR N) ∈ homPiece N (t • D) := by simpa [hAdef] using x.2
        exact h2
      have hself : MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) (x : MR N) =
          (x : MR N) := MvPolynomial.weightedHomogeneousComponent_eq_self hxhom
      have hcomp : MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) (P * a) =
          P * MvPolynomial.weightedHomogeneousComponent (mdeg N) ((t - 1) • D) a := by
        have h := weightedHomogeneousComponent_mul_of_mem hP a ((t - 1) • D)
        rwa [hdeg] at h
      have hdecomp : (x : MR N) =
          MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) y +
            P * MvPolynomial.weightedHomogeneousComponent (mdeg N) ((t - 1) • D) a := by
        rw [← hself, hxa, map_add, hcomp]
      have hcyM : MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) y ∈ A :=
        MvPolynomial.weightedHomogeneousComponent_mem (mdeg N) y (t • D)
      have hcaM : MvPolynomial.weightedHomogeneousComponent (mdeg N) ((t - 1) • D) a ∈ B :=
        MvPolynomial.weightedHomogeneousComponent_mem (mdeg N) a ((t - 1) • D)
      have hux : (⟨MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) y, hcyM⟩ : ↥A) ∈ X := by
        rw [hXdef, Submodule.mem_comap]
        exact hI y hyI (t • D)
      have hwrange : μ ⟨MvPolynomial.weightedHomogeneousComponent (mdeg N) ((t - 1) • D) a, hcaM⟩
          ∈ μ.range := ⟨_, rfl⟩
      have hsum : (⟨MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) y, hcyM⟩ : ↥A) +
          μ ⟨MvPolynomial.weightedHomogeneousComponent (mdeg N) ((t - 1) • D) a, hcaM⟩ = x := by
        refine Subtype.ext ?_
        show MvPolynomial.weightedHomogeneousComponent (mdeg N) (t • D) y +
            P * MvPolynomial.weightedHomogeneousComponent (mdeg N) ((t - 1) • D) a = (x : MR N)
        exact hdecomp.symm
      exact Submodule.mem_sup.mpr ⟨_, hux, _, hwrange, hsum⟩
  -- dimension count
  haveI hAq : Module.Finite ℂ (↥A ⧸ X) :=
    Module.Finite.of_surjective X.mkQ (Submodule.mkQ_surjective X)
  have h1 := Submodule.finrank_quotient_add_finrank (M := ↥A ⧸ X) ν.range
  have h2 := LinearMap.finrank_range_add_finrank_ker ν
  have h3 : Module.finrank ℂ (↥B ⧸ Y) = Module.finrank ℂ ↥B - Module.finrank ℂ ↥Y :=
    Submodule.finrank_quotient Y
  have h4 : Module.finrank ℂ ↥Y ≤ Module.finrank ℂ ↥B := by
    have h := Submodule.finrank_mono (le_top : Y ≤ (⊤ : Submodule ℂ ↥B))
    rwa [finrank_top] at h
  have hrange : Submodule.map X.mkQ μ.range = ν.range := by
    rw [show ν = X.mkQ.comp μ from rfl, LinearMap.range_comp]
  have h5 : Module.finrank ℂ ((↥A ⧸ X) ⧸ ν.range) = Module.finrank ℂ (↥A ⧸ C) := by
    rw [← hrange, ← hsup]
    exact (Submodule.quotientQuotientEquivQuotientSup X μ.range).finrank_eq
  have hrayI : rayHilb N D I t = Module.finrank ℂ (↥A ⧸ X) := by
    rw [rayHilb, ← hAdef, ← hXdef]
  have hrayJ : rayHilb N D (I ⊔ Ideal.span {P}) t = Module.finrank ℂ (↥A ⧸ C) := by
    rw [rayHilb, ← hAdef, ← hCdef]
  have hrayB : rayHilb N D I (t - 1) = Module.finrank ℂ (↥B ⧸ Y) := by
    rw [rayHilb, ← hBdef, ← hYdef]
  rw [hrayI, hrayJ, hrayB, hker] at *
  omega

/-- Block A3a (Philippon 1986, 3.1 at `d = D`). Cutting by a non-zerodivisor `P` of multidegree
exactly `D` lowers the ray dimension by one and keeps `H(·; D)`: from the exact sequence
`0 → (R/I)_{(t-1)D} → (R/I)_{tD} → (R/(I,P))_{tD} → 0`. -/
theorem rayDeg_hyperplane {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) (P : MR N) (hP : P ∈ homPiece N D)
    (hreg : ∀ f, P * f ∈ I → f ∈ I) (hne : rayPoly N D I ≠ 0) (hpos : 1 ≤ rayDim N D I) :
    rayDim N D (I ⊔ Ideal.span {P}) + 1 = rayDim N D I ∧
      rayDeg N D (I ⊔ Ideal.span {P}) = rayDeg N D I := by
  have hIex : ∃ q : Polynomial ℚ, IsRayPoly N D I q := by
    by_contra h
    exact hne (by rw [rayPoly, dif_neg h])
  set q : Polynomial ℚ := rayPoly N D I with hqdef
  have hq : IsRayPoly N D I q := by
    rw [hqdef, rayPoly, dif_pos hIex]
    exact Classical.choose_spec hIex
  have hd : 1 ≤ q.natDegree := hpos
  set p : Polynomial ℚ := q - q.comp (Polynomial.X - Polynomial.C 1) with hpdef
  -- `p` is the ray Hilbert polynomial of `I ⊔ (P)`
  have hp : IsRayPoly N D (I ⊔ Ideal.span {P}) p := by
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hq
    rw [IsRayPoly]
    filter_upwards [Filter.eventually_ge_atTop (max T 1 + 1)] with t ht
    have ht1 : 1 ≤ t := by omega
    have hcut := bwLocal613_rayHilb_cut_one D I hI P hP hreg t ht1
    have h1 : (rayHilb N D I t : ℚ) = q.eval (t : ℚ) := hT t (by omega)
    have h2 : (rayHilb N D I (t - 1) : ℚ) = q.eval ((t - 1 : ℕ) : ℚ) := hT (t - 1) (by omega)
    have h4 : (rayHilb N D (I ⊔ Ideal.span {P}) t : ℚ) =
        (rayHilb N D I t : ℚ) - (rayHilb N D I (t - 1) : ℚ) := by
      have hcast : ((rayHilb N D I t : ℕ) : ℚ) =
          ((rayHilb N D (I ⊔ Ideal.span {P}) t : ℕ) : ℚ) +
            ((rayHilb N D I (t - 1) : ℕ) : ℚ) := by rw [hcut, Nat.cast_add]
      linarith
    have hpval : p.eval (t : ℚ) = q.eval (t : ℚ) - q.eval ((t - 1 : ℕ) : ℚ) := by
      have hev : (q.comp (Polynomial.X - Polynomial.C 1)).eval (t : ℚ) =
          q.eval ((t - 1 : ℕ) : ℚ) := by
        rw [Polynomial.eval_comp]
        congr 1
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [Nat.cast_sub ht1]
        norm_num
      rw [hpdef, Polynomial.eval_sub, hev]
    rw [hpval, h4, h1, h2]
  have hJpoly : rayPoly N D (I ⊔ Ideal.span {P}) = p := rayPoly_eq hp
  have hpd := poly_sub_comp_one q hd
  constructor
  · have hdimI : rayDim N D I = q.natDegree := by rw [rayDim, ← hqdef]
    have hdimJ : rayDim N D (I ⊔ Ideal.span {P}) = p.natDegree := by rw [rayDim, hJpoly]
    rw [hdimJ, hdimI, hpd.1]
    omega
  · rw [rayDeg, hJpoly, rayDeg, ← hqdef, hpd.1, hpd.2]
    have hnat : q.natDegree.factorial = q.natDegree * (q.natDegree - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hd]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hd]
    have hfc : (q.natDegree.factorial : ℚ) =
        (q.natDegree : ℚ) * ((q.natDegree - 1).factorial : ℚ) := by
      rw [hnat, Nat.cast_mul]
    rw [hfc]
    ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayDegAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary facts about the multigraded pieces `pieceZ`

Small technical facts used by `Work.BW.rayDeg_additive` and by the lemmas delegated around it:
the pieces of negative multidegree vanish, the pieces are finite-dimensional, and `hilbIdeal` is
antitone in the ideal.
-/

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-- Every coordinate of the weight of a monomial with respect to `wZ` is nonnegative. -/
theorem weight_wZ_apply_nonneg (N : ℕ) (d : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    0 ≤ Finsupp.weight (wZ N) d i := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f haf hb ih =>
      rw [map_add, Finsupp.weight_single, Finsupp.add_apply]
      refine add_nonneg ?_ ih
      rw [Finsupp.smul_apply, wZ, Finsupp.single_apply]
      refine nsmul_nonneg ?_ b
      split_ifs <;> norm_num

private theorem bwLocal614_castF_add_aux {N : ℕ} (x y : Fin (N + 1) →₀ ℕ) :
    castF (x + y) = castF x + castF y := by
  ext i; simp [castF_apply]

private theorem bwLocal614_castF_nsmul_aux {N : ℕ} (k : ℕ) (x : Fin (N + 1) →₀ ℕ) :
    castF (k • x) = k • castF x := by
  ext i; simp [castF_apply]

private theorem bwLocal614_castF_single_aux {N : ℕ} (i : Fin (N + 1)) (k : ℕ) :
    castF (Finsupp.single i k) = Finsupp.single i (k : ℤ) := by
  ext j
  by_cases h : i = j
  · subst h; simp [castF_apply]
  · rw [castF_apply, Finsupp.single_eq_of_ne (Ne.symm h)]
    simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private theorem bwLocal614_castF_zero_aux {N : ℕ} : castF (0 : Fin (N + 1) →₀ ℕ) = 0 := by
  ext i; simp [castF_apply]

private theorem bwLocal614_weight_mdeg_eq_aux (N : ℕ) (s : Fin (N + 1) × Fin 2 →₀ ℕ) :
    castF (Finsupp.weight (mdeg N) s) = Finsupp.weight (wZ N) s := by
  induction s using Finsupp.induction with
  | zero => simp [bwLocal614_castF_zero_aux]
  | single_add a b f haf hb ih =>
      have h1 : Finsupp.weight (mdeg N) (Finsupp.single a b + f)
          = b • mdeg N a + Finsupp.weight (mdeg N) f := by
        rw [map_add, Finsupp.weight_single]
      have h2 : Finsupp.weight (wZ N) (Finsupp.single a b + f)
          = b • wZ N a + Finsupp.weight (wZ N) f := by
        rw [map_add, Finsupp.weight_single]
      rw [h1, h2, bwLocal614_castF_add_aux, bwLocal614_castF_nsmul_aux, ih]
      congr 1
      simp [mdeg, wZ, bwLocal614_castF_single_aux]

private theorem bwLocal614_homPiece_eq_pieceZ_aux (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    homPiece N d = pieceZ N (castF d) := by
  ext p
  simp only [homPiece, pieceZ, MvPolynomial.mem_weightedHomogeneousSubmodule]
  constructor
  · intro h s hs
    rw [← bwLocal614_weight_mdeg_eq_aux, h hs]
  · intro h s hs
    have h' := h hs
    rw [← bwLocal614_weight_mdeg_eq_aux] at h'
    have h'' : ∀ i, ((Finsupp.weight (mdeg N) s) i : ℤ) = (d i : ℤ) := by
      intro i
      have := congrArg (fun f : Fin (N + 1) →₀ ℤ => f i) h'
      simpa [castF_apply] using this
    ext i
    exact Int.ofNat.inj (h'' i)

/-- The piece of negative multidegree vanishes. -/
private theorem bwLocal614_pieceZ_eq_bot_of_neg (N : ℕ) (u : Fin (N + 1) →₀ ℤ) (h : ∃ i, u i < 0) :
    pieceZ N u = ⊥ := by
  obtain ⟨i, hi⟩ := h
  rw [Submodule.eq_bot_iff]
  intro q hq
  rw [mem_pieceZ] at hq
  ext d
  by_contra hd
  have h1 : 0 ≤ (Finsupp.weight (wZ N) d) i := weight_wZ_apply_nonneg N d i
  rw [hq hd] at h1
  omega

private noncomputable def bwLocal614_toNatF_aux {N : ℕ} (u : Fin (N + 1) →₀ ℤ) : Fin (N + 1) →₀ ℕ :=
  u.mapRange Int.toNat (by simp)

private theorem bwLocal614_castF_toNatF_aux {N : ℕ} (u : Fin (N + 1) →₀ ℤ) (h : ∀ i, 0 ≤ u i) :
    castF (bwLocal614_toNatF_aux u) = u := by
  ext i
  simp only [castF_apply, bwLocal614_toNatF_aux, Finsupp.mapRange_apply]
  exact Int.toNat_of_nonneg (h i)

/-- Every multigraded piece of the coordinate ring is finite-dimensional over `ℂ`. -/
theorem moduleFinite_pieceZ (N : ℕ) (u : Fin (N + 1) →₀ ℤ) :
    Module.Finite ℂ ↥(pieceZ N u) := by
  by_cases h : ∃ i, u i < 0
  · rw [bwLocal614_pieceZ_eq_bot_of_neg N u h]
    infer_instance
  · push_neg at h
    rw [← bwLocal614_castF_toNatF_aux u h, ← bwLocal614_homPiece_eq_pieceZ_aux, homPiece]
    exact rayHilb_finite N (bwLocal614_toNatF_aux u)

theorem finrank_quotient_le_of_le {M : Type*} [AddCommGroup M] [Module ℂ M]
    {p q : Submodule ℂ M} (h : p ≤ q) [Module.Finite ℂ M] :
    Module.finrank ℂ (M ⧸ q) ≤ Module.finrank ℂ (M ⧸ p) := by
  haveI : Module.Finite ℂ ↥q :=
    Module.Finite.of_injective (Submodule.subtype q) (Submodule.subtype_injective q)
  have h1 : Module.finrank ℂ (M ⧸ p) + Module.finrank ℂ p = Module.finrank ℂ M :=
    Submodule.finrank_quotient_add_finrank p
  have h2 : Module.finrank ℂ (M ⧸ q) + Module.finrank ℂ q = Module.finrank ℂ M :=
    Submodule.finrank_quotient_add_finrank q
  have h3 : Module.finrank ℂ p ≤ Module.finrank ℂ q := Submodule.finrank_mono h
  omega

/-- `hilbIdeal` is antitone in the ideal. -/
theorem hilbIdeal_anti (N : ℕ) {J₁ J₂ : Ideal (MR N)} (h : J₁ ≤ J₂) (u : Fin (N + 1) →₀ ℤ) :
    hilbIdeal N J₂ u ≤ hilbIdeal N J₁ u := by
  haveI := moduleFinite_pieceZ N u
  refine finrank_quotient_le_of_le ?_
  intro x hx
  exact h hx

end Work.BW

end

/- SOURCE: Submission.Work.BW.leadingCoeff_le_of_eventually_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A polynomial over `ℚ` whose leading coefficient is negative is eventually
negative on the natural numbers. -/
lemma eventually_eval_neg_of_leadingCoeff_neg {f : Polynomial ℚ} (hf : f.leadingCoeff < 0) :
    ∀ᶠ n : ℕ in Filter.atTop, f.eval (n : ℚ) < 0 := by
  rcases lt_or_ge 0 f.degree with hdeg | hdeg
  · have htend : Filter.Tendsto (fun x : ℚ => f.eval x) Filter.atTop Filter.atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos f hdeg (le_of_lt hf)
    exact (htend.comp tendsto_natCast_atTop_atTop).eventually (Filter.Iio_mem_atBot (0 : ℚ))
  · have hle : f.degree ≤ 0 := hdeg
    have hnat : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
    have hC : f = Polynomial.C f.leadingCoeff := by
      conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hle]
      rw [← hnat, Polynomial.coeff_natDegree]
    refine Filter.Eventually.of_forall fun n => ?_
    rw [hC, Polynomial.eval_C]
    exact hf

theorem leadingCoeff_le_of_eventually_le {p q : Polynomial ℚ}
    (hd : p.natDegree = q.natDegree)
    (h : ∀ᶠ n : ℕ in Filter.atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ)) :
    p.leadingCoeff ≤ q.leadingCoeff := by
  by_contra hcon
  rw [not_le] at hcon
  -- hcon : q.leadingCoeff < p.leadingCoeff
  have hcoeff : (q - p).coeff p.natDegree = q.leadingCoeff - p.leadingCoeff := by
    rw [Polynomial.coeff_sub]
    rw [show q.coeff p.natDegree = q.leadingCoeff by rw [hd, Polynomial.coeff_natDegree]]
    rw [Polynomial.coeff_natDegree]
  have hcoeff_ne : (q - p).coeff p.natDegree ≠ 0 := by
    rw [hcoeff]
    exact sub_ne_zero.mpr (ne_of_gt hcon).symm
  have hnatdeg_le : (q - p).natDegree ≤ p.natDegree := by
    simpa [← hd, max_self] using Polynomial.natDegree_sub_le q p
  have hnatdeg_ge : p.natDegree ≤ (q - p).natDegree := by
    by_contra hc
    rw [not_le] at hc
    exact hcoeff_ne (Polynomial.coeff_eq_zero_of_natDegree_lt hc)
  have hnatdeg : (q - p).natDegree = p.natDegree := le_antisymm hnatdeg_le hnatdeg_ge
  have hflc : (q - p).leadingCoeff < 0 := by
    rw [← Polynomial.coeff_natDegree, hnatdeg, hcoeff]
    linarith
  have h_event : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ (q - p).eval (n : ℚ) := by
    filter_upwards [h] with n hn
    simp only [Polynomial.eval_sub]
    linarith
  have hkey := eventually_eval_neg_of_leadingCoeff_neg hflc
  have hcontra : ∀ᶠ n : ℕ in Filter.atTop, False := by
    filter_upwards [hkey, h_event] with n hn hn'
    exact absurd hn' (not_le.mpr hn)
  exact hcontra.exists.elim fun _ hf => hf

end Work.BW

end

/- SOURCE: Submission.Work.BW.sandwich_poly -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Evaluating the shift `p(X + c)` at `x` gives `p(x + c)`. -/
private lemma bwLocal616_eval_comp_X_add_C (p : Polynomial ℚ) (c x : ℚ) :
    (p.comp (Polynomial.X + Polynomial.C c)).eval x = p.eval (x + c) := by
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

/-- The shift `X ↦ X + c` (with `c` a constant) does not change the `natDegree`. -/
private lemma bwLocal616_natDegree_comp_X_add_C (p : Polynomial ℚ) (c : ℚ) :
    (p.comp (Polynomial.X + Polynomial.C c)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

/-- The shift `X ↦ X + c` (with `c` a constant) does not change the leading coefficient, because
`X + C c` is monic of degree `1`. -/
private lemma bwLocal616_leadingCoeff_comp_X_add_C (p : Polynomial ℚ) (c : ℚ) :
    (p.comp (Polynomial.X + Polynomial.C c)).leadingCoeff = p.leadingCoeff := by
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; norm_num),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]

/-- Squeeze bound for polynomials: if a nonnegative function of `t` is eventually the polynomial `p`,
and the polynomial `q` is squeezed between `p` and the `k`-shift of `p`, then `p` and `q` have the
same degree and the same leading coefficient. (Used with `p` and `q` the eventual polynomials of a
ray Hilbert function and of its shift.)

Suggested route: the sign of a nonzero polynomial at `+∞` is the sign of its leading coefficient
(`Polynomial.tendsto_atTop_iff_leadingCoeff_nonneg`, `Polynomial.tendsto_atBot_iff_leadingCoeff_nonpos`,
composed with `tendsto_natCast_atTop_atTop`), so a polynomial that is eventually `≥ 0` on `ℕ` has
nonnegative leading coefficient. Writing `r` for `q - p` and `s` for `p(·+k) - q`, both are
eventually nonnegative, so both have nonnegative leading coefficients. If `natDegree p < natDegree q`
then the coefficient of `X ^ natDegree q` in `r` is `q.leadingCoeff` and in `s` is `-q.leadingCoeff`,
whence `q.leadingCoeff = 0`, contradicting `q ≠ 0`; the case `natDegree q < natDegree p` is similar
(using `hp0`, i.e. `p ≥ 0` eventually, to rule out a negative leading coefficient for `p`). Hence the
degrees agree, and comparing the coefficients of `X ^ natDegree p` in `r` and `s` gives
`q.leadingCoeff = p.leadingCoeff`. -/
theorem sandwich_poly {p q : Polynomial ℚ} {k : ℕ}
    (hp0 : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ p.eval (t : ℚ))
    (h1 : ∀ᶠ t : ℕ in Filter.atTop, p.eval (t : ℚ) ≤ q.eval (t : ℚ))
    (h2 : ∀ᶠ t : ℕ in Filter.atTop, q.eval (t : ℚ) ≤ p.eval ((t + k : ℕ) : ℚ)) :
    p.natDegree = q.natDegree ∧ p.leadingCoeff = q.leadingCoeff := by
  -- `P` is the shifted polynomial `p(X + k)`.
  set P : Polynomial ℚ := p.comp (Polynomial.X + Polynomial.C (k : ℚ)) with hPdef
  have hPeval : ∀ t : ℕ, P.eval (t : ℚ) = p.eval ((t + k : ℕ) : ℚ) := by
    intro t
    rw [hPdef, bwLocal616_eval_comp_X_add_C, Nat.cast_add]
  have hPdeg : P.natDegree = p.natDegree := by rw [hPdef, bwLocal616_natDegree_comp_X_add_C]
  have hPlead : P.leadingCoeff = p.leadingCoeff := by rw [hPdef, bwLocal616_leadingCoeff_comp_X_add_C]
  -- `q` is eventually nonnegative, being squeezed above `p ≥ 0`.
  have hq0 : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ q.eval (t : ℚ) := by
    filter_upwards [hp0, h1] with t ht0 ht1
    linarith
  -- `q` is eventually at most the shift `P`.
  have hqP : ∀ᶠ t : ℕ in Filter.atTop, q.eval (t : ℚ) ≤ P.eval (t : ℚ) := by
    filter_upwards [h2] with t ht
    rw [hPeval t]
    exact ht
  -- Degrees: `p ≤ q` and `q ≤ p(X+k)`, both bounded below by `0`, force equal `natDegree`.
  have hpq_deg : p.natDegree ≤ q.natDegree := poly_natDegree_eventually_le h1 hp0
  have hqp_deg : q.natDegree ≤ p.natDegree := by
    have h := poly_natDegree_eventually_le hqP hq0
    rwa [hPdeg] at h
  have hdeg_eq : p.natDegree = q.natDegree := le_antisymm hpq_deg hqp_deg
  -- Leading coefficients: comparing with `q` from below gives `p.lc ≤ q.lc`, and comparing `q`
  -- with the shift `P` (same leading coefficient as `p`) gives `q.lc ≤ p.lc`.
  have hlc1 : p.leadingCoeff ≤ q.leadingCoeff := leadingCoeff_le_of_eventually_le hdeg_eq h1
  have hlc2 : q.leadingCoeff ≤ p.leadingCoeff := by
    have h := leadingCoeff_le_of_eventually_le (p := q) (q := P) ?_ hqP
    · rwa [hPlead] at h
    · rw [hPdeg, hdeg_eq]
  exact ⟨hdeg_eq, le_antisymm hlc1 hlc2⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.HilbSerreDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary definitions and linear-algebra lemmas for the multigraded Hilbert–Serre theorem

This file collects the general (definition-independent) linear algebra used by the induction in
`Submission/Work/BW/hilb_serre_poly.lean`, together with the definitions of the pieces appearing
in the inductive step: the quotient by `X x • ⊤` and the kernel of multiplication by `X x`.
-/

namespace Work.BW

open MvPolynomial
open scoped Pointwise

/-- If `A` is an internal direct sum decomposition of `M` and `B i ≤ A i` for all `i`, then the
images of the `A i` in the quotient by `⨆ i, B i` form an internal direct sum decomposition. -/
theorem isInternal_map_mkQ {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (A B : ι → Submodule R M) (hBA : ∀ i, B i ≤ A i)
    (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal (fun i => (A i).map (Submodule.mkQ (⨆ j, B j))) := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0
    have hchoice : ∀ i : ι, ∃ a : M, i ∈ s → (a ∈ A i ∧ Submodule.mkQ (⨆ j, B j) a = v i) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨a, ha, hae⟩ := Submodule.mem_map.mp (hv i hi)
        exact ⟨a, fun _ => ⟨ha, hae⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose a ha using hchoice
    have hsum : Submodule.mkQ (⨆ j, B j) (∑ i ∈ s, a i) = 0 := by
      rw [map_sum]
      rw [Finset.sum_congr rfl (fun i hi => (ha i hi).2), hv0]
    have hmem : ∑ i ∈ s, a i ∈ (⨆ j, B j) := by
      have h := LinearMap.mem_ker.mpr hsum
      rwa [Submodule.ker_mkQ] at h
    obtain ⟨f, hfmem, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp B (∑ i ∈ s, a i)).mp hmem
    have hfs : f.sum (fun _ x => x) = ∑ z ∈ f.support, f z := rfl
    have hzero : ∑ z ∈ s ∪ f.support, ((if z ∈ s then a z else 0) - f z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem]
      have h1 : ∑ z ∈ (s ∪ f.support) ∩ s, a z = ∑ z ∈ s, a z := by
        congr 1
        exact Finset.inter_eq_right.mpr Finset.subset_union_left
      have h2 : ∑ z ∈ s ∪ f.support, f z = ∑ z ∈ f.support, f z := by
        refine (Finset.sum_subset (s₁ := f.support) (s₂ := s ∪ f.support)
          Finset.subset_union_right (fun z hz hzn => ?_)).symm
        rwa [Finsupp.notMem_support_iff] at hzn
      rw [h1, h2, ← hfs, hfsum, sub_self]
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero A).mp hA.submodule_iSupIndep
    have hmemA : ∀ z ∈ s ∪ f.support, ((if z ∈ s then a z else 0) - f z) ∈ A z := by
      intro z _
      by_cases hzs : z ∈ s
      · rw [if_pos hzs]
        exact (A z).sub_mem (ha z hzs).1 (hBA z (hfmem z))
      · rw [if_neg hzs]
        simpa using (A z).neg_mem (hBA z (hfmem z))
    have hkey := hind (s ∪ f.support) (fun z => (if z ∈ s then a z else 0) - f z) hmemA hzero
    intro i hi
    have hzi := hkey i (Finset.mem_union_left _ hi)
    rw [if_pos hi, sub_eq_zero] at hzi
    rw [← (ha i hi).2, hzi]
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.mem_iSup_of_mem i (hfmem i)
  · rw [← Submodule.map_iSup, hA.submodule_iSup_eq_top, Submodule.map_top, Submodule.range_mkQ]

/-- The kernel of a degree-shifting endomorphism of an internally decomposed module is again
internally decomposed, after shifting the index by a bijection `τ`. -/
theorem isInternal_ker {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (A : ι → Submodule R M) (hA : DirectSum.IsInternal A)
    (φ : M →ₗ[R] M) (τ : ι ≃ ι) (hφ : ∀ i, A (τ i) ≤ Submodule.comap φ (A i)) :
    DirectSum.IsInternal (fun i => (A (τ i)).comap φ.ker.subtype) := by
  classical
  have hAi : iSupIndep (fun i => A (τ i)) := hA.submodule_iSupIndep.comp τ.injective
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hAi
    have hvM : ∑ i ∈ s, (v i : M) = 0 := by
      have h := congrArg (fun k : φ.ker => (k : M)) hv0
      simpa [Submodule.coe_sum] using h
    have hmem : ∀ i ∈ s, (v i : M) ∈ A (τ i) := by
      intro i hi
      have hi' := hv i hi
      rw [Submodule.mem_comap] at hi'
      simpa using hi'
    have hzero := hAi s (fun i => (v i : M)) hmem hvM
    intro i hi
    exact Subtype.ext (by simpa using hzero i hi)
  · rw [eq_top_iff]
    intro k _
    have hk : (k : M) ∈ (⨆ i, A (τ i)) := by
      rw [Equiv.iSup_comp (e := τ) (g := A), hA.submodule_iSup_eq_top]
      trivial
    obtain ⟨f, hfmem, hfsum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp (fun i => A (τ i)) (k : M)).mp hk
    have hfs : f.sum (fun _ x => x) = ∑ i ∈ f.support, f i := rfl
    have hksum : ∑ i ∈ f.support, f i = (k : M) := by
      rw [← hfs]; exact hfsum
    have hφk : φ (k : M) = 0 := LinearMap.mem_ker.mp k.2
    have hsumφ : ∑ i ∈ f.support, φ (f i) = 0 := by
      rw [← map_sum, hksum, hφk]
    have hkerf : ∀ i ∈ f.support, φ (f i) = 0 :=
      ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero A).mp hA.submodule_iSupIndep)
        f.support (fun i => φ (f i)) (fun i hi => hφ i (hfmem i)) hsumφ
    let g : ι → φ.ker := fun i => if h : i ∈ f.support then ⟨f i, hkerf i h⟩ else 0
    have hg_mem : ∀ i ∈ f.support, g i ∈ (⨆ i, (A (τ i)).comap φ.ker.subtype) := by
      intro i hi
      simp only [g, dif_pos hi]
      exact Submodule.mem_iSup_of_mem i (by rw [Submodule.mem_comap]; exact hfmem i)
    have hsum_mem := Submodule.sum_mem (⨆ i, (A (τ i)).comap φ.ker.subtype) hg_mem
    have hk_eq : k = ∑ i ∈ f.support, g i := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      rw [show (∑ i ∈ f.support, (g i : M)) = ∑ i ∈ f.support, f i from
        Finset.sum_congr rfl (fun i hi => by simp only [g, dif_pos hi])]
      exact hksum.symm
    rw [hk_eq]
    exact hsum_mem

/-- If `B i ≤ A i` for all `i` and the `A i` are independent, then the `i`-th piece is exactly the
part of `A i` lying in the span of all the `B j`. -/
theorem iSupIndep_inf_iSup_eq {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (A B : ι → Submodule R M) (hB : ∀ i, B i ≤ A i)
    (hA : iSupIndep A) (i : ι) : A i ⊓ (⨆ j, B j) = B i := by
  classical
  refine le_antisymm ?_ (le_inf (hB i) (le_iSup B i))
  intro x hx
  obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
  obtain ⟨f, hfmem, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp B x).mp hxB
  have hfs : f.sum (fun _ y => y) = ∑ j ∈ f.support, f j := rfl
  have hsumx : ∑ j ∈ f.support, f j = x := by rw [← hfs]; exact hfsum
  have hsum_f : ∑ j ∈ insert i f.support, f j = x := by
    by_cases hi : i ∈ f.support
    · rw [Finset.insert_eq_of_mem hi]; exact hsumx
    · rw [Finset.sum_insert hi, Finsupp.notMem_support_iff.mp hi, zero_add]; exact hsumx
  have hzero : ∑ j ∈ insert i f.support, ((if j = i then x else 0) - f j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self i f.support),
      hsum_f, sub_self]
  have hmemA : ∀ j ∈ insert i f.support, ((if j = i then x else 0) - f j) ∈ A j := by
    intro j _
    by_cases hji : j = i
    · rw [if_pos hji, hji]
      exact (A i).sub_mem hxA (hB i (hfmem i))
    · rw [if_neg hji]
      simpa using (A j).neg_mem (hB j (hfmem j))
  have hkey := ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero A).mp hA) (insert i f.support)
    (fun j => (if j = i then x else 0) - f j) hmemA hzero
  have hi := hkey i (Finset.mem_insert_self i f.support)
  rw [if_pos rfl, sub_eq_zero] at hi
  rw [hi]
  exact hfmem i

/-- In a finite-dimensional module, an internal direct sum decomposition has only finitely many
non-zero pieces. -/
theorem setOf_ne_bot_finite {ι K V : Type*} [DecidableEq ι] [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : ι → Submodule K V) (hA : DirectSum.IsInternal A) :
    {i | A i ≠ ⊥}.Finite := by
  classical
  let b := Module.finBasis K V
  have hb : ∀ v : Fin (Module.finrank K V), (b v) ∈ (⨆ i, A i) := by
    intro v
    rw [hA.submodule_iSup_eq_top]; trivial
  choose s hs using fun v => (Submodule.mem_iSup_iff_exists_finset).mp (hb v)
  let T : Finset ι := Finset.univ.biUnion s
  have hT : ∀ v, s v ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (s := Finset.univ) (u := s) (Finset.mem_univ v)
  have hspanT : (⨆ i ∈ T, A i) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro v ⟨j, rfl⟩
    exact (SetLike.le_def.mp (biSup_mono (fun i hi => hT j hi))) (hs j)
  have hTbot : ∀ i, i ∉ T → A i = ⊥ := by
    intro i hi
    have h1 : A i ≤ ⨆ j ∈ T, A j := by rw [hspanT]; exact le_top
    have h2 : Disjoint (A i) (⨆ j, ⨆ (_ : j ≠ i), A j) :=
      iSupIndep_def.mp hA.submodule_iSupIndep i
    have h3 : ⨆ j ∈ T, A j ≤ ⨆ j, ⨆ (_ : j ≠ i), A j :=
      biSup_mono (fun j hj hji => hi (hji ▸ hj))
    have h4 : A i ≤ ⊥ := le_trans (le_inf le_rfl (le_trans h1 h3))
      (disjoint_iff_inf_le.mp h2)
    exact bot_unique h4
  exact Set.Finite.subset T.finite_toSet (fun i hi => by
    by_contra hmem
    exact hi (hTbot i hmem))

namespace HilbSerre

/-- The `ℕ`-valued version of a multidegree. -/
noncomputable def toNatF {N : ℕ} (u : Fin (N + 1) →₀ ℤ) : Fin (N + 1) →₀ ℕ :=
  u.mapRange Int.toNat (by simp)

@[simp]
theorem toNatF_apply {N : ℕ} (u : Fin (N + 1) →₀ ℤ) (i : Fin (N + 1)) :
    toNatF u i = (u i).toNat := rfl

/-- `toNatF` is a left inverse to `castF` on non-negative multidegrees. -/
theorem castF_toNatF {N : ℕ} (u : Fin (N + 1) →₀ ℤ) (h : ∀ i, 0 ≤ u i) :
    castF (toNatF u) = u := by
  ext i
  rw [castF_apply, toNatF_apply, Int.toNat_of_nonneg (h i)]

theorem toNatF_castF {N : ℕ} (D : Fin (N + 1) →₀ ℕ) : toNatF (castF D) = D := by
  ext i
  rw [toNatF_apply, castF_apply, Int.toNat_natCast]

/-- The submodule `X x • ⊤` of `M`. -/
noncomputable def Xsub (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    (x : Fin (N + 1) × Fin 2) : Submodule (MR N) M := (MvPolynomial.X x : MR N) • ⊤

/-- The pieces of the quotient `M ⧸ (X x • ⊤)`. -/
noncomputable def quoPiece (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (x : Fin (N + 1) × Fin 2) (u : Fin (N + 1) →₀ ℤ) : Submodule ℂ (M ⧸ Xsub N M x) :=
  (piece u).map (Submodule.mkQ (Xsub N M x) : M →ₗ[ℂ] (M ⧸ Xsub N M x))

/-- Multiplication by `X x` as an `MR N`-linear endomorphism of `M`. -/
noncomputable def mulX (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    (x : Fin (N + 1) × Fin 2) : M →ₗ[MR N] M := LinearMap.lsmul (MR N) M (MvPolynomial.X x)

/-- The pieces of the kernel of multiplication by `X x`. -/
noncomputable def kerPiece (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (x : Fin (N + 1) × Fin 2) (u : Fin (N + 1) →₀ ℤ) :
    Submodule ℂ (LinearMap.ker (mulX N M x)) :=
  (piece (u - wZ N x)).comap ((LinearMap.ker (mulX N M x)).subtype : LinearMap.ker (mulX N M x) →ₗ[ℂ] M)

end HilbSerre

end Work.BW

end

/- SOURCE: Submission.Work.BW.HilbStep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The inductive step of the multigraded Hilbert–Serre theorem

This file proves the induction in `hilb_serre_poly` by running the standard exact-sequence
argument on the quotient by `X x • ⊤` and the kernel of multiplication by `X x`.  The three
"external" ingredients (the empty case, the induced gradings, and the rank–nullity identity) are
taken as hypotheses so that they can be proved independently.
-/

namespace Work.BW

open MvPolynomial
open scoped Pointwise

universe u

/-- The image of a finite-dimensional submodule under a linear map is finite-dimensional. -/
theorem finiteDimensional_map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M →ₗ[ℂ] N) (S : Submodule ℂ M) [FiniteDimensional ℂ ↥S] :
    FiniteDimensional ℂ ↥(S.map f) := by
  let g : ↥S →ₗ[ℂ] ↥(S.map f) :=
    { toFun := fun s => ⟨f s.1, Submodule.mem_map_of_mem s.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  exact FiniteDimensional.of_surjective g (by
    rintro ⟨y, hy⟩
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩)

/-- `T` comapped along the subtype of `K` is finite-dimensional when `T` is. -/
theorem finiteDimensional_comap_subtype {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M]
    (K : Submodule (MR N) M) (T : Submodule ℂ M) [FiniteDimensional ℂ ↥T] :
    FiniteDimensional ℂ ↥(T.comap (K.subtype : K →ₗ[ℂ] M)) := by
  let g : ↥(T.comap (K.subtype : K →ₗ[ℂ] M)) →ₗ[ℂ] ↥T :=
    { toFun := fun k => ⟨(k.1 : M), by
        have h := Submodule.mem_comap.mp k.2
        simpa using h⟩
      map_add' := fun a b => by ext; rfl
      map_smul' := fun c a => by ext; rfl }
  exact FiniteDimensional.of_injective g (by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥T => (x : M)) h)))

/-- Cardinality of a filtered insert. -/
theorem card_filter_insert {α : Type*} [DecidableEq α] (s : Finset α) (x : α) (hx : x ∉ s)
    (p : α → Prop) [DecidablePred p] :
    ((insert x s).filter p).card = (s.filter p).card + (if p x then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases hp : p x
  · have hmem : x ∉ s.filter p := by
      rw [Finset.mem_filter]
      rintro ⟨h, -⟩
      exact hx h
    rw [if_pos hp, Finset.card_insert_of_notMem hmem, if_pos hp]
  · rw [if_neg hp, if_neg hp, Nat.add_zero]

theorem hilb_serre_step (N : ℕ)
    (h_empty : ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
      [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
      (hg : IsGrading N piece) (hfin : Module.Finite (MR N) M)
      (hfd : ∀ u, Module.Finite ℂ ↥(piece u))
      (h : ∀ v : Fin (N + 1) × Fin 2, ∀ m : M, (MvPolynomial.X v : MR N) • m = 0),
      ∃ P : MvPolynomial (Fin (N + 1)) ℚ,
        ∀ u, (Module.finrank ℂ ↥(piece u) : ℚ) = kFun N (fun _ => 0) P u)
    (h_quot : ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
      [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
      (x : Fin (N + 1) × Fin 2), IsGrading N piece →
        IsGrading N (HilbSerre.quoPiece N M piece x))
    (h_ker : ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
      [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
      (x : Fin (N + 1) × Fin 2), IsGrading N piece →
        IsGrading N (HilbSerre.kerPiece N M piece x))
    (h_rel : ∀ (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
      [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
      (x : Fin (N + 1) × Fin 2), IsGrading N piece → (∀ u, Module.Finite ℂ ↥(piece u)) →
        ∀ u, (Module.finrank ℂ ↥(piece u) : ℚ) - (Module.finrank ℂ ↥(piece (u - wZ N x)) : ℚ)
          = (Module.finrank ℂ ↥(HilbSerre.quoPiece N M piece x u) : ℚ)
            - (Module.finrank ℂ ↥(HilbSerre.kerPiece N M piece x u) : ℚ))
    : ∀ (V : Finset (Fin (N + 1) × Fin 2)) (M : Type u) [AddCommGroup M] [Module ℂ M]
      [Module (MR N) M] [IsScalarTower ℂ (MR N) M]
      (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M) (hg : IsGrading N piece)
      (hfin : Module.Finite (MR N) M) (hfd : ∀ u, Module.Finite ℂ ↥(piece u))
      (hV : ∀ v ∉ V, ∀ m : M, (MvPolynomial.X v : MR N) • m = 0),
      ∃ P : MvPolynomial (Fin (N + 1)) ℚ,
        ∀ u, (Module.finrank ℂ ↥(piece u) : ℚ) =
          kFun N (fun i => (V.filter (fun v => v.1 = i)).card) P u := by
  intro V
  induction V using Finset.induction with
  | empty =>
    intro M _ _ _ _ piece hg hfin hfd hV
    obtain ⟨P, hP⟩ := h_empty M piece hg hfin hfd (fun v m => hV v (Finset.notMem_empty v) m)
    refine ⟨P, fun u => ?_⟩
    have h0 : (fun i : Fin (N + 1) => ((∅ : Finset (Fin (N + 1) × Fin 2)).filter
        (fun v => v.1 = i)).card) = fun _ => 0 := by
      funext i; simp
    rw [h0, hP u]
  | insert x s hx ih =>
    intro M _ _ _ _ piece hg hfin hfd hV
    have hgC : IsGrading N (HilbSerre.quoPiece N M piece x) := h_quot M piece x hg
    have hgK : IsGrading N (HilbSerre.kerPiece N M piece x) := h_ker M piece x hg
    have hfinC : Module.Finite (MR N) (M ⧸ HilbSerre.Xsub N M x) := inferInstance
    have hfinK : Module.Finite (MR N) (LinearMap.ker (HilbSerre.mulX N M x)) := inferInstance
    have hfdC : ∀ u, Module.Finite ℂ ↥(HilbSerre.quoPiece N M piece x u) := by
      intro u
      haveI := hfd u
      exact finiteDimensional_map
        (Submodule.mkQ (HilbSerre.Xsub N M x) : M →ₗ[ℂ] (M ⧸ HilbSerre.Xsub N M x)) (piece u)
    have hfdK : ∀ u, Module.Finite ℂ ↥(HilbSerre.kerPiece N M piece x u) := by
      intro u
      haveI := hfd (u - wZ N x)
      exact finiteDimensional_comap_subtype (LinearMap.ker (HilbSerre.mulX N M x))
        (piece (u - wZ N x))
    have hmk : ∀ (r : MR N) (m : M),
        r • (Submodule.mkQ (HilbSerre.Xsub N M x) m)
          = Submodule.mkQ (HilbSerre.Xsub N M x) (r • m) :=
      fun r m => (Submodule.Quotient.mk_smul (HilbSerre.Xsub N M x) r m).symm
    have hVC : ∀ v ∉ s, ∀ c : M ⧸ HilbSerre.Xsub N M x, (MvPolynomial.X v : MR N) • c = 0 := by
      intro v hv c
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (HilbSerre.Xsub N M x) c
      by_cases hvx : v = x
      · rw [hvx, hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul m ((MvPolynomial.X x : MR N)) ⊤ Submodule.mem_top
      · have hnot : v ∉ insert x s := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hvx, hv⟩
        rw [hmk, hV v hnot m]
        simp
    have hVK : ∀ v ∉ s, ∀ k : LinearMap.ker (HilbSerre.mulX N M x),
        (MvPolynomial.X v : MR N) • k = 0 := by
      intro v hv k
      by_cases hvx : v = x
      · rw [hvx]
        refine Subtype.ext ?_
        show (MvPolynomial.X x : MR N) • (k : M) = (0 : M)
        simpa [HilbSerre.mulX] using LinearMap.mem_ker.mp k.2
      · have hnot : v ∉ insert x s := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hvx, hv⟩
        refine Subtype.ext ?_
        show (MvPolynomial.X v : MR N) • (k : M) = (0 : M)
        exact hV v hnot (k : M)
    obtain ⟨PC, hPC⟩ := ih (M ⧸ HilbSerre.Xsub N M x) (HilbSerre.quoPiece N M piece x)
      hgC hfinC hfdC hVC
    obtain ⟨PK, hPK⟩ := ih (LinearMap.ker (HilbSerre.mulX N M x)) (HilbSerre.kerPiece N M piece x)
      hgK hfinK hfdK hVK
    set γ : Fin (N + 1) → ℕ := fun i => (s.filter (fun v => v.1 = i)).card with hγ
    set β : Fin (N + 1) → ℕ := fun i => ((insert x s).filter (fun v => v.1 = i)).card with hβ
    have hβeq : β = Function.update γ x.1 (γ x.1 + 1) := by
      funext j
      rw [Function.update_apply]
      by_cases hj : j = x.1
      · rw [if_pos hj, hj]
        show ((insert x s).filter (fun v => v.1 = x.1)).card
            = (s.filter (fun v => v.1 = x.1)).card + 1
        rw [card_filter_insert s x hx (fun v => v.1 = x.1), if_pos rfl]
      · rw [if_neg hj]
        show ((insert x s).filter (fun v => v.1 = j)).card
            = (s.filter (fun v => v.1 = j)).card
        rw [card_filter_insert s x hx (fun v => v.1 = j),
          if_neg (fun h : x.1 = j => hj h.symm), Nat.add_zero]
    have hβpos : 1 ≤ β x.1 := by
      show 1 ≤ ((insert x s).filter (fun v => v.1 = x.1)).card
      exact Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x s, rfl⟩⟩
    have hupd : Function.update β x.1 (β x.1 - 1) = γ := by
      funext j
      rw [Function.update_apply]
      by_cases hj : j = x.1
      · rw [if_pos hj, hj]
        show ((insert x s).filter (fun v => v.1 = x.1)).card - 1
            = (s.filter (fun v => v.1 = x.1)).card
        rw [card_filter_insert s x hx (fun v => v.1 = x.1), if_pos rfl, Nat.add_sub_cancel]
      · rw [if_neg hj]
        show ((insert x s).filter (fun v => v.1 = j)).card
            = (s.filter (fun v => v.1 = j)).card
        rw [card_filter_insert s x hx (fun v => v.1 = j),
          if_neg (fun h : x.1 = j => hj h.symm), Nat.add_zero]
    have hstep : ∀ u, (Module.finrank ℂ ↥(piece u) : ℚ) - kFun N β (PC - PK) u
        = (Module.finrank ℂ ↥(piece (u - wZ N x)) : ℚ) - kFun N β (PC - PK) (u - wZ N x) := by
      intro u
      have hrel := h_rel M piece x hg hfd u
      have hdiff : kFun N β (PC - PK) u - kFun N β (PC - PK) (u - wZ N x)
          = kFun N γ (PC - PK) u := by
        have h := kFun_diff N β (PC - PK) u x.1 hβpos
        rw [hupd] at h
        rw [show wZ N x = Finsupp.single x.1 (1 : ℤ) from rfl, h]
        ring
      have h1 : kFun N γ (PC - PK) u
          = (Module.finrank ℂ ↥(piece u) : ℚ)
            - (Module.finrank ℂ ↥(piece (u - wZ N x)) : ℚ) := by
        have hPCu : kFun N γ PC u = (Module.finrank ℂ ↥(HilbSerre.quoPiece N M piece x u) : ℚ) :=
          (hPC u).symm
        have hPKu : kFun N γ PK u = (Module.finrank ℂ ↥(HilbSerre.kerPiece N M piece x u) : ℚ) :=
          (hPK u).symm
        rw [kFun_sub, hPCu, hPKu]
        exact hrel.symm
      linarith [hdiff, h1]
    have hiter : ∀ (u : Fin (N + 1) →₀ ℤ) (n : ℕ),
        (Module.finrank ℂ ↥(piece u) : ℚ) - kFun N β (PC - PK) u
          = (Module.finrank ℂ ↥(piece (u - Finsupp.single x.1 ((n : ℤ)))) : ℚ)
            - kFun N β (PC - PK) (u - Finsupp.single x.1 ((n : ℤ))) := by
      intro u n
      induction n with
      | zero => rw [Nat.cast_zero, Finsupp.single_zero, sub_zero]
      | succ n ih =>
        rw [ih, hstep (u - Finsupp.single x.1 ((n : ℤ)))]
        have h1 : (u - Finsupp.single x.1 ((n : ℤ))) - wZ N x
            = u - Finsupp.single x.1 ((n : ℤ) + 1) := by
          rw [show wZ N x = Finsupp.single x.1 (1 : ℤ) from rfl, Finsupp.single_add]
          abel
        have h2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        rw [h1, h2]
    refine ⟨PC - PK, fun u => ?_⟩
    have hF0 : (Module.finrank ℂ ↥(piece u) : ℚ) - kFun N β (PC - PK) u = 0 := by
      have h := hiter u ((u x.1).toNat + 1)
      rw [h]
      have hlt : u x.1 < (((u x.1).toNat + 1 : ℕ) : ℤ) := by
        have h' : u x.1 < ((u x.1).toNat : ℤ) + 1 := by
          by_cases hc : 0 ≤ u x.1
          · rw [Int.toNat_of_nonneg hc]; linarith
          · have hz : (u x.1).toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hc)
            rw [hz]; omega
        push_cast
        linarith
      have hneg : (u - Finsupp.single x.1 ((((u x.1).toNat + 1 : ℕ) : ℤ))) x.1 < 0 := by
        rw [Finsupp.sub_apply, Finsupp.single_eq_same]
        linarith
      rw [hg.eq_bot_of_neg _ ⟨x.1, hneg⟩,
        kFun_eq_zero_of_neg N β (PC - PK) _ x.1 hneg]
      simp
    linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.finiteDim_vars_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- Any polynomial in `MR N = MvPolynomial (Fin (N+1) × Fin 2) ℂ` differs from its constant
coefficient by an element of the ideal generated by the variables. -/
private lemma bwLocal619_sub_C_constantCoeff_mem_idealOfVars {N : ℕ} (p : MR N) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      MvPolynomial.idealOfVars (Fin (N + 1) × Fin 2) ℂ := by
  rw [MvPolynomial.idealOfVars, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  have hc : (p - MvPolynomial.C (MvPolynomial.constantCoeff p)).coeff 0 = 0 := by
    simp [MvPolynomial.constantCoeff_eq]
  have hne : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨i, trivial, by simpa using hi⟩

theorem finiteDim_vars_zero {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (hfin : Module.Finite (MR N) M)
    (h : ∀ v : Fin (N + 1) × Fin 2, ∀ m : M, (MvPolynomial.X v : MR N) • m = 0) :
    FiniteDimensional ℂ M := by
  -- Step 1: since the variables kill `M`, every polynomial acts through its constant term.
  have key : ∀ (p : MR N) (m : M), p • m = MvPolynomial.constantCoeff p • m := by
    intro p m
    -- The ideal generated by the variables annihilates `M`.
    have hkill : ∀ q ∈ MvPolynomial.idealOfVars (Fin (N + 1) × Fin 2) ℂ, q • m = 0 := by
      intro q hq
      let f : MR N →ₗ[MR N] M :=
        { toFun := fun q => q • m
          map_add' := fun a b => add_smul a b m
          map_smul' := fun r a => mul_smul r a m }
      have : q ∈ LinearMap.ker f := by
        rw [MvPolynomial.idealOfVars] at hq
        refine Submodule.mem_span.mp hq (LinearMap.ker f) ?_
        rintro x ⟨v, rfl⟩
        exact LinearMap.mem_ker.mpr (h v m)
      exact LinearMap.mem_ker.mp this
    have hz : (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) • m = 0 :=
      hkill _ (bwLocal619_sub_C_constantCoeff_mem_idealOfVars p)
    rw [sub_smul] at hz
    have hpm : p • m = MvPolynomial.C (MvPolynomial.constantCoeff p) • m := sub_eq_zero.mp hz
    rw [hpm]
    have : (MvPolynomial.C (MvPolynomial.constantCoeff p) : MR N) • m
        = MvPolynomial.constantCoeff p • m := by
      rw [← MvPolynomial.algebraMap_eq]
      exact IsScalarTower.algebraMap_smul (MR N) (MvPolynomial.constantCoeff p) m
    rw [this]
  -- Step 2: the `MR N`-module structure coincides with the `ℂ`-module structure, so a finite
  -- `MR N`-spanning set is in fact a finite `ℂ`-spanning set.
  obtain ⟨S, hSfin, hSspan⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := MR N) (M := M))
  let T : Submodule (MR N) M :=
    { carrier := (Submodule.span ℂ S : Set M)
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      smul_mem' := fun a x hx => by
        rw [key a x]
        exact Submodule.smul_mem _ _ hx }
  have hTle : Submodule.span (MR N) S ≤ T :=
    Submodule.span_le.mpr (fun x hx => Submodule.subset_span hx)
  have htop : (⊤ : Submodule ℂ M) ≤ Submodule.span ℂ S := by
    intro m _
    have : m ∈ (⊤ : Submodule (MR N) M) := trivial
    rw [← hSspan] at this
    exact hTle this
  exact Module.finite_def.mpr (Submodule.fg_def.mpr ⟨S, hSfin, le_antisymm le_top htop⟩)

end Work.BW

end

/- SOURCE: Submission.Work.BW.kFun_zero_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `kFun` with all multiplicities zero

When every multiplicity `β i` is `0`, the binomial kernel `cbeta 0 ·` is the indicator of `0`, so
`kFun N (fun _ => 0) P u` is the single coefficient `P.coeff (toNatF u)` when `u` is
non-negative (i.e. `u = castF (toNatF u)`), and vanishes as soon as some coordinate of `u` is
negative.
-/

namespace Work.BW

open MvPolynomial

theorem kFun_zero_eq {N : ℕ} (P : MvPolynomial (Fin (N + 1)) ℚ) (u : Fin (N + 1) →₀ ℤ) :
    kFun N (fun _ => 0) P u =
      if ∀ i, 0 ≤ u i then P.coeff (HilbSerre.toNatF u) else 0 := by
  classical
  by_cases h : ∀ i, 0 ≤ u i
  · rw [if_pos h, kFun]
    -- the product for `v = toNatF u` is `1`
    have hprod : (∏ i, cbeta ((fun _ => 0 : Fin (N + 1) → ℕ) i)
        (u i - ((HilbSerre.toNatF u) i : ℤ))) = 1 := by
      refine Finset.prod_eq_one (fun i _ => ?_)
      have hi : u i - ((HilbSerre.toNatF u) i : ℤ) = 0 := by
        rw [HilbSerre.toNatF_apply, Int.toNat_of_nonneg (h i), sub_self]
      simp only [hi, cbeta_zero_zero]
    rw [Finset.sum_eq_single (HilbSerre.toNatF u) ?_ ?_, hprod, mul_one]
    · -- every other term vanishes: some kernel factor is `0`
      intro b _ hb
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ HilbSerre.toNatF u i := by
        by_contra hc
        simp only [not_exists, not_not] at hc
        exact hb (Finsupp.ext hc)
      have hz : cbeta ((fun _ => 0 : Fin (N + 1) → ℕ) i) (u i - (b i : ℤ)) = 0 := by
        apply cbeta_zero_of_ne_zero
        intro hc
        apply hi
        have h1 : (u i).toNat = b i := by
          have h2 : ((u i).toNat : ℤ) = u i := Int.toNat_of_nonneg (h i)
          omega
        rw [HilbSerre.toNatF_apply]
        exact h1.symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    · -- and if `toNatF u` is outside the support, the whole sum is `0`
      intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  · -- a negative coordinate kills `kFun` by the binomial kernel in that coordinate
    rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact kFun_eq_zero_of_neg N (fun _ => 0) P u i (not_le.mp hi)

end Work.BW

end

/- SOURCE: Submission.Work.BW.isGrading_quoPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped Pointwise

theorem isGrading_quoPiece {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (x : Fin (N + 1) × Fin 2) (hg : IsGrading N piece) :
    IsGrading N (HilbSerre.quoPiece N M piece x) := by
  classical
  -- `X x • ⊤` is a *graded* submodule of `M`: it is the sum of its intersections with the
  -- graded pieces of `piece`.
  have hgrad : (⨆ u, piece u ⊓ (HilbSerre.Xsub N M x).restrictScalars ℂ) =
      (HilbSerre.Xsub N M x).restrictScalars ℂ := by
    refine le_antisymm (iSup_le fun u => inf_le_right) ?_
    intro y hy
    have hy' : y ∈ HilbSerre.Xsub N M x := hy
    rw [HilbSerre.Xsub] at hy'
    obtain ⟨m, -, hmy⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists y (MvPolynomial.X x)
        (⊤ : Submodule (MR N) M)).mp hy'
    obtain ⟨f, hfmem, hfsum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp piece m).mp
        (by rw [hg.isInternal.submodule_iSup_eq_top]; trivial)
    have hfs : f.sum (fun _ z => z) = ∑ u ∈ f.support, f u := rfl
    rw [← hmy, ← hfsum, hfs, Finset.smul_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    refine Submodule.mem_iSup_of_mem (u + wZ N x) ⟨hg.smul_mem x u (hfmem u), ?_⟩
    have : (MvPolynomial.X x : MR N) • (f u) ∈ HilbSerre.Xsub N M x := by
      rw [HilbSerre.Xsub]
      exact Submodule.smul_mem_pointwise_smul (f u) (MvPolynomial.X x)
        (⊤ : Submodule (MR N) M) trivial
    exact this
  refine ⟨?_, ?_, ?_⟩
  · -- the images of the graded pieces form an internal direct sum
    change DirectSum.IsInternal (fun u => (piece u).map
      (Submodule.mkQ (HilbSerre.Xsub N M x) : M →ₗ[ℂ] (M ⧸ HilbSerre.Xsub N M x)))
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (fun u => (piece u).map
      (Submodule.mkQ (HilbSerre.Xsub N M x) : M →ₗ[ℂ] (M ⧸ HilbSerre.Xsub N M x)))).mpr
      ⟨?_, ?_⟩
    · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (fun u => (piece u).map
        (Submodule.mkQ (HilbSerre.Xsub N M x) : M →ₗ[ℂ] (M ⧸ HilbSerre.Xsub N M x)))).mpr ?_
      intro s v hv hv0 i hi
      -- lift the `v j` to elements of the graded pieces
      have hchoice : ∀ j : Fin (N + 1) →₀ ℤ, ∃ a : M, a ∈ piece j ∧
          (j ∈ s → (Submodule.mkQ (HilbSerre.Xsub N M x)
            : M →ₗ[ℂ] (M ⧸ HilbSerre.Xsub N M x)) a = v j) := by
        intro j
        by_cases hj : j ∈ s
        · obtain ⟨a, ha, hae⟩ := Submodule.mem_map.mp (hv j hj)
          exact ⟨a, ha, fun _ => hae⟩
        · exact ⟨0, (piece j).zero_mem, fun h => absurd h hj⟩
      choose a ha_mem ha_eq using hchoice
      -- the associated sum lies in the quotienting submodule
      have hsum0 : (Submodule.mkQ (HilbSerre.Xsub N M x)
          : M →ₗ[ℂ] (M ⧸ HilbSerre.Xsub N M x)) (∑ j ∈ s, a j) = 0 := by
        rw [map_sum, Finset.sum_congr rfl (fun j hj => ha_eq j hj), hv0]
      have hxX : ∑ j ∈ s, a j ∈ HilbSerre.Xsub N M x :=
        (Submodule.Quotient.mk_eq_zero (p := HilbSerre.Xsub N M x)).mp hsum0
      -- hence it has a `piece`-decomposition whose components lie in `X x • ⊤`
      have hx' : ∑ j ∈ s, a j ∈ ⨆ u, piece u ⊓ (HilbSerre.Xsub N M x).restrictScalars ℂ := by
        rw [hgrad]; exact hxX
      obtain ⟨g, hgmem, hgsum⟩ :=
        (Submodule.mem_iSup_iff_exists_finsupp
          (fun u => piece u ⊓ (HilbSerre.Xsub N M x).restrictScalars ℂ) (∑ j ∈ s, a j)).mp hx'
      -- uniqueness of the decomposition into graded pieces
      have huniq := (iSupIndep_iff_finsetSum_eq_imp_eq piece).mp hg.isInternal.submodule_iSupIndep
      have hmem : ∀ k ∈ s ∪ g.support,
          (if k ∈ s then a k else 0) ∈ piece k ∧ g k ∈ piece k := by
        intro k _
        refine ⟨?_, (hgmem k).1⟩
        by_cases hk : k ∈ s
        · rw [if_pos hk]; exact ha_mem k
        · rw [if_neg hk]; exact (piece k).zero_mem
      have hsums : ∑ k ∈ s ∪ g.support, (if k ∈ s then a k else 0) =
          ∑ k ∈ s ∪ g.support, g k := by
        have h1 : ∑ k ∈ s ∪ g.support, (if k ∈ s then a k else 0) = ∑ k ∈ s, a k := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
        have h2 : ∑ k ∈ s ∪ g.support, g k = ∑ k ∈ g.support, g k :=
          (Finset.sum_subset Finset.subset_union_right
            (fun k _ hk => Finsupp.notMem_support_iff.mp hk)).symm
        rw [h1, h2]
        exact hgsum.symm
      have heq := huniq (s ∪ g.support) (fun k => if k ∈ s then a k else 0) g hmem hsums
      have hai : a i = g i := by
        have h := heq i (Finset.mem_union_left g.support hi)
        rwa [if_pos hi] at h
      have haiX : a i ∈ HilbSerre.Xsub N M x := by
        rw [hai]; exact (hgmem i).2
      rw [← ha_eq i hi]
      exact (Submodule.Quotient.mk_eq_zero (p := HilbSerre.Xsub N M x)).mpr haiX
    · rw [← Submodule.map_iSup, hg.isInternal.submodule_iSup_eq_top, Submodule.map_top]
      exact Submodule.range_mkQ ((HilbSerre.Xsub N M x).restrictScalars ℂ)
  · -- multiplication by a variable shifts the grading
    intro v u m hm
    rw [HilbSerre.quoPiece] at hm
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hm
    rw [HilbSerre.quoPiece]
    refine Submodule.mem_map.mpr ⟨(MvPolynomial.X v : MR N) • a, hg.smul_mem v u ha, ?_⟩
    exact (Submodule.mkQ (HilbSerre.Xsub N M x)).map_smul (MvPolynomial.X v) a
  · -- pieces of negative multidegree vanish
    intro u hu
    rw [HilbSerre.quoPiece, hg.eq_bot_of_neg u hu, Submodule.map_bot]

end Work.BW

end

/- SOURCE: Submission.Work.BW.isGrading_kerPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- The kernel of multiplication by `X x` inherits the grading, shifted by the weight `wZ N x`:
the `u`-th piece of `ker (mulX x)` is the part of `piece (u - wZ N x)` killed by `X x`.

The three axioms are inherited from `hg`:
* the internal decomposition is `Work.BW.isInternal_ker` applied to the degree-shifting
  endomorphism `mulX x` and the index bijection `u ↦ u - wZ N x`;
* multiplying by a variable `X v` shifts the grading of `M` and preserves the kernel;
* negative multidegrees stay negative after subtracting the non-negative weight `wZ N x`. -/
theorem isGrading_kerPiece {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (x : Fin (N + 1) × Fin 2) (hg : IsGrading N piece) :
    IsGrading N (HilbSerre.kerPiece N M piece x) := by
  refine ⟨?_, ?_, ?_⟩
  · -- the pieces of `kerPiece` are internally direct, by the degree-shifting kernel lemma
    refine isInternal_ker (R := ℂ) (A := piece) hg.isInternal
      ((HilbSerre.mulX N M x).restrictScalars ℂ) (Equiv.subRight (wZ N x)) ?_
    intro u m hm
    rw [Submodule.mem_comap]
    have h := hg.smul_mem x (u - wZ N x) hm
    rw [sub_add_cancel] at h
    simpa [HilbSerre.mulX] using h
  · -- multiplication by a variable shifts the shifted grading and keeps the kernel
    intro v u m hm
    rw [HilbSerre.kerPiece, Submodule.mem_comap] at hm ⊢
    have h2 : (MvPolynomial.X v : MR N) • (m : M) ∈ piece ((u - wZ N x) + wZ N v) :=
      hg.smul_mem v (u - wZ N x) hm
    rw [sub_add_eq_add_sub] at h2
    simpa using h2
  · -- negative multidegrees still vanish, since `wZ N x` is non-negative
    intro u hu
    rw [HilbSerre.kerPiece]
    obtain ⟨i, hi⟩ := hu
    rw [hg.eq_bot_of_neg (u - wZ N x) (by
      refine ⟨i, ?_⟩
      rw [Finsupp.sub_apply, wZ, Finsupp.single_apply]
      split_ifs <;> omega), Submodule.comap_bot]
    simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.graded_map_image -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If `ℳ` is an internal direct sum decomposition of `M` and `f` is a graded map of degree `w`
(i.e. `f (ℳ i) ≤ ℳ (i + w)` for all `i`), then the image of the component `ℳ j` is exactly the
piece of `ℳ (j + w)` that lies in the range of `f`. -/
theorem graded_map_image {ι R M : Type*} [AddCommGroup ι] [DecidableEq ι]
    [Ring R] [AddCommGroup M] [Module R M] (ℳ : ι → Submodule R M)
    (hℳ : DirectSum.IsInternal ℳ) (f : M →ₗ[R] M) (w : ι)
    (hf : ∀ i, (ℳ i).map f ≤ ℳ (i + w)) (j : ι) :
    (ℳ j).map f = ℳ (j + w) ⊓ LinearMap.range f := by
  -- The family `ℳ` is independent and spans `M`; hence `M = ℳ j ⊔ ⨆_{i ≠ j} ℳ i`.
  have hsplit : ℳ j ⊔ (⨆ (i : ι) (_ : i ≠ j), ℳ i) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hℳ.submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    by_cases hi : i = j
    · subst hi; exact le_sup_left
    · exact (le_iSup₂ (f := fun i (_ : i ≠ j) => ℳ i) i hi).trans le_sup_right
  -- `f` maps the sum of the other components into the sum of the shifted other components.
  have hPQ : (⨆ (i : ι) (_ : i ≠ j), ℳ i).map f ≤
      (⨆ (i : ι) (_ : i ≠ j), ℳ (i + w)) := by
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hi => ?_
    exact (hf i).trans (le_iSup₂ (f := fun i (_ : i ≠ j) => ℳ (i + w)) i hi)
  -- `ℳ (j + w)` is disjoint from the shifted "other" components.
  have hdisj : ℳ (j + w) ⊓ (⨆ (i : ι) (_ : i ≠ j), ℳ (i + w)) = ⊥ := by
    have hbot : ℳ (j + w) ⊓ (⨆ (m : ι) (_ : m ≠ j + w), ℳ m) = ⊥ :=
      disjoint_iff.mp (hℳ.submodule_iSupIndep (j + w))
    rw [← le_bot_iff]
    calc ℳ (j + w) ⊓ (⨆ (i : ι) (_ : i ≠ j), ℳ (i + w))
        ≤ ℳ (j + w) ⊓ (⨆ (m : ι) (_ : m ≠ j + w), ℳ m) :=
          le_inf inf_le_left (inf_le_right.trans (iSup₂_le fun i hi =>
            le_iSup₂ (f := fun m (_ : m ≠ j + w) => ℳ m) (i + w)
              (fun h => hi (add_right_cancel h))))
      _ = ⊥ := hbot
  refine le_antisymm (le_inf (hf j) ?_) ?_
  · -- `(ℳ j).map f ≤ range f`
    calc (ℳ j).map f ≤ (⊤ : Submodule R M).map f := Submodule.map_mono le_top
      _ = LinearMap.range f := Submodule.map_top f
  · -- the interesting inclusion `ℳ (j + w) ⊓ range f ≤ (ℳ j).map f`
    intro y hy
    rw [Submodule.mem_inf, LinearMap.mem_range] at hy
    obtain ⟨hy1, x, hx_eq⟩ := hy
    -- split `x = a + b` with `a ∈ ℳ j` and `b` in the other components
    have hx : x ∈ ℳ j ⊔ (⨆ (i : ι) (_ : i ≠ j), ℳ i) := by rw [hsplit]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have hfa : f a ∈ ℳ (j + w) := hf j (Submodule.mem_map.mpr ⟨a, ha, rfl⟩)
    have hfb : f b ∈ (⨆ (i : ι) (_ : i ≠ j), ℳ (i + w)) :=
      hPQ (Submodule.mem_map.mpr ⟨b, hb, rfl⟩)
    have hsubeq : y - f a = f b := by
      rw [← hx_eq, ← hab, map_add]
      abel
    have hyfa : y - f a ∈ ℳ (j + w) := Submodule.sub_mem _ hy1 hfa
    -- the difference lies in `ℳ (j + w) ⊓ Q = ⊥`, so it vanishes and `y = f a`
    have hz : y - f a = 0 := by
      have hmem : y - f a ∈ ℳ (j + w) ⊓ (⨆ (i : ι) (_ : i ≠ j), ℳ (i + w)) := by
        rw [Submodule.mem_inf]
        exact ⟨hyfa, by rw [hsubeq]; exact hfb⟩
      rw [hdisj] at hmem
      simpa using hmem
    exact Submodule.mem_map.mpr ⟨a, ha, (sub_eq_zero.mp hz).symm⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_relation -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The dimension relation for the multigraded Hilbert–Serre recursion

Let `piece : (Fin (N+1) →₀ ℤ) → Submodule ℂ M` be a `ℤ^{N+1}`-grading of an `MR N`-module `M`
with finite dimensional pieces (`MR N = ℂ[X_{i,j}]` is the coordinate ring of `(P¹)^{N+1}`).
Fix a variable `X x`.  Multiplication by `X x` is a graded endomorphism of `M` of degree
`w := wZ N x`, hence restricts to a `ℂ`-linear map `piece (u - w) → piece u`.  Writing
`quoPiece` for the image of `piece u` in `M ⧸ (X x • ⊤)` and `kerPiece` for the kernel of the
restricted multiplication, the rank–nullity theorem applied to the two maps

* `piece u → M ⧸ (X x • ⊤)` (kernel `piece u ⊓ (X x • ⊤)`), and
* `piece (u - w) → M` (range `piece u ⊓ (X x • ⊤)`, by gradedness),

yields the identity

`finrank (piece u) - finrank (piece (u - w)) = finrank (quoPiece u) - finrank (kerPiece u)`.

This is the recursion step that drives the multigraded Hilbert–Serre theorem.
-/

namespace Work.BW

open MvPolynomial

/-- `mulX` viewed as a `ℂ`-linear map. -/
private noncomputable abbrev bwLocal624_mXc (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (x : Fin (N + 1) × Fin 2) : M →ₗ[ℂ] M :=
  (HilbSerre.mulX N M x : M →ₗ[ℂ] M)

/-- The submodule `X x • ⊤` of `M`, regarded as a `ℂ`-submodule (i.e. after restricting scalars). -/
private noncomputable abbrev bwLocal624_XcSub (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (x : Fin (N + 1) × Fin 2) : Submodule ℂ M :=
  Submodule.restrictScalars ℂ (HilbSerre.Xsub N M x)

/-- The range of multiplication by `X x` on `M` is `X x • ⊤`. -/
private theorem bwLocal624_range_mXc {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    [IsScalarTower ℂ (MR N) M] (x : Fin (N + 1) × Fin 2) :
    LinearMap.range (bwLocal624_mXc N M x) = bwLocal624_XcSub N M x := by
  dsimp only [bwLocal624_mXc, bwLocal624_XcSub]
  rw [LinearMap.range_restrictScalars]
  congr 1
  rw [HilbSerre.mulX, HilbSerre.Xsub]
  ext m
  rw [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, Submodule.mem_top, rfl⟩
  · rintro ⟨b, -, rfl⟩
    exact ⟨b, rfl⟩

/-- Multiplication by `X x` shifts the grading by `wZ N x`. -/
private theorem bwLocal624_grad_mXc {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (MR N) M]
    [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (x : Fin (N + 1) × Fin 2) (hg : IsGrading N piece) :
    ∀ i, (piece i).map (bwLocal624_mXc N M x) ≤ piece (i + wZ N x) := by
  intro i
  rintro m hm
  rw [Submodule.mem_map] at hm
  obtain ⟨n, hn, rfl⟩ := hm
  exact hg.smul_mem x i hn

/-- The kernel of multiplication by `X x`, as a `ℂ`-submodule. -/
private noncomputable abbrev bwLocal624_KcSub (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (x : Fin (N + 1) × Fin 2) : Submodule ℂ M :=
  Submodule.restrictScalars ℂ (LinearMap.ker (HilbSerre.mulX N M x))

theorem finrank_relation {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (x : Fin (N + 1) × Fin 2) (hg : IsGrading N piece) (hfd : ∀ u, Module.Finite ℂ ↥(piece u))
    (u : Fin (N + 1) →₀ ℤ) :
    (Module.finrank ℂ ↥(piece u) : ℚ) - (Module.finrank ℂ ↥(piece (u - wZ N x)) : ℚ)
      = (Module.finrank ℂ ↥(HilbSerre.quoPiece N M piece x u) : ℚ)
        - (Module.finrank ℂ ↥(HilbSerre.kerPiece N M piece x u) : ℚ) := by
  classical
  haveI hBfin : Module.Finite ℂ ↥(piece u) := hfd u
  haveI hAfin : Module.Finite ℂ ↥(piece (u - wZ N x)) := hfd (u - wZ N x)
  -- The image of `piece (u - w)` under multiplication by `X x` is `piece u ⊓ (X x • ⊤)`.
  have himg : (piece (u - wZ N x)).map (bwLocal624_mXc N M x) = piece u ⊓ bwLocal624_XcSub N M x := by
    have h := graded_map_image piece hg.isInternal (bwLocal624_mXc N M x) (wZ N x)
      (bwLocal624_grad_mXc piece x hg) (u - wZ N x)
    rw [bwLocal624_range_mXc x, sub_add_cancel] at h
    exact h
  -- Rank–nullity for `piece u → M ⧸ (X x • ⊤)`.
  have hS1 : Module.finrank ℂ ↥(HilbSerre.quoPiece N M piece x u)
      + Module.finrank ℂ ↥(piece u ⊓ bwLocal624_XcSub N M x) = Module.finrank ℂ ↥(piece u) := by
    let χ := ((Submodule.mkQ (HilbSerre.Xsub N M x) : M →ₗ[ℂ] M ⧸ HilbSerre.Xsub N M x)).comp
      (piece u).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker χ
    have hrange : χ.range = HilbSerre.quoPiece N M piece x u := by
      dsimp only [χ]
      rw [LinearMap.range_eq_map, Submodule.map_comp, Submodule.map_subtype_top]
      rfl
    have hker_eq : χ.ker = Submodule.comap (piece u).subtype (piece u ⊓ bwLocal624_XcSub N M x) := by
      dsimp only [χ]
      rw [LinearMap.ker_comp, LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
      rw [show Submodule.comap (piece u).subtype (piece u ⊓ bwLocal624_XcSub N M x)
          = Submodule.comap (piece u).subtype (bwLocal624_XcSub N M x) from by
        rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]]
    have hkerfr : Module.finrank ℂ ↥χ.ker = Module.finrank ℂ ↥(piece u ⊓ bwLocal624_XcSub N M x) := by
      rw [hker_eq]
      exact (Submodule.comapSubtypeEquivOfLe
        (inf_le_left : piece u ⊓ bwLocal624_XcSub N M x ≤ piece u)).finrank_eq
    rw [hrange, hkerfr] at hrn
    exact hrn
  -- Rank–nullity for `piece (u - w) → M`.
  have hS2 : Module.finrank ℂ ↥(piece u ⊓ bwLocal624_XcSub N M x)
      + Module.finrank ℂ ↥(HilbSerre.kerPiece N M piece x u)
      = Module.finrank ℂ ↥(piece (u - wZ N x)) := by
    let ψ := (bwLocal624_mXc N M x).comp (piece (u - wZ N x)).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange : ψ.range = piece u ⊓ bwLocal624_XcSub N M x := by
      dsimp only [ψ]
      rw [LinearMap.range_eq_map, Submodule.map_comp, Submodule.map_subtype_top]
      exact himg
    have hψker : ψ.ker = Submodule.comap (piece (u - wZ N x)).subtype (bwLocal624_KcSub N M x) := by
      dsimp only [ψ, bwLocal624_mXc, bwLocal624_KcSub]
      rw [LinearMap.ker_comp, LinearMap.ker_restrictScalars]
    have hψkerfr : Module.finrank ℂ ↥ψ.ker
        = Module.finrank ℂ ↥(piece (u - wZ N x) ⊓ bwLocal624_KcSub N M x) := by
      rw [hψker]
      rw [show Submodule.comap (piece (u - wZ N x)).subtype (bwLocal624_KcSub N M x)
          = Submodule.comap (piece (u - wZ N x)).subtype
              (piece (u - wZ N x) ⊓ bwLocal624_KcSub N M x)
          from by rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]]
      exact (Submodule.comapSubtypeEquivOfLe
        (inf_le_left : piece (u - wZ N x) ⊓ bwLocal624_KcSub N M x ≤ piece (u - wZ N x))).finrank_eq
    have hkPiece : Module.finrank ℂ ↥(HilbSerre.kerPiece N M piece x u)
        = Module.finrank ℂ ↥(piece (u - wZ N x) ⊓ bwLocal624_KcSub N M x) := by
      have hker_eq : HilbSerre.kerPiece N M piece x u
          = Submodule.comap ((bwLocal624_KcSub N M x).subtype) (piece (u - wZ N x)) := rfl
      rw [hker_eq]
      rw [show Submodule.comap ((bwLocal624_KcSub N M x).subtype) (piece (u - wZ N x))
          = Submodule.comap ((bwLocal624_KcSub N M x).subtype)
              (piece (u - wZ N x) ⊓ bwLocal624_KcSub N M x)
          from by rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]]
      exact (Submodule.comapSubtypeEquivOfLe
        (inf_le_right : piece (u - wZ N x) ⊓ bwLocal624_KcSub N M x ≤ bwLocal624_KcSub N M x)).finrank_eq
    rw [hrange, hψkerfr, ← hkPiece] at hrn
    exact hrn
  -- Convert the two rank–nullity identities into the claimed difference of dimensions.
  have hb : (Module.finrank ℂ ↥(piece u) : ℚ)
      = (Module.finrank ℂ ↥(HilbSerre.quoPiece N M piece x u) : ℚ)
        + (Module.finrank ℂ ↥(piece u ⊓ bwLocal624_XcSub N M x) : ℚ) := by
    rw [← hS1]; push_cast; ring
  have ha : (Module.finrank ℂ ↥(piece (u - wZ N x)) : ℚ)
      = (Module.finrank ℂ ↥(HilbSerre.kerPiece N M piece x u) : ℚ)
        + (Module.finrank ℂ ↥(piece u ⊓ bwLocal624_XcSub N M x) : ℚ) := by
    have h2 := hS2
    rw [add_comm] at h2
    rw [← h2]; push_cast; ring
  rw [hb, ha]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.hilb_serre_empty -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The empty-index-case of the multigraded Hilbert–Serre theorem

If every variable `X v` (`v : Fin (N+1) × Fin 2`) annihilates the `MR N`-module `M`, the
`ℤ^{N+1}`-grading of `M` is necessarily given by a polynomial: the Hilbert function
`u ↦ dim_ℂ (piece u)` agrees with `kFun N (fun _ => 0) P` for the polynomial `P` whose
`D`-th coefficient (`D ∈ ℕ^{N+1}`) is the dimension of `piece (castF D)`.
-/

namespace Work.BW

open MvPolynomial

theorem hilb_serre_empty {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (MR N) M] [IsScalarTower ℂ (MR N) M] (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M)
    (hg : IsGrading N piece) (hfin : Module.Finite (MR N) M)
    (hfd : ∀ u, Module.Finite ℂ ↥(piece u))
    (h : ∀ v : Fin (N + 1) × Fin 2, ∀ m : M, (MvPolynomial.X v : MR N) • m = 0) :
    ∃ P : MvPolynomial (Fin (N + 1)) ℚ,
      ∀ u, (Module.finrank ℂ ↥(piece u) : ℚ) = kFun N (fun _ => 0) P u := by
  -- Since all variables kill `M`, the module is finite dimensional over `ℂ`.
  letI : FiniteDimensional ℂ M := finiteDim_vars_zero hfin h
  classical
  -- The (finite) set of multidegrees carrying a non-zero piece.
  let S : Finset (Fin (N + 1) →₀ ℤ) := (setOf_ne_bot_finite piece hg.isInternal).toFinset
  -- The polynomial whose coefficients are the dimensions of the pieces.
  let P : MvPolynomial (Fin (N + 1)) ℚ :=
    ∑ u ∈ S, (Module.finrank ℂ ↥(piece u) : ℚ) • MvPolynomial.monomial (HilbSerre.toNatF u) 1
  have hS_mem : ∀ u : Fin (N + 1) →₀ ℤ, u ∈ S ↔ piece u ≠ ⊥ := by
    intro u
    simp only [S]
    rw [Set.Finite.mem_toFinset]
    simp
  -- Every non-zero piece has non-negative multidegree.
  have hS_nonneg : ∀ u ∈ S, ∀ i, 0 ≤ u i := by
    intro u hu i
    by_contra hc
    rw [not_le] at hc
    exact (hS_mem u).mp hu (hg.eq_bot_of_neg u ⟨i, hc⟩)
  -- The coefficient of `P` at `toNatF u` is the dimension of `piece u`.
  have hcoeff : ∀ u, (∀ i, 0 ≤ u i) →
      P.coeff (HilbSerre.toNatF u) = (Module.finrank ℂ ↥(piece u) : ℚ) := by
    intro u hu
    have hstep : ∀ w ∈ S, (HilbSerre.toNatF w = HilbSerre.toNatF u) ↔ w = u := by
      intro w hw
      constructor
      · intro hwu
        have h1 : castF (HilbSerre.toNatF w) = castF (HilbSerre.toNatF u) := by rw [hwu]
        rwa [HilbSerre.castF_toNatF w (hS_nonneg w hw), HilbSerre.castF_toNatF u hu] at h1
      · intro hwu; rw [hwu]
    have hcalc : P.coeff (HilbSerre.toNatF u)
        = ∑ w ∈ S, (Module.finrank ℂ ↥(piece w) : ℚ) *
            (if HilbSerre.toNatF w = HilbSerre.toNatF u then 1 else 0) := by
      simp only [P]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      simp [smul_eq_mul]
    rw [hcalc]
    have hcalc2 : ∑ w ∈ S, (Module.finrank ℂ ↥(piece w) : ℚ) *
          (if HilbSerre.toNatF w = HilbSerre.toNatF u then 1 else 0)
        = ∑ w ∈ S, (if w = u then (Module.finrank ℂ ↥(piece w) : ℚ) else 0) := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      by_cases hwu : HilbSerre.toNatF w = HilbSerre.toNatF u
      · have h' : w = u := (hstep w hw).mp hwu
        simp [hwu, h']
      · have h' : w ≠ u := fun hh => hwu ((hstep w hw).mpr hh)
        simp [hwu, h']
    rw [hcalc2, Finset.sum_ite_eq']
    by_cases huS : u ∈ S
    · rw [if_pos huS]
    · rw [if_neg huS]
      have : piece u = ⊥ := by
        by_contra hne
        exact huS ((hS_mem u).mpr hne)
      rw [this, finrank_bot]
      norm_num
  refine ⟨P, ?_⟩
  intro u
  rw [kFun_zero_eq P u]
  by_cases hu : ∀ i, 0 ≤ u i
  · rw [if_pos hu]; exact (hcoeff u hu).symm
  · rw [if_neg hu]
    have hneg : ∃ i, u i < 0 := by
      rw [not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      exact ⟨i, lt_of_not_ge hi⟩
    rw [hg.eq_bot_of_neg u hneg, finrank_bot]
    norm_num

end Work.BW

end

/- SOURCE: Submission.Work.BW.hilb_serre_poly -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Multigraded Hilbert–Serre: for a finitely generated `MR N`-module `M` with a `ℤ^{N+1}`-grading
`piece` compatible with the ring grading (`IsGrading`, in `Submission/Work/BW/GradedHilbDefs.lean`),
such that every variable outside a finite set `V` acts as zero, the dimension of the `u`-th graded
piece is given by the binomial kernel `kFun` of a single polynomial `P`, with multiplicity vector
`β` sending `i` to the number of variables of `V` lying over the `i`-th factor.

Suggested route: induct on `V` (revert `M`, `piece`, the hypotheses first).
For `V = ∅`, `M` is annihilated by all variables, hence finite dimensional over `ℂ`; the grading is
an internal direct sum, so only finitely many pieces are nonzero: take `P` to be the `Finsupp`-sum
of `(dim (piece u)) • X^u` over those `u`, and use `IsGrading.eq_bot_of_neg` for negative degrees.
For the step `V = insert x s` (with `x ∉ s`), put `i` the first coordinate of `x` and `e` the weight
`wZ N x`. Let `C` be `M ⧸ (X x • ⊤)` with pieces the images of `piece u`, and let `K` be the kernel
of multiplication by `X x` on `M(-e)`, i.e. the submodule of `M` of elements killed by `X x`, with
pieces `piece (u - e) ⊓ K`. Both inherit an `IsGrading` with the same `eq_bot_of_neg` property, are
finitely generated, have finite dimensional pieces, and are annihilated by every variable outside
`s` (the variable `x` annihilates `K` and `C` by construction). Apply the induction hypothesis to
both, obtaining `P_C` and `P_K`, and set `P` to be `P_C - P_K`.
Rank-nullity for the multiplication map from `piece (u - e)` to `piece u` (its image is
`piece u ⊓ (X x • ⊤)`, using `DirectSum.IsInternal.submodule_iSupIndep` and the internal
decomposition) gives that the difference of the dimensions of `piece u` and `piece (u - e)` equals
the difference of the dimensions of the pieces of `C` and `K`. With `β'` the vector obtained from
`β` by replacing the `i`-th entry by `β i - 1`, the identity `kFun_diff` in `GradedHilbDefs` gives
that the difference `kFun β P u - kFun β P (u - e)` equals `kFun β' P u`. Hence the function `F`
sending `u` to `dim (piece u) - kFun β P u` satisfies `F u = F (u - e)` for every `u`; iterating
gives `F u = F (u - n • e)`, and for `n` large the `i`-th coordinate of `u - n • e` is negative, so
`F` vanishes by `IsGrading.eq_bot_of_neg` and `kFun_eq_zero_of_neg`. Note `β i ≥ 1` because `x ∈ V`. -/
theorem hilb_serre_poly (N : ℕ) (V : Finset (Fin (N + 1) × Fin 2))
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MR N) M] [IsScalarTower ℂ (MR N) M]
    (piece : (Fin (N + 1) →₀ ℤ) → Submodule ℂ M) (hg : IsGrading N piece)
    (hfin : Module.Finite (MR N) M) (hfd : ∀ u, Module.Finite ℂ ↥(piece u))
    (hV : ∀ v ∉ V, ∀ m : M, (MvPolynomial.X v : MR N) • m = 0) :
    ∃ P : MvPolynomial (Fin (N + 1)) ℚ,
      ∀ u, (Module.finrank ℂ ↥(piece u) : ℚ) =
        kFun N (fun i => (V.filter (fun v => v.1 = i)).card) P u :=
  hilb_serre_step N
    (fun _ _ _ _ _ piece hg hfin hfd h => hilb_serre_empty piece hg hfin hfd h)
    (fun _ _ _ _ _ piece x hg => isGrading_quoPiece piece x hg)
    (fun _ _ _ _ _ piece x hg => isGrading_kerPiece piece x hg)
    (fun _ _ _ _ _ piece x hg hfd u => finrank_relation piece x hg hfd u)
    V M piece hg hfin hfd hV

end Work.BW

end

/- SOURCE: Submission.Work.BW.quotient_isGrading -/
section


/-!
# The quotient of a multihomogeneous ideal is a graded module

Let `R = MR N = ℂ[X_{i,j}]` be the coordinate ring of `(P¹)^{N+1}`, multigraded by
`Fin (N+1) →₀ ℤ` through `wZ N` (both variables of an `i`-th factor receive weight `eᵢ`),
with graded pieces `pieceZ N u`.  For a multihomogeneous ideal `I`, the quotient `R ⧸ I` is
again a `wZ`-graded `R`-module, its graded pieces are the images of the `pieceZ N u`, they are
finite dimensional over `ℂ`, and their dimensions are the values of `hilbIdeal`.

The main mathematical content is that a multihomogeneous ideal is the sum of its graded pieces
(`iSup_pieceZ_inf`), together with the identification of the `ℤ`-grading `wZ` with the
`ℕ`-grading `mdeg` on the non-negative cone (`weight_wZ_eq_iff`, `pieceZ_castF_eq_homPiece`).
-/

namespace Work.BW

open MvPolynomial
open HilbSerre

variable {N : ℕ}

/-! ### Weight computations for the two gradings `wZ` (into `ℤ^{N+1}`) and `mdeg` (into `ℕ^{N+1}`) -/

theorem bwDuplicate627_castF_mdeg (v : Fin (N + 1) × Fin 2) : castF (mdeg N v) = wZ N v := by
  ext i
  rw [castF_apply, mdeg, wZ, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem bwDuplicate627_castF_injective : Function.Injective (castF (N := N)) := by
  intro a b h
  ext i
  have h2 := congrArg (fun f : Fin (N + 1) →₀ ℤ => f i) h
  simp only [castF_apply] at h2
  exact_mod_cast h2

private theorem bwLocal627_weight_mdeg_apply (D : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    (Finsupp.weight (mdeg N) D) i = ∑ x, D x * (mdeg N x) i := by
  rw [Finsupp.weight_eq_sum]
  rw [show (∑ i, D i • mdeg N i)
      = ∑ i ∈ (Finset.univ : Finset (Fin (N + 1) × Fin 2)), D i • mdeg N i from rfl]
  rw [Finset.sum_apply']
  exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.smul_apply, smul_eq_mul]

theorem weight_wZ_apply (D : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    (Finsupp.weight (wZ N) D) i = ∑ x, (D x : ℤ) * (wZ N x) i := by
  rw [Finsupp.weight_eq_sum]
  rw [show (∑ i, D i • wZ N i)
      = ∑ i ∈ (Finset.univ : Finset (Fin (N + 1) × Fin 2)), D i • wZ N i from rfl]
  rw [Finset.sum_apply']
  exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.smul_apply, nsmul_eq_mul]

/-- The two weight functions agree, after casting `ℕ^{N+1}` to `ℤ^{N+1}`. -/
theorem castF_weight (D : Fin (N + 1) × Fin 2 →₀ ℕ) :
    castF (Finsupp.weight (mdeg N) D) = Finsupp.weight (wZ N) D := by
  ext i
  rw [castF_apply, bwLocal627_weight_mdeg_apply, weight_wZ_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_mul]; congr 1
  rw [mdeg, wZ, Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> simp

/-- Every coordinate of `weight (wZ N) D` is non-negative. -/
theorem weight_wZ_nonneg (D : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    0 ≤ (Finsupp.weight (wZ N) D) i := by
  rw [weight_wZ_apply]
  refine Finset.sum_nonneg fun x _ => ?_
  refine mul_nonneg (by positivity) ?_
  rw [wZ, Finsupp.single_apply]; split_ifs <;> norm_num

/-- On a non-negative multidegree, the `wZ`-grading coincides with the `mdeg`-grading. -/
theorem weight_wZ_eq_iff (u : Fin (N + 1) →₀ ℤ) (hu : ∀ i, 0 ≤ u i)
    (d : Fin (N + 1) × Fin 2 →₀ ℕ) :
    (Finsupp.weight (wZ N) d = u) ↔ (Finsupp.weight (mdeg N) d = toNatF u) := by
  constructor
  · intro h
    have h2 : castF (Finsupp.weight (mdeg N) d) = u := by rw [castF_weight]; exact h
    have h3 : toNatF (castF (Finsupp.weight (mdeg N) d)) = toNatF u := congrArg toNatF h2
    rw [toNatF_castF] at h3
    exact h3
  · intro h
    rw [← castF_weight, h, castF_toNatF u hu]

/-- Summing the coordinates of `weight (mdeg N) D` gives the ordinary total degree. -/
theorem weight_sum_coord_mdeg (D : Fin (N + 1) × Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : Fin (N + 1) × Fin 2 => ∑ i, (mdeg N v) i) D
      = ∑ i, (Finsupp.weight (mdeg N) D) i := by
  have h1 : Finsupp.weight (fun v : Fin (N + 1) × Fin 2 => ∑ i, (mdeg N v) i) D
      = ∑ v, ∑ i, D v * (mdeg N v) i := by
    rw [Finsupp.weight_eq_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]
  have h2 : ∑ i, (Finsupp.weight (mdeg N) D) i = ∑ i, ∑ v, D v * (mdeg N v) i :=
    Finset.sum_congr rfl fun i _ => bwLocal627_weight_mdeg_apply D i
  rw [h1, h2, Finset.sum_comm]

/-! ### The graded pieces of `MR N` -/

/-- Each multigraded piece of the `mdeg`-grading is finite dimensional over `ℂ`. -/
theorem homPiece_finite (d : Fin (N + 1) →₀ ℕ) :
    Module.Finite ℂ ↥(homPiece N d) := by
  have hW0 : ∀ v : Fin (N + 1) × Fin 2, (∑ i, (mdeg N v) i) ≠ 0 := by
    intro v
    have hv : ∑ i, (mdeg N v) i = 1 := by
      simp only [mdeg, Finsupp.single_apply]
      rw [Finset.sum_ite_eq Finset.univ v.1 (fun _ => 1), if_pos (Finset.mem_univ v.1)]
    rw [hv]; norm_num
  have hfin : ({(D : Fin (N + 1) × Fin 2 →₀ ℕ) | Finsupp.weight (mdeg N) D = d}).Finite := by
    refine Set.Finite.subset
      (Finsupp.finite_of_nat_weight_eq (fun v => ∑ i, (mdeg N v) i) hW0 (∑ i, d i)) ?_
    intro D hD
    simp only [Set.mem_ofPred_eq] at hD ⊢
    rw [weight_sum_coord_mdeg, hD]
  rw [homPiece, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    ← MvPolynomial.restrictSupport]
  haveI := hfin.to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ _)

/-- Every `wZ`-graded piece of `MR N` is contained in the corresponding `mdeg`-graded piece. -/
theorem pieceZ_le_homPiece (u : Fin (N + 1) →₀ ℤ) : pieceZ N u ≤ homPiece N (toNatF u) := by
  intro p hp
  rw [mem_pieceZ] at hp
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  intro d hd
  have h1 : Finsupp.weight (wZ N) d = u := hp hd
  have h2 : castF (Finsupp.weight (mdeg N) d) = u := by rw [castF_weight]; exact h1
  have h3 : toNatF (castF (Finsupp.weight (mdeg N) d)) = toNatF u := congrArg toNatF h2
  rw [toNatF_castF] at h3
  exact h3

/-- On the non-negative cone the two gradings have the same pieces. -/
theorem pieceZ_castF_eq_homPiece (d : Fin (N + 1) →₀ ℕ) :
    pieceZ N (castF d) = homPiece N d := by
  apply le_antisymm
  · calc pieceZ N (castF d) ≤ homPiece N (toNatF (castF d)) := pieceZ_le_homPiece (castF d)
      _ = homPiece N d := by rw [toNatF_castF]
  · intro p hp
    rw [mem_pieceZ]
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
    intro m hm
    have h1 : Finsupp.weight (mdeg N) m = d := hp hm
    have h2 : Finsupp.weight (wZ N) m = castF d := by rw [← castF_weight, h1]
    exact h2

/-- Every `wZ`-graded piece of `MR N` is finite dimensional over `ℂ`. -/
theorem pieceZ_finite (u : Fin (N + 1) →₀ ℤ) : Module.Finite ℂ ↥(pieceZ N u) :=
  Module.Finite.iff_fg.mpr
    (Submodule.FG.of_le (Module.Finite.iff_fg.mp (homPiece_finite (toNatF u)))
      (pieceZ_le_homPiece u))

/-- Graded pieces of negative multidegree vanish. -/
theorem pieceZ_eq_bot_of_neg (u : Fin (N + 1) →₀ ℤ) (h : ∃ i, u i < 0) :
    pieceZ N u = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_pieceZ] at hp
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hd
  have hw := hp hd
  obtain ⟨i, hi⟩ := h
  have h2 := congrArg (fun f : Fin (N + 1) →₀ ℤ => f i) hw
  have h3 : 0 ≤ (Finsupp.weight (wZ N) d) i := weight_wZ_nonneg d i
  rw [h2] at h3
  omega

/-! ### Weighted homogeneous components -/

/-- On a non-negative multidegree the `wZ`- and `mdeg`-components agree. -/
theorem weightedHomogeneousComponent_wZ_eq_of_nonneg (u : Fin (N + 1) →₀ ℤ)
    (hu : ∀ i, 0 ≤ u i) (p : MR N) :
    MvPolynomial.weightedHomogeneousComponent (wZ N) u p
      = MvPolynomial.weightedHomogeneousComponent (mdeg N) (toNatF u) p := by
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent (w := wZ N) u p d,
    MvPolynomial.coeff_weightedHomogeneousComponent (w := mdeg N) (toNatF u) p d]
  by_cases h : Finsupp.weight (wZ N) d = u
  · rw [if_pos h, if_pos ((weight_wZ_eq_iff u hu d).mp h)]
  · rw [if_neg h, if_neg]
    intro hc
    exact h ((weight_wZ_eq_iff u hu d).mpr hc)

/-- Components of negative multidegree vanish. -/
theorem weightedHomogeneousComponent_wZ_eq_zero_of_neg (u : Fin (N + 1) →₀ ℤ)
    (h : ∃ i, u i < 0) (p : MR N) :
    MvPolynomial.weightedHomogeneousComponent (wZ N) u p = 0 := by
  apply MvPolynomial.weightedHomogeneousComponent_eq_zero'
  intro d _ hc
  obtain ⟨i, hi⟩ := h
  have h2 := congrArg (fun f : Fin (N + 1) →₀ ℤ => f i) hc
  have h3 : 0 ≤ (Finsupp.weight (wZ N) d) i := weight_wZ_nonneg d i
  rw [h2] at h3
  omega

/-! ### The ideal is the sum of its graded pieces -/

/-- A multihomogeneous ideal is the sum of its `mdeg`-graded pieces. -/
theorem iSup_homPiece_inf (I : Ideal (MR N)) (hI : MultiHom N I) :
    (⨆ d : Fin (N + 1) →₀ ℕ, homPiece N d ⊓ I.restrictScalars ℂ) = I.restrictScalars ℂ := by
  classical
  apply le_antisymm
  · exact iSup_le fun d => inf_le_right
  · intro x hx
    letI : DirectSum.Decomposition (homPiece N) := MvPolynomial.weightedDecomposition ℂ (mdeg N)
    rw [← DirectSum.sum_support_decompose (homPiece N) x]
    refine Submodule.sum_mem _ fun d _ => ?_
    refine Submodule.mem_iSup_of_mem d ?_
    refine ⟨(DirectSum.decompose (homPiece N) x d).2, ?_⟩
    have hdec : ((DirectSum.decompose (homPiece N) x) d : MR N)
        = MvPolynomial.weightedHomogeneousComponent (mdeg N) d x := by
      rw [← DirectSum.Decomposition.decompose'_eq]
      exact MvPolynomial.weightedDecomposition.decompose'_apply ℂ (mdeg N) x d
    rw [hdec]
    exact hI x hx d

/-- A multihomogeneous ideal is the sum of its `wZ`-graded pieces. -/
theorem iSup_pieceZ_inf (I : Ideal (MR N)) (hI : MultiHom N I) :
    (⨆ u : Fin (N + 1) →₀ ℤ, pieceZ N u ⊓ I.restrictScalars ℂ) = I.restrictScalars ℂ := by
  apply le_antisymm
  · exact iSup_le fun u => inf_le_right
  · calc I.restrictScalars ℂ
        = ⨆ d : Fin (N + 1) →₀ ℕ, homPiece N d ⊓ I.restrictScalars ℂ :=
          (iSup_homPiece_inf I hI).symm
      _ ≤ ⨆ u : Fin (N + 1) →₀ ℤ, pieceZ N u ⊓ I.restrictScalars ℂ := by
          refine iSup_le fun d => ?_
          rw [← pieceZ_castF_eq_homPiece d]
          exact le_iSup (fun u => pieceZ N u ⊓ I.restrictScalars ℂ) (castF d)

/-! ### The main statement -/

set_option maxHeartbeats 4000000 in
theorem quotient_isGrading (N : ℕ) (I : Ideal (MR N)) (hI : MultiHom N I) :
    IsGrading N (fun u => Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap (pieceZ N u)) ∧
      Module.Finite (MR N) (MR N ⧸ I) ∧
      (∀ u, Module.Finite ℂ
        ↥(Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap (pieceZ N u))) ∧
      (∀ u, Module.finrank ℂ
          ↥(Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap (pieceZ N u)) = hilbIdeal N I u) := by
  classical
  have hA : DirectSum.IsInternal (pieceZ N) := by
    letI : DirectSum.Decomposition (pieceZ N) := MvPolynomial.weightedDecomposition ℂ (wZ N)
    exact DirectSum.Decomposition.isInternal (pieceZ N)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the images of the graded pieces form an internal direct sum
    have h := isInternal_map_mkQ (pieceZ N) (fun u => pieceZ N u ⊓ I.restrictScalars ℂ)
      (fun u => inf_le_left) hA
    rw [iSup_pieceZ_inf I hI] at h
    exact h
  · -- multiplication by a variable shifts the grading
    intro v u m hm
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hm
    refine Submodule.mem_map.mpr ⟨(MvPolynomial.X v : MR N) * x, ?_, ?_⟩
    · rw [mem_pieceZ, show u + wZ N v = wZ N v + u from add_comm _ _]
      exact (MvPolynomial.isWeightedHomogeneous_X ℂ (wZ N) v).mul ((mem_pieceZ N u x).mp hx)
    · show (Ideal.Quotient.mkₐ ℂ I) ((MvPolynomial.X v : MR N) * x)
          = (MvPolynomial.X v) • (Ideal.Quotient.mkₐ ℂ I) x
      first
      | (rw [map_mul, Algebra.smul_def]; rfl)
      | (rw [map_mul]
         exact (Algebra.smul_def (MvPolynomial.X v) ((Ideal.Quotient.mkₐ ℂ I) x)).symm)
      | (rw [← Ideal.Quotient.mk_eq_mk,
            ← Submodule.Quotient.mk_smul (p := (I : Submodule (MR N) (MR N)))
              (MvPolynomial.X v) x]
         simp)
  · -- pieces of negative multidegree vanish
    intro u hu
    rw [pieceZ_eq_bot_of_neg u hu, Submodule.map_bot]
  · exact Module.Finite.quotient (MR N) I
  · intro u
    haveI : Module.Finite ℂ ↥(pieceZ N u) := pieceZ_finite u
    exact Module.Finite.map (pieceZ N u) (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  · intro u
    rw [hilbIdeal]
    have hkerm : (Ideal.Quotient.mkₐ ℂ I).toLinearMap.ker = I.restrictScalars ℂ := by
      ext x
      rw [LinearMap.mem_ker, Submodule.restrictScalars_mem,
        show (Ideal.Quotient.mkₐ ℂ I).toLinearMap x = Ideal.Quotient.mk I x from rfl]
      exact Ideal.Quotient.eq_zero_iff_mem
    have hker : ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (pieceZ N u).subtype).ker
        = Submodule.comap (pieceZ N u).subtype (I.restrictScalars ℂ) := by
      rw [LinearMap.ker_comp, hkerm]
    have hrange : ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (pieceZ N u).subtype).range
        = Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap (pieceZ N u) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hrange]
    rw [← hker]
    exact (LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange
      ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (pieceZ N u).subtype))).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.hilb_serre_input -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW


/-- The fibre of `Finset.univ ⊆ Fin (N+1) × Fin 2` over the first coordinate has cardinality `2`. -/
theorem card_univ_filter_fst (N : ℕ) (i : Fin (N + 1)) :
    (Finset.univ.filter (fun v : Fin (N + 1) × Fin 2 => v.1 = i)).card = 2 := by
  rw [← Fintype.card_subtype (fun v : Fin (N + 1) × Fin 2 => v.1 = i), ← Fintype.card_fin 2]
  exact Fintype.card_congr
    { toFun := fun v => v.1.2
      invFun := fun j => ⟨(i, j), rfl⟩
      left_inv := fun v => Subtype.ext (Prod.ext v.2.symm rfl)
      right_inv := fun j => rfl }

/-- Multigraded Hilbert–Serre for a quotient by a multihomogeneous ideal of the coordinate ring
`R = MR N = ℂ[X_{i,0}, X_{i,1}]` (graded so that both variables of the `i`-th factor have degree
`e_i`): there is a single polynomial `Q : MvPolynomial (Fin (N+1)) ℚ` whose binomial kernel `kFun`
with multiplicities `2` reproduces every graded piece dimension of `R/J`, and the same with
`J = ⊤`.
Intended proof: instantiate `hilb_serre_poly` with `M := (MR N) ⧸ J`, the grading given by the
images of `pieceZ N u`, and `V = univ` (so the multiplicity vector `fun i => (univ.filter
(·.1 = i)).card` is the constant `2`); the needed package (grading, `Module.Finite`, finite pieces,
and `finrank = hilbIdeal`) is stated in `Submission.Work.BW.quotient_isGrading` (in flight). -/
theorem hilb_serre_input (N : ℕ) :
    ∀ (J : Ideal (MR N)), MultiHom N J →
      ∃ Q : MvPolynomial (Fin (N + 1)) ℚ, ∀ u : Fin (N + 1) →₀ ℤ,
        (hilbIdeal N J u : ℚ) = kFun N (fun _ => 2) Q u := by
  intro J hJ
  obtain ⟨hgrad, hfin, hfd, hfr⟩ := quotient_isGrading N J hJ
  obtain ⟨P, hP⟩ := hilb_serre_poly N Finset.univ (MR N ⧸ J)
    (fun u => Submodule.map (Ideal.Quotient.mkₐ ℂ J).toLinearMap (pieceZ N u))
    hgrad hfin hfd (fun v hv => absurd (Finset.mem_univ v) hv)
  refine ⟨P, fun u => ?_⟩
  have hβ : (fun i : Fin (N + 1) =>
      (Finset.univ.filter (fun v : Fin (N + 1) × Fin 2 => v.1 = i)).card) = fun _ => 2 :=
    funext fun i => card_univ_filter_fst N i
  rw [hβ] at hP
  rw [← hfr u]
  exact hP u

end Work.BW

end

/- SOURCE: Submission.Work.BW.count_eq_primLen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Counting the occurrences of a minimal prime in a prime series

Let `I` be an ideal of a commutative ring `R` and let `P : Fin k → Ideal R` be a family of
prime ideals containing `I`.  Suppose that, at *every* prime `q ⊇ I`, the length of the
localization `(R/I)_q` equals the sum of the lengths `(R/P j)_q`:

`locLenAt q hq I = ∑ j, locLenAt q hq (P j)`.

Then for every minimal prime `q` of `I`, the number of indices `j` with `P j = q` is exactly
the multiplicity `primLen I q = length((R/I)_q)` of `I` at `q`.

The point is that for `q ∈ I.minimalPrimes` and `I ≤ P j` with `P j` prime, the localization
`(R/P j)_q` has length `1` when `P j = q` and length `0` otherwise: if `P j ≤ q` then
minimality of `q` forces `P j = q`, so `P j ≠ q` implies `P j ⊄ q` and the localization
vanishes.  Summing the indicator functions gives the count.
-/

namespace Work.BW

/-- For a minimal prime `q` of `I` and a prime `P j ⊇ I`, the local length of `P j` at `q`
is the indicator of `P j = q`. -/
private theorem bwLocal629_locLenAt_eq_indicator {N : ℕ} (I : Ideal (MR N)) (Pj : Ideal (MR N))
    (hprime : Pj.IsPrime) (hle : I ≤ Pj) (q : Ideal (MR N)) (hq : q ∈ I.minimalPrimes) :
    locLenAt q hq.1.1 Pj = if Pj = q then (1 : ℕ∞) else 0 := by
  classical
  by_cases h : Pj = q
  · rw [h, locLenAt_self q hq.1.1]
    simp
  · -- `Pj ⊄ q`: otherwise minimality of `q` over `I` forces `Pj = q`.
    have hle' : ¬ Pj ≤ q := fun hle'' =>
      h (le_antisymm hle'' (hq.2 ⟨hprime, hle⟩ hle''))
    rw [locLenAt_eq_zero_of_not_le q hq.1.1 Pj hle']
    simp [h]

theorem count_eq_primLen {N : ℕ} (I : Ideal (MR N)) (k : ℕ) (P : Fin k → Ideal (MR N))
    (hprime : ∀ j, (P j).IsPrime) (hle : ∀ j, I ≤ P j)
    (hlen : ∀ (q : Ideal (MR N)) (hq : q.IsPrime), I ≤ q →
      locLenAt q hq I = ∑ j, locLenAt q hq (P j))
    (q : Ideal (MR N)) (hq : q ∈ I.minimalPrimes) :
    (Finset.univ.filter (fun j : Fin k => P j = q)).card = (primLen I q).toNat := by
  classical
  have hIq : I ≤ q := hq.1.2
  have hsum : locLenAt q hq.1.1 I = ∑ j, locLenAt q hq.1.1 (P j) := hlen q hq.1.1 hIq
  have hfinal : primLen I q = ((Finset.univ.filter (fun j : Fin k => P j = q)).card : ℕ∞) := by
    rw [primLen_eq_locLenAt I q hq.1.1, hsum]
    trans (∑ j : Fin k, if P j = q then (1 : ℕ∞) else 0)
    · exact Finset.sum_congr rfl fun j _ => bwLocal629_locLenAt_eq_indicator I (P j) (hprime j) (hle j) q hq
    · exact sum_ite_eq_card (fun j : Fin k => P j = q)
  simpa using (congrArg ENat.toNat hfinal).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.hilbIdeal_colon_add -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The colon/sup dimension identity for the multigraded Hilbert function

With `R = MR N = ℂ[X_{i,j}]` graded by `wZ N` (both variables of the `i`-th factor having
weight the basis vector `e_i`), `J` a multihomogeneous ideal and `x` homogeneous of
`ℕ`-multidegree `d`, multiplication by `x` fits into the exact sequence of graded vector spaces

`(R/J : x)(-d) --x--> R/J --> R/(J + (x)) --> 0`.

Taking dimensions in degree `u` gives

`hilbIdeal N J u = hilbIdeal N (colonSpan J x) (u - castF d) + hilbIdeal N (J ⊔ (x)) u`.

The crucial graded input is that every element of `(R/J)_u` lying in `(J + (x))/J` is the image
of multiplication by `x` on `(R/J)_{u - d}` (`exists_sub_mul_mem_of_mem`, a consequence of the
multiplicativity of the weighted homogeneous components `comp_mul_of_mem`).
-/

set_option linter.style.haveILetI false

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-- Multiplication by an element homogeneous of `ℕ`-multidegree `d` maps the `ℤ`-graded piece
`u - castF d` into the piece `u`. -/
theorem mul_mem_pieceZ {d : Fin (N + 1) →₀ ℕ} {x : MR N}
    (hx : x ∈ homPiece N d) (u : Fin (N + 1) →₀ ℤ) {p : MR N}
    (hp : p ∈ pieceZ N (u - castF d)) : x * p ∈ pieceZ N u := by
  have hxZ : x ∈ pieceZ N (castF d) := by rwa [homPiece_eq_pieceZ] at hx
  have h1 : x * p ∈ pieceZ N (castF d) * pieceZ N (u - castF d) :=
    Submodule.mul_mem_mul hxZ hp
  have h2 := pieceZ_mul (N := N) (castF d) (u - castF d) h1
  rwa [add_sub_cancel] at h2

/-- **Key step.**  If `y` lies in the graded piece of degree `u` and in `J ⊔ (x)`, then `y` is
congruent modulo `J` to `x * p` for some `p` in the graded piece of degree `u - deg x`. -/
theorem exists_sub_mul_mem_of_mem (J : Ideal (MR N)) (hJ : MultiHomZ N J)
    (d : Fin (N + 1) →₀ ℕ) {x : MR N} (hx : x ∈ homPiece N d) (u : Fin (N + 1) →₀ ℤ)
    {y : MR N} (hyA : y ∈ pieceZ N u) (hyJ : y ∈ J ⊔ Ideal.span {x}) :
    ∃ p : MR N, p ∈ pieceZ N (u - castF d) ∧ y - x * p ∈ J := by
  have hxZ : x ∈ pieceZ N (castF d) := by rwa [homPiece_eq_pieceZ] at hx
  obtain ⟨i, hi, s, hs, his⟩ := Submodule.mem_sup.mp hyJ
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hs
  refine ⟨MvPolynomial.weightedHomogeneousComponent (wZ N) (u - castF d) r,
    MvPolynomial.weightedHomogeneousComponent_mem (wZ N) r _, ?_⟩
  have hy : y = i + x * r := his.symm
  have hcomp := comp_mul_of_mem hxZ r u
  have hπy : MvPolynomial.weightedHomogeneousComponent (wZ N) u y = y :=
    MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same hyA
  have hy' : y = MvPolynomial.weightedHomogeneousComponent (wZ N) u i +
      x * MvPolynomial.weightedHomogeneousComponent (wZ N) (u - castF d) r := by
    rw [hπy.symm, hy, map_add, hcomp]
  have hsub : y - x * MvPolynomial.weightedHomogeneousComponent (wZ N) (u - castF d) r =
      MvPolynomial.weightedHomogeneousComponent (wZ N) u i := by
    rw [hy']; abel
  rw [hsub]
  exact hJ i hi u

theorem hilbIdeal_colon_add {N : ℕ} (J : Ideal (MR N)) (hJ : MultiHomZ N J)
    (d : Fin (N + 1) →₀ ℕ) (x : MR N) (hx : x ∈ homPiece N d) (u : Fin (N + 1) →₀ ℤ) :
    hilbIdeal N J u = hilbIdeal N (colonSpan J x) (u - castF d)
      + hilbIdeal N (J ⊔ Ideal.span {x}) u := by
  classical
  have hxZ : x ∈ pieceZ N (castF d) := by rwa [homPiece_eq_pieceZ] at hx
  haveI : Module.Finite ℂ ↥(pieceZ N u) := finite_pieceZ u
  simp only [hilbIdeal]
  set A : Submodule ℂ (MR N) := pieceZ N u with hA
  set B : Submodule ℂ (MR N) := pieceZ N (u - castF d) with hB
  set P : Submodule ℂ ↥A := Submodule.comap A.subtype (J.restrictScalars ℂ) with hP
  set Q : Submodule ℂ ↥A :=
    Submodule.comap A.subtype ((J ⊔ Ideal.span {x}).restrictScalars ℂ) with hQ
  set P' : Submodule ℂ ↥B :=
    Submodule.comap B.subtype ((colonSpan J x).restrictScalars ℂ) with hP'
  have hle : P ≤ Q := by
    intro z hz
    rw [hP, Submodule.mem_comap, Submodule.restrictScalars_mem] at hz
    rw [hQ, Submodule.mem_comap, Submodule.restrictScalars_mem]
    exact Submodule.mem_sup_left hz
  have hmul : ∀ b : ↥B, (x * (b : MR N)) ∈ A := by
    intro b
    rw [hA]
    exact mul_mem_pieceZ hx u b.2
  let mulX : ↥B →ₗ[ℂ] ↥A :=
    LinearMap.codRestrict A ((LinearMap.mulLeft ℂ x).comp B.subtype) hmul
  have hmulX_apply : ∀ b : ↥B, ((mulX b : ↥A) : MR N) = x * (b : MR N) := fun b => rfl
  set ψ : ↥B →ₗ[ℂ] (↥A ⧸ P) := P.mkQ.comp mulX with hψ
  -- the kernel of `ψ` is `(J : x) ∩ B`
  have hker : ψ.ker = P' := by
    rw [hψ, hP', hP]
    ext b
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.restrictScalars_mem, hmulX_apply]
    rw [mem_colonSpan]
    constructor
    · intro h; rwa [mul_comm] at h
    · intro h; rwa [mul_comm]
  -- the range of `ψ` is `((J + (x)) ∩ A) / (J ∩ A)`
  have hrange : ψ.range = Submodule.map P.mkQ Q := by
    rw [hψ, LinearMap.range_comp]
    refine le_antisymm ?_ ?_
    · apply Submodule.map_mono
      intro z hz
      rw [LinearMap.mem_range] at hz
      obtain ⟨b, rfl⟩ := hz
      rw [hQ, Submodule.mem_comap, Submodule.restrictScalars_mem]
      simp only [Submodule.subtype_apply]
      rw [hmulX_apply]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
    · intro z hz
      obtain ⟨y, hyQ, hyz⟩ := Submodule.mem_map.mp hz
      rw [← hyz]
      have hyJ : (y : MR N) ∈ J ⊔ Ideal.span {x} := by
        rw [hQ, Submodule.mem_comap, Submodule.restrictScalars_mem] at hyQ
        exact hyQ
      have hyA : (y : MR N) ∈ pieceZ N u := by rw [← hA]; exact y.2
      obtain ⟨p, hpA, hpJ⟩ := exists_sub_mul_mem_of_mem J hJ d hx u hyA hyJ
      have hpB : p ∈ B := by rw [hB]; exact hpA
      refine Submodule.mem_map.mpr ⟨mulX (⟨p, hpB⟩ : ↥B),
        LinearMap.mem_range.mpr ⟨(⟨p, hpB⟩ : ↥B), rfl⟩, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hP,
        Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.subtype_apply]
      have h' : x * p - y ∈ J := by
        have := neg_mem hpJ
        rwa [neg_sub] at this
      simpa [hmulX_apply] using h'
  have key1 : Module.finrank ℂ (↥A ⧸ P) =
      Module.finrank ℂ (↥A ⧸ Q) + Module.finrank ℂ (Submodule.map P.mkQ Q) := by
    rw [← Submodule.finrank_quotient_add_finrank (Q.map P.mkQ),
      LinearEquiv.finrank_eq (Submodule.quotientQuotientEquivQuotient P Q hle)]
  have key2 : Module.finrank ℂ (Submodule.map P.mkQ Q) =
      Module.finrank ℂ (↥B ⧸ P') := by
    rw [← hrange, ← hker]
    exact (LinearEquiv.finrank_eq ψ.quotKerEquivRange).symm
  rw [key1, key2]
  exact add_comm _ _

end Work.BW

end

/- SOURCE: Submission.Work.BW.homogeneous_colon_prime -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-- The colon of `J` by `x` is the annihilator of the image of `x` in `R ⧸ J`. -/
private theorem bwLocal631_colonSpan_eq_colon_mk (J : Ideal (MR N)) (x : MR N) :
    colonSpan J x =
      (⊥ : Submodule (MR N) (MR N ⧸ J)).colon {Ideal.Quotient.mk J x} := by
  rw [colonSpan, Submodule.bot_colon', ← Submodule.annihilator_map_mkQ_eq_colon, Submodule.map_span]
  congr 1
  simp [Set.image_singleton]

/-- `colonSpan J 1 = J`. -/
private theorem bwLocal631_colonSpan_one (J : Ideal (MR N)) : colonSpan J (1 : MR N) = J := by
  ext a
  rw [mem_colonSpan]
  simp

/-- An element whose multihomogeneous components all lie in `J` lies in `J`. -/
private theorem bwLocal631_mem_of_components_mem {J : Ideal (MR N)} (hJ : MultiHomZ N J) {p : MR N}
    (h : ∀ u, weightedHomogeneousComponent (wZ N) u p ∈ J) : p ∈ J := by
  rw [← sum_weightedHomogeneousComponent (wZ N) p]
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := wZ N) p)]
  exact Submodule.sum_mem J (fun u _ => h u)

/-- If `p ≤ (J : x)` with `J` and `p` multihomogeneous, then `p ≤ (J : x_u)` for every
multihomogeneous component `x_u` of `x`. -/
private theorem bwLocal631_le_colon_component {J p : Ideal (MR N)} (hJ : MultiHomZ N J) (hp : MultiHomZ N p)
    {x : MR N} (h : p ≤ colonSpan J x) (u : Fin (N + 1) →₀ ℤ) :
    p ≤ colonSpan J (weightedHomogeneousComponent (wZ N) u x) := by
  intro f hf
  rw [mem_colonSpan]
  refine bwLocal631_mem_of_components_mem hJ (fun w => ?_)
  have hg : weightedHomogeneousComponent (wZ N) (w - u) f ∈ p := hp f hf (w - u)
  have hgx : weightedHomogeneousComponent (wZ N) (w - u) f * x ∈ J := by
    have := h hg
    rwa [mem_colonSpan] at this
  have hcomp := comp_mul_of_mem (weightedHomogeneousComponent_mem (wZ N) f (w - u)) x w
  rw [show w - (w - u) = u from by abel] at hcomp
  rw [mul_comm f (weightedHomogeneousComponent (wZ N) u x),
    comp_mul_of_mem (weightedHomogeneousComponent_mem (wZ N) x u) f w,
    mul_comm (weightedHomogeneousComponent (wZ N) u x)
      (weightedHomogeneousComponent (wZ N) (w - u) f),
    ← hcomp]
  exact hJ _ hgx w

/-- Every associated prime of `R ⧸ J` is a colon of `J`. -/
private theorem bwLocal631_ass_mem_colon (J : Ideal (MR N)) {Q : Ideal (MR N)}
    (hQ : Q ∈ associatedPrimes (MR N) (MR N ⧸ J)) :
    ∃ y : MR N, y ∉ J ∧ Q = colonSpan J y := by
  have hQ' := hQ
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hQ'
  obtain ⟨hQprime, y, hyQ⟩ := hQ'
  obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective J y
  have hy_ne : y' ∉ J := by
    intro hmem
    have hy0 : Submodule.mkQ J y' = 0 := by
      rw [Submodule.mkQ_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hyQ, hy0, Submodule.colon_singleton_zero] at hQprime
    exact hQprime.1 rfl
  exact ⟨y', hy_ne, by rw [hyQ]; exact (bwLocal631_colonSpan_eq_colon_mk J y').symm⟩

theorem homogeneous_colon_prime {N : ℕ} (J : Ideal (MR N)) (hJ : MultiHomZ N J)
    (h : J ≠ ⊤) :
    ∃ (d : Fin (N + 1) →₀ ℕ) (x : MR N), x ∈ homPiece N d ∧ x ∉ J ∧
      (colonSpan J x).IsPrime ∧ MultiHomZ N (colonSpan J x) ∧ J ≤ colonSpan J x := by
  classical
  have h1J : (1 : MR N) ∉ J := fun hmem => h ((Ideal.eq_top_iff_one J).mpr hmem)
  -- the family of colons of `J`
  set S : Set (Ideal (MR N)) := {q | ∃ x : MR N, x ∉ J ∧ q = colonSpan J x} with hS_def
  have hS_ne : S.Nonempty := ⟨J, 1, h1J, (bwLocal631_colonSpan_one J).symm⟩
  obtain ⟨p, hp_max⟩ :=
    WellFoundedGT.exists_maximal (inferInstance : WellFoundedGT (Ideal (MR N))) S hS_ne
  have hpS : p ∈ S := hp_max.1
  have hpmax : ∀ b ∈ S, p ≤ b → b ≤ p := hp_max.2
  obtain ⟨x, hxJ, hpx⟩ := hpS
  -- `p` is prime
  have hp_ne_top : p ≠ ⊤ := by
    intro htop
    have h1p : (1 : MR N) ∈ p := htop ▸ Submodule.mem_top
    rw [hpx, mem_colonSpan] at h1p
    exact hxJ (by simpa using h1p)
  have hp_prime : p.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨hp_ne_top, ?_⟩
    intro a b hab
    by_cases ha : a ∈ p
    · exact Or.inl ha
    · refine Or.inr ?_
      have haxJ : a * x ∉ J := fun hmem => ha (by rw [hpx, mem_colonSpan]; exact hmem)
      have hle : p ≤ colonSpan J (a * x) := by
        intro f hf
        rw [mem_colonSpan]
        have hfx : f * x ∈ J := by
          have := hpx.le hf
          rwa [mem_colonSpan] at this
        have h1 : f * (a * x) = a * (f * x) := by ring
        rw [h1]
        exact J.mul_mem_left a hfx
      have hb_le : colonSpan J (a * x) ≤ p := hpmax _ ⟨a * x, haxJ, rfl⟩ hle
      have hab' : a * b * x ∈ J := by
        have := hpx.le hab
        rwa [mem_colonSpan] at this
      refine hb_le ?_
      rw [mem_colonSpan]
      have h2 : b * (a * x) = a * b * x := by ring
      rw [h2]
      exact hab'
  -- `p` is an associated prime of `R ⧸ J`, hence multihomogeneous
  have hp_ass : p ∈ associatedPrimes (MR N) (MR N ⧸ J) := by
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    exact ⟨hp_prime, ⟨Ideal.Quotient.mk J x, by rw [hpx]; exact bwLocal631_colonSpan_eq_colon_mk J x⟩⟩
  have hp_hom : MultiHomZ N p :=
    (multiHom_iff_multiHomZ p).mp
      (multiHom_assPrime J ((multiHom_iff_multiHomZ J).mpr hJ) p hp_ass)
  -- a multihomogeneous component of `x` not in `J`
  have hcomp : ∃ u, weightedHomogeneousComponent (wZ N) u x ∉ J := by
    by_contra hcon
    push_neg at hcon
    exact hxJ (bwLocal631_mem_of_components_mem hJ hcon)
  obtain ⟨u, huJ⟩ := hcomp
  have hxu_piece : weightedHomogeneousComponent (wZ N) u x ∈ pieceZ N u :=
    weightedHomogeneousComponent_mem (wZ N) x u
  have hxu_ne : weightedHomogeneousComponent (wZ N) u x ≠ 0 := by
    intro h0
    exact huJ (by rw [h0]; exact J.zero_mem)
  obtain ⟨d, hd⟩ : ∃ d : Fin (N + 1) →₀ ℕ, castF d = u := by
    by_contra hcon
    push_neg at hcon
    rw [pieceZ_eq_bot_of_not_mem_range (N := N) (u := u) hcon, Submodule.mem_bot] at hxu_piece
    exact hxu_ne hxu_piece
  -- the component realises the same colon
  have hle2 : p ≤ colonSpan J (weightedHomogeneousComponent (wZ N) u x) :=
    bwLocal631_le_colon_component hJ hp_hom hpx.le u
  have hle1 : colonSpan J (weightedHomogeneousComponent (wZ N) u x) ≤ p := by
    have hxu0 : Ideal.Quotient.mk J (weightedHomogeneousComponent (wZ N) u x) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact huJ
    obtain ⟨Q, hQass, hQle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
      (R := MR N) (M := MR N ⧸ J) (Ideal.Quotient.mk J (weightedHomogeneousComponent (wZ N) u x)) hxu0
    have hQ_ge : colonSpan J (weightedHomogeneousComponent (wZ N) u x) ≤ Q := by
      rw [bwLocal631_colonSpan_eq_colon_mk]
      exact hQle
    obtain ⟨y, hyJ, hQy⟩ := bwLocal631_ass_mem_colon J hQass
    exact hQ_ge.trans (hpmax Q ⟨y, hyJ, hQy⟩ (hle2.trans hQ_ge))
  have hcolon : colonSpan J (weightedHomogeneousComponent (wZ N) u x) = p := le_antisymm hle1 hle2
  refine ⟨d, weightedHomogeneousComponent (wZ N) u x, ?_, huJ, ?_, ?_, le_colonSpan J _⟩
  · rw [homPiece_eq_pieceZ, hd]
    exact hxu_piece
  · rw [hcolon]; exact hp_prime
  · rw [hcolon]; exact hp_hom

end Work.BW

end

/- SOURCE: Submission.Work.BW.colon_localize_length_add -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Length additivity for the colon of an ideal by a principal ideal: the short exact
sequence `0 → S/(I : y) --·y--> S/I → S/(I + (y)) → 0` gives
`length(S/I) = length(S/(I:y)) + length(S/(I+(y)))`. -/
theorem length_quotient_colon_span_add {S : Type*} [CommRing S] (I : Ideal S) (y : S) :
    Module.length S (S ⧸ I) =
      Module.length S (S ⧸ Submodule.colon I ↑(Ideal.span {y}))
      + Module.length S (S ⧸ (I ⊔ Ideal.span {y})) := by
  have hcomap : Submodule.comap (LinearMap.mulRight S y) (I : Submodule S S)
      = Submodule.colon I ↑(Ideal.span {y}) := by
    ext r
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, Ideal.mem_colon_span_singleton]
  have hf : Function.Injective
      (Submodule.mapQ (Submodule.colon I ↑(Ideal.span {y})) I (LinearMap.mulRight S y)
        (le_of_eq hcomap.symm)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hcomap, Submodule.mkQ_map_self]
  have hg : Function.Surjective
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {y})) := by
    intro z
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (I ⊔ Ideal.span {y}) z
    exact ⟨Submodule.mkQ I w,
      Submodule.factor_mk (le_sup_left : I ≤ I ⊔ Ideal.span {y}) w⟩
  have hmr : (LinearMap.mulRight S y).range = Ideal.span {y} := by
    ext z
    rw [LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [← ha, LinearMap.mulRight_apply]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [LinearMap.mulRight_apply, ha]⟩
  have hex : Function.Exact
      (Submodule.mapQ (Submodule.colon I ↑(Ideal.span {y})) I (LinearMap.mulRight S y)
        (le_of_eq hcomap.symm))
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {y})) := by
    rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.comap_id, Submodule.range_mapQ, hmr,
      Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  exact Module.length_eq_add_of_exact
    (Submodule.mapQ (Submodule.colon I ↑(Ideal.span {y})) I (LinearMap.mulRight S y)
      (le_of_eq hcomap.symm))
    (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {y})) hf hg hex

/-- Localization commutes with the colon of an ideal by a principal ideal. -/
theorem map_colon_span_singleton_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R) (x : R) :
    (Submodule.colon I ↑(Ideal.span {x})).map (algebraMap R S) =
      Submodule.colon (I.map (algebraMap R S)) ↑(Ideal.span {(algebraMap R S) x}) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_colon_span_singleton] at hr
    rw [Ideal.mem_comap, Ideal.mem_colon_span_singleton]
    rw [← map_mul]
    exact Ideal.mem_map_of_mem (algebraMap R S) hr
  · intro s hs
    rw [Ideal.mem_colon_span_singleton] at hs
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj M s
    have h1 : algebraMap R S a * algebraMap R S x ∈ I.map (algebraMap R S) := by
      rw [← hb, mul_assoc, mul_comm (algebraMap R S ↑b) (algebraMap R S x), ← mul_assoc]
      exact Ideal.mul_mem_right (algebraMap R S ↑b) (I.map (algebraMap R S)) hs
    have hmem : algebraMap R S (a * x) ∈ I.map (algebraMap R S) := by
      rw [map_mul]
      exact h1
    obtain ⟨m, hm, hmi⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (a * x)).mp hmem
    have hkey : IsLocalization.mk' S (m * a) ⟨m * b, M.mul_mem hm b.2⟩ ∈
        (Submodule.colon I ↑(Ideal.span {x})).map (algebraMap R S) := by
      rw [IsLocalization.mk'_mem_map_algebraMap_iff]
      exact ⟨1, M.one_mem, by
        rw [one_mul, Ideal.mem_colon_span_singleton, mul_assoc]; exact hmi⟩
    have heq : s = IsLocalization.mk' S (m * a) ⟨m * b, M.mul_mem hm b.2⟩ := by
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      simp only [map_mul]
      rw [← hb]
      ring
    rw [heq]
    exact hkey

theorem colon_localize_length_add {R : Type*} [CommRing R] (q : Ideal R) (hq : q.IsPrime)
    (J : Ideal R) (x : R) :
    locLenAt q hq J = locLenAt q hq (Submodule.colon J ↑(Ideal.span {x}))
      + locLenAt q hq (J ⊔ Ideal.span {x}) := by
  letI := hq
  have hmap_colon := map_colon_span_singleton_of_isLocalization (R := R)
    (S := Localization.AtPrime q) q.primeCompl (I := J) (x := x)
  have hmap_sup : (J ⊔ Ideal.span {x}).map (algebraMap R (Localization.AtPrime q)) =
      J.map (algebraMap R (Localization.AtPrime q))
        ⊔ Ideal.span {(algebraMap R (Localization.AtPrime q)) x} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hmain := length_quotient_colon_span_add
    (J.map (algebraMap R (Localization.AtPrime q)))
    ((algebraMap R (Localization.AtPrime q)) x)
  rw [← hmap_colon, ← hmap_sup] at hmain
  exact hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_graded_prime_series -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-! ## Auxiliary statements (temporarily local; will be imported) -/

/-! ## The graded prime series -/

/-- `J` admits a graded prime series: finitely many homogeneous primes `P j ⊇ J`, shifts
`E j`, giving the graded pieces of `R/J` and matching the lengths of the localizations. -/
private def bwLocal633_HasSeries (N : ℕ) (J : Ideal (MR N)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Ideal (MR N)) (E : Fin k → Fin (N + 1) →₀ ℕ),
    (∀ j, (P j).IsPrime) ∧ (∀ j, MultiHomZ N (P j)) ∧ (∀ j, J ≤ P j) ∧
    (∀ u : Fin (N + 1) →₀ ℤ,
      hilbIdeal N J u = ∑ j, hilbIdeal N (P j) (u - castF (E j))) ∧
    (∀ (q : Ideal (MR N)) (hq : q.IsPrime), J ≤ q →
      locLenAt q hq J = ∑ j, locLenAt q hq (P j))

private theorem bwLocal633_hasSeries_top (N : ℕ) : bwLocal633_HasSeries N ⊤ := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact j.elim0
  · intro j; exact j.elim0
  · intro j; exact j.elim0
  · intro u
    rw [hilbIdeal_top]
    simp
  · intro q hq hle
    have hmap : (⊤ : Ideal (MR N)).map (algebraMap (MR N) (Localization.AtPrime q)) = ⊤ :=
      Ideal.map_top _
    rw [show locLenAt q hq ⊤ = Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸ (⊤ : Ideal (MR N)).map
          (algebraMap (MR N) (Localization.AtPrime q))) from rfl, hmap]
    rw [Module.length_eq_zero]
    simp

private theorem bwLocal633_hasSeries_of_le (N : ℕ) (I J : Ideal (MR N)) (hIJ : I ≤ J)
    (hJ : MultiHomZ N J) : bwLocal633_HasSeries N J := by
  by_contra hcon
  have hS : ({J' : Ideal (MR N) | I ≤ J' ∧ MultiHomZ N J' ∧ ¬ bwLocal633_HasSeries N J'}).Nonempty :=
    ⟨J, hIJ, hJ, hcon⟩
  obtain ⟨J₀, hJ₀max⟩ := WellFoundedGT.exists_maximal (α := Ideal (MR N))
    (inferInstance : WellFoundedGT (Ideal (MR N)))
    ({J' : Ideal (MR N) | I ≤ J' ∧ MultiHomZ N J' ∧ ¬ bwLocal633_HasSeries N J'}) hS
  obtain ⟨⟨hIJ₀, hJ₀hom, hJ₀not⟩, hJ₀maximal⟩ := hJ₀max
  have hJ₀ne : J₀ ≠ ⊤ := fun htop => hJ₀not (htop ▸ bwLocal633_hasSeries_top N)
  obtain ⟨d, x, hxd, hxJ₀, hpprime, hphom, hJ₀leP⟩ := homogeneous_colon_prime J₀ hJ₀hom hJ₀ne
  have hxpiece : x ∈ pieceZ N (castF d) := homPiece_eq_pieceZ d ▸ hxd
  have hJ'hom : MultiHomZ N (J₀ ⊔ Ideal.span {x}) :=
    MultiHomZ.sup hJ₀hom (MultiHomZ.span_singleton hxpiece)
  have hxJ' : x ∈ J₀ ⊔ Ideal.span {x} :=
    Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)
  have hnotS : ¬ (I ≤ J₀ ⊔ Ideal.span {x} ∧ MultiHomZ N (J₀ ⊔ Ideal.span {x}) ∧
      ¬ bwLocal633_HasSeries N (J₀ ⊔ Ideal.span {x})) := by
    rintro ⟨h1, h2, h3⟩
    have hle : J₀ ⊔ Ideal.span {x} ≤ J₀ := hJ₀maximal ⟨h1, h2, h3⟩ le_sup_left
    exact hxJ₀ (hle hxJ')
  have hIJ' : I ≤ J₀ ⊔ Ideal.span {x} := hIJ₀.trans le_sup_left
  have hJ'has : bwLocal633_HasSeries N (J₀ ⊔ Ideal.span {x}) := by
    by_contra hh
    exact hnotS ⟨hIJ', hJ'hom, hh⟩
  obtain ⟨k, P, E, hprime, hhom, hle, hhilb, hlen⟩ := hJ'has
  have hspan_le : Ideal.span {x} ≤ J₀ ⊔ Ideal.span {x} := le_sup_right
  refine hJ₀not ⟨k + 1, Fin.cons (colonSpan J₀ x) P, Fin.cons d E, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases hpprime (fun i => hprime i)
  · exact Fin.cases hphom (fun i => hhom i)
  · refine Fin.cases hJ₀leP (fun i => ?_)
    exact le_sup_left.trans (hle i)
  · intro u
    rw [hilbIdeal_colon_add J₀ hJ₀hom d x hxd u, hhilb u, Fin.sum_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  · intro q hq hJ₀q
    rw [colon_localize_length_add q hq J₀ x, Fin.sum_univ_succ]
    by_cases hxq : x ∈ q
    · have hJ'q : J₀ ⊔ Ideal.span {x} ≤ q :=
        sup_le hJ₀q (Ideal.span_le.mpr (by rintro y rfl; exact hxq))
      rw [hlen q hq hJ'q]
      simp [colonSpan, Fin.cons_zero, Fin.cons_succ]
    · have hnotle : ¬ J₀ ⊔ Ideal.span {x} ≤ q := fun h => hxq (h hxJ')
      rw [locLenAt_eq_zero_of_not_le q hq _ hnotle]
      have hsum0 : (∑ j : Fin k, locLenAt q hq (P j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => locLenAt_eq_zero_of_not_le q hq _ ?_
        exact fun hle' => hnotle ((hle j).trans hle')
      simp only [Fin.cons_zero, Fin.cons_succ, hsum0, add_zero]

/-- Multigraded prime series with length multiplicities. For a multihomogeneous ideal `I` of
`MR N` there are finitely many homogeneous primes `P j ⊇ I` and shifts `E j ∈ ℕ^{N+1}` such that
the graded pieces of `R/I` decompose as the sum of the (shifted) graded pieces of the `R / P j`, and
such that every minimal prime `q` of `I` occurs exactly `length((R/I)_q)` times.

Suggested route. (1) Existence of a *graded* series: work with the module `M` equal to `R/I` graded
by the images of `pieceZ N u`, use well-founded induction on the submodules of `M` (as in Mathlib's
proof of `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime`, via
`WellFoundedGT.induction_top`): for a graded `N ⊆ M` with `M/N ≠ 0` choose a nonzero *homogeneous*
element `x` of `M/N` whose annihilator `p` is maximal among annihilators of nonzero homogeneous
elements (exists by ACC); then `p` is a prime ideal and is homogeneous, `R x ≅ (R/p)(-d)` for `d`
the degree of `x` as graded modules, and one recurses on `M/(N + Rx)`. Equivalently: a strictly
increasing chain `I = J 0 ⊆ J 1 ⊆ ... ⊆ J k = ⊤` of multihomogeneous ideals where `J (j+1)` is
`J j + (x j)` and `(J (j+1))/J j ≅ (R / p j)(-d j)`.
(2) The graded exact sequences of the chain give, on graded pieces, `hilbIdeal N I u` as the sum of
the `hilbIdeal N (P j) (u - castF (E j))`.
(3) Count: for `q ∈ I.minimalPrimes`, localize the series at `q`; lengths are additive over the
filtered localizations (`Module.length_eq_add_of_exact`), `length((R/P j)_q)` is `1` when `P j = q`
and `0` otherwise (if `P j ⊄ q` the localization vanishes; `P j ⊊ q` is impossible because `P j ⊇ I`
and `q` is minimal over `I`), so the number of occurrences of `q` equals
`primLen I q = length((R/I)_q)`, which is finite since `(R/I)_q` is a zero dimensional local ring. -/
theorem exists_graded_prime_series (N : ℕ) (I : Ideal (MR N)) (hI : MultiHom N I) :
    ∃ (k : ℕ) (P : Fin k → Ideal (MR N)) (E : Fin k → (Fin (N + 1) →₀ ℕ)),
      (∀ j, (P j).IsPrime) ∧ (∀ j, MultiHom N (P j)) ∧ (∀ j, I ≤ P j) ∧
      (∀ u : Fin (N + 1) →₀ ℤ,
        hilbIdeal N I u = ∑ j, hilbIdeal N (P j) (u - castF (E j))) ∧
      (∀ q ∈ I.minimalPrimes,
        (Finset.univ.filter (fun j : Fin k => P j = q)).card = (primLen I q).toNat) := by
  obtain ⟨k, P, E, hprime, hhom, hle, hhilb, hlen⟩ :=
    bwLocal633_hasSeries_of_le N I I le_rfl ((multiHom_iff_multiHomZ I).mp hI)
  refine ⟨k, P, E, hprime, ?_, hle, hhilb, ?_⟩
  · intro j
    exact (multiHom_iff_multiHomZ (P j)).mpr (hhom j)
  · intro q hq
    exact count_eq_primLen I k P hprime hle hlen q hq

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayPoly_prime_drop -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

variable {N : ℕ}

/-! ### Multidegree bookkeeping for monomials

The weight function `mdeg N` gives both variables `X_{i0}, X_{i1}` of the `i`-th factor the weight
`eᵢ`, so a monomial has multidegree `d` exactly when its exponent vector `m` satisfies
`Finsupp.weight (mdeg N) m = d`. The first group of lemmas makes this explicit. -/

private lemma bwLocal634_mdeg_apply_ (v : Fin (N + 1) × Fin 2) (i : Fin (N + 1)) :
    mdeg N v i = if v.1 = i then 1 else 0 := by
  by_cases h : v.1 = i <;> simp [mdeg, h]

private lemma bwLocal634_weight_apply_ (m : Fin (N + 1) × Fin 2 →₀ ℕ) (i : Fin (N + 1)) :
    Finsupp.weight (mdeg N) m i = ∑ v, m v * (if v.1 = i then 1 else 0) := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, bwLocal634_mdeg_apply_, smul_eq_mul]

/-- If the multidegree of `m` has a positive `i`-th coordinate, some variable of the `i`-th factor
divides the monomial `m`. -/
private lemma bwLocal634_exists_support_of_weight_apply_pos_ {m : Fin (N + 1) × Fin 2 →₀ ℕ}
    {e : Fin (N + 1) →₀ ℕ} (h : Finsupp.weight (mdeg N) m = e) {i : Fin (N + 1)}
    (hi : 1 ≤ e i) : ∃ j : Fin 2, m (i, j) ≠ 0 := by
  have hsum : e i = ∑ v, m v * (if v.1 = i then 1 else 0) := by
    rw [← h]; exact bwLocal634_weight_apply_ m i
  have hne : (∑ v, m v * (if v.1 = i then 1 else 0)) ≠ 0 := by omega
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmv : m v ≠ 0 := fun h0 => hv (by rw [h0, zero_mul])
  have hvi : v.1 = i := by
    by_contra hc
    exact hv (by rw [if_neg hc, mul_zero])
  refine ⟨v.2, ?_⟩
  rwa [show (i, v.2) = v from by rw [← hvi]]

private lemma bwLocal634_sum_smul_mdeg_apply_ (a : Fin (N + 1) → ℕ) (j : Fin (N + 1) → Fin 2)
    (i : Fin (N + 1)) :
    (∑ i' : Fin (N + 1), a i' • mdeg N (i', j i')) i = a i := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.smul_apply, bwLocal634_mdeg_apply_, if_pos rfl, smul_eq_mul, mul_one]
  · intro i' _ hne
    rw [Finsupp.smul_apply, bwLocal634_mdeg_apply_, if_neg hne, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### The multihomogeneous pieces as spans of monomials -/

private lemma bwLocal634_monomial_mem_homPiece_ {e : Fin (N + 1) →₀ ℕ}
    {m : Fin (N + 1) × Fin 2 →₀ ℕ} (h : Finsupp.weight (mdeg N) m = e) :
    (monomial m (1 : ℂ)) ∈ homPiece N e := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ h

private lemma bwLocal634_homPiece_eq_span_ (e : Fin (N + 1) →₀ ℕ) :
    homPiece N e = Submodule.span ℂ ((fun m => MvPolynomial.monomial m (1 : ℂ)) ''
      {m | Finsupp.weight (mdeg N) m = e}) := by
  rw [homPiece, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact MvPolynomial.restrictSupport_eq_span ℂ _

/-- If both variables of the `i`-th factor lie in an ideal `I`, and the `i`-th multidegree is
nonzero, then `I` contains the whole multihomogeneous piece. -/
private lemma bwLocal634_homPiece_le_of_both_X_mem_ {I : Ideal (MR N)} {i : Fin (N + 1)}
    (h0 : MvPolynomial.X (i, 0) ∈ I) (h1 : MvPolynomial.X (i, 1) ∈ I)
    {e : Fin (N + 1) →₀ ℕ} (he : 1 ≤ e i) : homPiece N e ≤ I.restrictScalars ℂ := by
  rw [bwLocal634_homPiece_eq_span_, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨j, hj⟩ := bwLocal634_exists_support_of_weight_apply_pos_ hm he
  have hX : MvPolynomial.X (i, j) ∈ I := by
    fin_cases j
    · exact h0
    · exact h1
  have hdvd : MvPolynomial.X (i, j) ∣ MvPolynomial.monomial m (1 : ℂ) :=
    MvPolynomial.X_dvd_monomial.mpr (Or.inr hj)
  obtain ⟨c, hc⟩ := hdvd
  simpa [hc] using Ideal.mul_mem_right c I hX

private lemma bwLocal634_prod_notMem_of_notMem_ {I : Ideal (MR N)} (hp : I.IsPrime) {ι : Type*}
    {s : Finset ι} {f : ι → MR N} (h : ∀ i ∈ s, f i ∉ I) : ∏ i ∈ s, f i ∉ I := by
  classical
  refine Finset.prod_induction _ (fun x => x ∉ I) ?_ ?_ h
  · intro a b ha hb hab
    exact (hp.mem_or_mem hab).elim ha hb
  · intro h1
    exact (Ideal.ne_top_iff_one I).mp hp.ne_top h1

/-! ### Producing a multihomogeneous cut element -/

/-- **Existence of a multihomogeneous element of `q \ p` on a prescribed ray.** If `p < q` are
multihomogeneous primes and the ray Hilbert polynomial of `q` is not identically zero, then for some
`k ≥ 1` there is `Q ∈ homPiece N (k • D) ∩ q` with `Q ∉ p`; `Q` is then a non-zerodivisor modulo the
prime `p`. -/
private theorem bwLocal634_exists_cut_element_ (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p q : Ideal (MR N)) (hp : p.IsPrime) (hq : q.IsPrime) (hpH : MultiHom N p)
    (hqH : MultiHom N q) (hpq : p < q) (hq0 : rayPoly N D q ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ Q ∈ homPiece N (k • D), Q ∈ q ∧ Q ∉ p := by
  classical
  have hne : p ≠ q := hpq.ne
  have hle : p ≤ q := hpq.le
  have hnotsub : ¬ (q : Set (MR N)) ⊆ p := by
    intro hsub
    exact hne (le_antisymm hle fun x hx => hsub hx)
  obtain ⟨f, hfq, hfp⟩ := Set.not_subset.mp hnotsub
  obtain ⟨d, hd⟩ : ∃ d : Fin (N + 1) →₀ ℕ,
      MvPolynomial.weightedHomogeneousComponent (mdeg N) d f ∉ p := by
    by_contra hc
    push Not at hc
    have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) f
    have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) f
    rw [finsum_eq_sum _ hfin] at hsum
    refine hfp (hsum ▸ Submodule.sum_mem _ fun d _ => hc d)
  set g : MR N := MvPolynomial.weightedHomogeneousComponent (mdeg N) d f with hgdef
  have hgq : g ∈ q := hqH f hfq d
  have hgne : g ≠ 0 := fun h => hd (h ▸ p.zero_mem)
  have hghom : MvPolynomial.IsWeightedHomogeneous (mdeg N) g d :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d f
  have hvar : ∀ i : Fin (N + 1), ∃ j : Fin 2, MvPolynomial.X (i, j) ∉ p := by
    intro i
    by_contra hc
    push Not at hc
    have hzero : ∀ t : ℕ, 1 ≤ t → rayHilb N D q t = 0 := by
      intro t ht
      have hpiece : homPiece N (t • D) ≤ q.restrictScalars ℂ := fun x hx =>
        hle (bwLocal634_homPiece_le_of_both_X_mem_ (hc 0) (hc 1) (by
          rw [Finsupp.smul_apply, smul_eq_mul]
          simpa using Nat.mul_le_mul ht (hD i)) hx)
      unfold rayHilb
      have htop : Submodule.comap (homPiece N (t • D)).subtype (q.restrictScalars ℂ) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact hpiece x.2
      rw [htop]
      haveI : Subsingleton (↥(homPiece N (t • D)) ⧸
          (⊤ : Submodule ℂ ↥(homPiece N (t • D)))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton
    have hpoly : IsRayPoly N D q 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [hzero t ht]; simp
    exact hq0 (rayPoly_eq hpoly)
  choose j hj using hvar
  let k : ℕ := 1 + ∑ i : Fin (N + 1), d i
  have hk : 1 ≤ k := by simp [k]
  have hkD : ∀ i, d i ≤ k * D i := by
    intro i
    have h1 : k ≤ k * D i := Nat.le_mul_of_pos_right k (by have := hD i; omega)
    have h2 : d i ≤ k := by
      have h3 : d i ≤ ∑ i : Fin (N + 1), d i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [k]
      omega
    exact le_trans h2 h1
  let M : MR N := ∏ i : Fin (N + 1), MvPolynomial.X (i, j i) ^ (k * D i - d i)
  have hMhom : MvPolynomial.IsWeightedHomogeneous (mdeg N) M
      (∑ i : Fin (N + 1), (k * D i - d i) • mdeg N (i, j i)) := by
    refine MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ ?_
    intro i _
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) (i, j i)).pow _
  have hdeg : d + (∑ i : Fin (N + 1), (k * D i - d i) • mdeg N (i, j i)) = k • D := by
    ext i
    rw [Finsupp.add_apply, bwLocal634_sum_smul_mdeg_apply_, Finsupp.smul_apply, smul_eq_mul]
    have := hkD i
    omega
  have hQhom : MvPolynomial.IsWeightedHomogeneous (mdeg N) (g * M) (k • D) := by
    have h := hghom.mul hMhom
    rwa [hdeg] at h
  have hMp : M ∉ p := by
    refine bwLocal634_prod_notMem_of_notMem_ hp ?_
    intro i _
    rcases Nat.eq_zero_or_pos (k * D i - d i) with h | h
    · rw [h, pow_zero]
      exact fun h1 => (Ideal.ne_top_iff_one p).mp hp.ne_top h1
    · exact fun hpow => hj i (hp.mem_of_pow_mem _ hpow)
  have hQmem : g * M ∈ homPiece N (k • D) := by
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact hQhom
  have hQq : g * M ∈ q := Ideal.mul_mem_right M q hgq
  have hQp : g * M ∉ p := fun hab => (hp.mem_or_mem hab).elim hd hMp
  exact ⟨k, hk, g * M, hQmem, hQq, hQp⟩

/-! ### Basic facts about the ray Hilbert polynomial -/

/-- A nonzero `rayPoly` is an `IsRayPoly`. -/
private lemma bwLocal634_isRayPoly_rayPoly_of_ne_zero_ {D : Fin (N + 1) →₀ ℕ} {I : Ideal (MR N)}
    (h : rayPoly N D I ≠ 0) : IsRayPoly N D I (rayPoly N D I) := by
  by_cases hh : ∃ q, IsRayPoly N D I q
  · unfold rayPoly
    rw [dif_pos hh]
    exact Classical.choose_spec hh
  · exact absurd (show rayPoly N D I = 0 from by
      unfold rayPoly; rw [dif_neg hh]) h

/-- The ray Hilbert function is antitone in the ideal. -/
private lemma bwLocal634_rayHilb_anti_ (D : Fin (N + 1) →₀ ℕ) {I J : Ideal (MR N)} (hIJ : I ≤ J)
    (t : ℕ) : rayHilb N D J t ≤ rayHilb N D I t := by
  haveI := moduleFinite_homPiece N (t • D)
  unfold rayHilb
  have hmono : Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ) ≤
      Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ) :=
    Submodule.comap_mono fun x hx => hIJ hx
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ))
  have h2 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ))
  have h3 : Module.finrank ℂ
        ↥(Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) ≤
      Module.finrank ℂ
        ↥(Submodule.comap (homPiece N (t • D)).subtype (J.restrictScalars ℂ)) :=
    Submodule.finrank_mono hmono
  omega

/-- Cutting a multihomogeneous ideal `I` by a multihomogeneous non-zerodivisor `Q` of multidegree
`k • D`: the ray Hilbert polynomial of `I ⊔ (Q)` is the first difference `P - P(X - k)` of that
of `I`. -/
private lemma bwLocal634_isRayPoly_cut_ {D : Fin (N + 1) →₀ ℕ} {k : ℕ} (hk : 1 ≤ k) {I : Ideal (MR N)}
    (hI : MultiHom N I) {Q : MR N} (hQ : Q ∈ homPiece N (k • D))
    (hreg : ∀ f, Q * f ∈ I → f ∈ I) {P : Polynomial ℚ} (hP : IsRayPoly N D I P) :
    IsRayPoly N D (I ⊔ Ideal.span {Q})
      (P - P.comp (Polynomial.X - Polynomial.C (k : ℚ))) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hP
  refine Filter.eventually_atTop.mpr ⟨T + k, fun t ht => ?_⟩
  have hkt : k ≤ t := by omega
  have hTt : T ≤ t := by omega
  have hTtk : T ≤ t - k := by omega
  have hcut := rayHilb_cut D k hk I hI Q hQ hreg (t - k)
  rw [Nat.sub_add_cancel hkt] at hcut
  have hsub : rayHilb N D (I ⊔ Ideal.span {Q}) t =
      rayHilb N D I t - rayHilb N D I (t - k) := by omega
  have hble : rayHilb N D I (t - k) ≤ rayHilb N D I t := by omega
  rw [hsub, Nat.cast_sub hble, hT t hTt, hT (t - k) hTtk]
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Nat.cast_sub hkt]

/-- Strict dimension drop for strictly larger multihomogeneous primes, in a hypothesis-free form:
if `p < q` are multihomogeneous primes and `P0` is a polynomial eventually equal to the ray Hilbert
function of `p`, then either the ray Hilbert polynomial of `q` vanishes identically, or its degree is
strictly smaller. Case split on `rayPoly N D q = 0`; in the other case, cut `p` by a
multihomogeneous element `Q ∈ q \ p` of multidegree `k • D` (such a `Q` exists exactly when
`(R/p)_{kD} ≠ 0`, which holds for suitable `k` because `rayPoly q ≠ 0`), use the exact sequence
`0 → (R/p)(-kD) → R/p → R/(p+(Q)) → 0` to express the ray function of `p + (Q)` as `P0 - P0(· - k)`
(`rayHilb_cut`), bound the ray function of `q` by it (`p + (Q) ≤ q`) and conclude with
`poly_natDegree_eventually_le` and `poly_shift_natDegree`. CONVENIENT BUT FORBIDDEN:
`Submission.Work.BW.rayDim_lt_of_lt` states the same conclusion under the extra hypothesis
`rayPoly N D q ≠ 0`, but its proof goes through `rayHilb_poly`, which still contains a `sorry`; a
proof resting on it would not be sorry-free. Do not import it. -/
theorem rayPoly_prime_drop {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (p q : Ideal (MR N)) (hp : p.IsPrime) (hq : q.IsPrime) (hpH : MultiHom N p)
    (hqH : MultiHom N q) (hpq : p < q) (P0 : Polynomial ℚ) (hP0 : IsRayPoly N D p P0) :
    rayPoly N D q = 0 ∨ rayDim N D q < rayDim N D p := by
  classical
  by_cases hq0 : rayPoly N D q = 0
  · exact Or.inl hq0
  · refine Or.inr ?_
    -- a multihomogeneous element of multidegree `k • D` in `q \ p`
    obtain ⟨k, hk, Q, hQmem, hQq, hQp⟩ :=
      bwLocal634_exists_cut_element_ D hD p q hp hq hpH hqH hpq hq0
    -- `Q` is a non-zerodivisor modulo `p`
    have hreg : ∀ f, Q * f ∈ p → f ∈ p := fun f hf =>
      (hp.mem_or_mem hf).elim (fun h => absurd h hQp) id
    -- the cut ideal sits between `p` and `q`
    have hIQ : p ⊔ Ideal.span {Q} ≤ q :=
      sup_le hpq.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hQq))
    -- the exact sequence gives the ray Hilbert polynomial of the cut ideal
    have hcut : IsRayPoly N D (p ⊔ Ideal.span {Q})
        (P0 - P0.comp (Polynomial.X - Polynomial.C (k : ℚ))) :=
      bwLocal634_isRayPoly_cut_ hk hpH hQmem hreg hP0
    have hqpoly : IsRayPoly N D q (rayPoly N D q) := bwLocal634_isRayPoly_rayPoly_of_ne_zero_ hq0
    have hdimp : rayDim N D p = P0.natDegree := by rw [rayDim, rayPoly_eq hP0]
    by_cases hr : P0.natDegree = 0
    · -- degenerate case: `P0` is a constant, so the cut ideal has vanishing ray Hilbert function
      exfalso
      have hz : P0 - P0.comp (Polynomial.X - Polynomial.C (k : ℚ)) = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr, Polynomial.C_comp, sub_self]
      rw [hz] at hcut
      have hqzero : IsRayPoly N D q 0 := by
        filter_upwards [hcut] with t ht
        have hI0 : rayHilb N D (p ⊔ Ideal.span {Q}) t = 0 := by
          have h := ht
          simp only [Polynomial.eval_zero] at h
          exact_mod_cast h
        have hle := bwLocal634_rayHilb_anti_ D hIQ t
        rw [hI0] at hle
        rw [Nat.eq_zero_of_le_zero hle]
        simp
      exact hq0 (rayPoly_eq hqzero)
    · -- main case: the degree of the ray Hilbert polynomial drops by one
      have hr1 : 0 < P0.natDegree := Nat.pos_of_ne_zero hr
      have hanti : ∀ᶠ t : ℕ in Filter.atTop,
          (rayPoly N D q).eval (t : ℚ) ≤
            (P0 - P0.comp (Polynomial.X - Polynomial.C (k : ℚ))).eval (t : ℚ) := by
        filter_upwards [hqpoly, hcut] with t ht1 ht2
        rw [← ht1, ← ht2]
        exact_mod_cast bwLocal634_rayHilb_anti_ D hIQ t
      have hnonneg : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ (rayPoly N D q).eval (t : ℚ) := by
        filter_upwards [hqpoly] with t ht
        rw [← ht]
        exact Nat.cast_nonneg _
      have hle := poly_natDegree_eventually_le hanti hnonneg
      rw [poly_shift_natDegree P0 k hk] at hle
      rw [rayDim, hdimp]
      omega

end Work.BW

end
