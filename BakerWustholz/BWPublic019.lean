/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic018
public import Mathlib.Data.Rat.Star
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.extM_primSys -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity_prop partial-degeneracy reduction; MULT_PROP_CHECK.md below). Your node is `extM_primSys`. Definitions: Submission.Work.BW.DefsMP (liftIdx, extM; imports DefsB). Import siblings; do not reprove them.

# `multiplicity_prop`: the owner's two concerns (phase 7, 2026-09-28)

**Rules followed.** Everything was read-only. The only Lean run was a scratch
`lake env lean` on 3.144 under `MemoryMax=12G`.

**Sources.** The live statement in `Submission/Work/BW/multiplicity_prop.lean` (unchanged from
bw2), and H21's probes from 0928-0805 and 0928-0905.

**New files.** `mult_prop/`: `DefsMP.lean` plus 5 statements. All elaborate against
`Submission.Work.BW.DefsMult`: 5 `sorry` warnings, no errors, no name clashes.

## (1) Do (E0)–(E3) exclude every forbidden output? Yes. There is no gap and no statement change.

**(E0)–(E3) are hypotheses of `multiplicity_prop`.** Each forbidden output of
`zero_estimate_stepwise` yields an inequality that directly contradicts one of them.

**How to read `zero_estimate_stepwise`'s output.**
* **The subgroup.** It returns `G' = G_a^ε × ker 𝒵`, with `𝒵` spanned by the rows of `M`, of rank
  `ρ` and codimension `k = [ε = false] + ρ`, together with a step `m ≤ k − 1`.
* **The inequality.** For every `J` with `Δ_J ≠ 0`,

      C(T_m + ℓ, ℓ) · card · (N+1−k)! · |Δ_J| · D₀^ε · ∏_{i∉J} D_i  ≤  (N+1)! · ∏ D.

* **Shifting the step.** The sequences are monotone, so `(Sq m, Tq m)` may be replaced by
  `(Sq(k−1), Tq(k−1))`.
* **Rounding.** `D_i = ⌊𝒟_i⌋ ≤ 𝒟_i`.
* **Minors.** `|Δ_J| ≥ 1` for the chosen `J`.
* **`W` and `ℓ`.** `W = span(∂₀, c_m)` has dimension `r` because `c` is ℚ-independent. Hence
  `ℓ ∈ {k−1, k}`, with `ℓ = k−1` exactly when `B ∈ ℚ𝒵` (H21's `ellW_dichotomy`).

| output of the zero estimate | ℓ | what the inequality becomes | contradicts |
|---|---|---|---|
| `ε = true, ρ = 0` (`G' = G`) | — | excluded by `zero_estimate_stepwise` itself (`¬(ε ∧ ρ = 0)`) | — |
| `ε = false, ρ = 0` (`0 × G_m^r`, `k = 1`) | 1 = k | `(Tq₀+1)(Sq₀+1) ≤ (r+1)·D₀` | **E1**, `m = 0`, `e = e₀` |
| any transversal case (`ℓ = k ≤ r`) | k | `C(T+k,k)(S+1) ≤ (r+1)!/(r+1−k)! · 𝒟^e`, with `e = 1_{ε=false}e₀ + 1_J` and `\|e\| = k` | **E1**, `m = k−1 < r` |
| transversal with collisions (only `ε = true`, `ρ = 1`, card ≥ 1) | 1 | `Tq₀ + 1 ≤ (r+1)·D_i/\|χ_i\|` | **E0** |
| `G_a × 1` (`ε = true, ρ = r`, `M` unimodular, `\|Δ\| = 1`, no collisions since `r ≥ 2` and `ℓ` is ℚ-independent) | r−1 = k−1 | `C(T+r−1, r−1)(S+1)·D₀ ≤ (r+1)!·D₀∏_{i≥1}D_i` | **E3** |
| `0 × 1` (`ε = false, ρ = r`, `k = r+1`) | r = k−1 | `C(T+r, r)(S+1) ≤ (r+1)!∏D` | **E2** |
| `G_a × H'` or `0 × H'`, `1 ≤ ρ ≤ r−1`, `B ∈ ℚ𝒵` | k−1 | the two cases of the conclusion (collisions excluded by `hΛ` with integral `B`) | — (legitimate output) |

**So `ρ = r` and `ρ = 0` are always contradictions,** and a countermodel of the kind H21 worried
about (say `r = 2`, `ρ = 2`) cannot satisfy E2 and E3.
* **Degenerate cases.** The fully degenerate case (`𝒟_i < 1` for all `i ≥ 1`) is H21's proved
  `not_fully_degenerate`. The partially degenerate case goes through the quotient in (2), where
  the same table applies with `N' < r`.
* **In the quotient**, the quotient's `G_a × 1` and `0 × 1` pull back to legitimate outputs with
  `ρ = N' < r` when `B` is supported off `Z`; when it is not, they are transversal and E1 excludes
  them. Its conditions are implied by E0–E1, since `(N'+1)!/(N'−m)! ≤ (r+1)!/(r−m)!`.
* **`group_reduction` supplies E0–E3 unchanged**, through `split_conditions` (numerics in bw2).

**The "only used in Philippon's proof to forestall outputs" worry is a misreading.** Nothing needs
to be derived from the zero estimate beyond the inequality above. Each exclusion is
"inequality + hypothesis ⇒ `False`". H21's planned case splits (`cardMod`, `ellW_dichotomy`) are
exactly the needed pieces.

## (2) The renaming/completion lemma for partial degeneracy

**Setup.**
* `Z = {i : 𝒟(i.succ) < 1}`. Since the degree is at most `𝒟 < 1`, `P` has degree 0 in those
  variables.
* `σ : Fin N' → Fin r` is the increasing enumeration of `Zᶜ`, e.g.
  `(univ.filter (fun i => 1 ≤ 𝒟 i.succ)).orderEmbOfFin rfl`.
* `N' = 0` is H21's `not_fully_degenerate`.

**Definitions** (`DefsMP.lean`):
* `liftIdx σ : Fin (N'+1) → Fin (r+1)`, with `0 ↦ 0` and `j.succ ↦ (σ j).succ`;
* `extM σ M'`, the extension of the rows of `M'` by zero (`Function.extend`).

**Nodes:**

| node | statement | size (k lines) |
|---|---|---|
| `zeroDeg_reduce` | `P = rename (liftIdx σ) P'`, with the same partial degrees and `eval (ptTheta θ s) (applyW w t P) = eval (ptTheta (θ∘σ) s) (applyW (w · ∘ liftIdx σ) t P')` | 0.6–1.2 |
| `extM_primSys` | `PrimSys M' → PrimSys (extM σ M')` | 0.4–0.8 |
| `extM_ellW` | `ellW w ε (extM σ M') = ellW (w · ∘ liftIdx σ) ε M'` (`Lie G'` is a preimage, and `ℓ` is unchanged) | 0.5–1 |
| `extM_cardMod` | `cardMod ε (extM σ M') θ S = cardMod ε M' (θ∘σ) S` | 0.2–0.4 |
| `extM_minorJ` | minors on `J'.map σ` agree; a nonzero minor uses only columns in `range σ` | 0.4–0.8 |

**How it plugs in** (inside `multiplicity_prop`, after `not_fully_degenerate` disposes of
`N' = 0`):
1. Get `P'` from `zeroDeg_reduce` (`P' ≠ 0` since `rename` is injective). Put `D' = ⌊𝒟 ∘ liftIdx σ⌋`,
   which is `≥ 1` by the choice of `Z`, and `ℓ' = ℓ ∘ σ`. `ze_hvan_of_hvan` then transfers to
   `P'`.
2. Apply `zero_estimate_stepwise` with `N = N'` and get `ε, ρ, M', m`. Set `M = extM σ M'`, which
   is primitive by `extM_primSys`; `ℓ`, `card` and the minors transfer by the other three lemmas.
   The factorials use `(N'+1).descFactorial k ≤ (r+1).descFactorial k`, and the products over
   `J'.map σ` stay within `Zᶜ`, where `D'_i ≤ 𝒟_i`.
3. Run the exclusion table in (1) for `r` (the conditions transfer as noted there). The `J` that
   maximises `|Δ_J|∏_J a` has a nonzero minor, so it lies in `range σ` (`extM_minorJ`, second
   part). That is the `J` `prim_basis_from_minors` needs.
-/

namespace Work.BW

/-- `extM` evaluated on a column in the range of `σ` recovers the original entry. -/
lemma extM_apply_range {r N' ρ : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (M' : Fin ρ → Fin N' → ℤ) (j : Fin ρ) (k : Fin N') :
    extM σ M' j (σ k) = M' j k := by
  simp only [extM]
  exact hσ.extend_apply (M' j) 0 k

/-- `extM` vanishes on the columns that are not in the range of `σ`. -/
lemma extM_apply_notMem {r N' ρ : ℕ} (σ : Fin N' → Fin r)
    (M' : Fin ρ → Fin N' → ℤ) (j : Fin ρ) {i : Fin r} (hi : i ∉ Set.range σ) :
    extM σ M' j i = 0 := by
  simp only [extM]
  exact Function.extend_apply' _ _ _ hi

/-- Every element of the `ℤ`-span of the rows of `extM σ M'` vanishes off `Set.range σ`. -/
lemma extM_span_apply_notMem {r N' ρ : ℕ} (σ : Fin N' → Fin r)
    (M' : Fin ρ → Fin N' → ℤ) :
    ∀ z ∈ Submodule.span ℤ (Set.range (extM σ M')), ∀ i, i ∉ Set.range σ → z i = 0 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
      intro i hi
      obtain ⟨j, rfl⟩ := hz
      exact extM_apply_notMem σ M' j hi
  | zero => intro i hi; rfl
  | add z w hz hw ihz ihw => intro i hi; simp [ihz i hi, ihw i hi]
  | smul a z hz ih => intro i hi; simp [ih i hi]

/-- Partial degeneracy, step 2a. Extending a primitive system by zero columns keeps it primitive:
independence is clear, and if `k x ∈ span_ℤ` then the zero columns force `x = 0` off `range σ`,
so saturation of `M'` applies to `x ∘ σ`. Size 0.4–0.8k. -/
theorem extM_primSys {r N' ρ : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (M' : Fin ρ → Fin N' → ℤ) (hM : PrimSys M') : PrimSys (extM σ M') := by
  obtain ⟨hindep, hsat⟩ := hM
  constructor
  · -- `ℚ`-independence: restrict the relation to the columns `σ k`.
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro g hg
    refine hindep g ?_
    funext k
    have h := congrFun hg (σ k)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
    simpa [extM_apply_range σ hσ M'] using h
  · -- Saturation
    intro x m hm hx
    -- the extension vanishes off `range σ`, hence so does everything in its span
    have hxoff : ∀ i, i ∉ Set.range σ → x i = 0 := by
      intro i hi
      have h1 : m * x i = 0 := by
        have := extM_span_apply_notMem σ M' (m • x) hx i hi
        simpa using this
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hm
      · exact h
    rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hx
    obtain ⟨c, hc⟩ := hx
    -- restrict the relation `m • x = ∑ c j • extM σ M' j` to `range σ`
    have hy : (m • (fun k => x (σ k))) ∈ Submodule.span ℤ (Set.range M') := by
      rw [Submodule.mem_span_range_iff_exists_fun ℤ]
      refine ⟨c, ?_⟩
      funext k
      have h := congrFun hc (σ k)
      simp only [Finset.sum_apply, Pi.smul_apply] at h
      simpa [extM_apply_range σ hσ M'] using h
    -- saturation of `M'`
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hsat _ m hm hy)
    rw [Submodule.mem_span_range_iff_exists_fun ℤ]
    refine ⟨c', ?_⟩
    funext i
    by_cases hi : i ∈ Set.range σ
    · obtain ⟨k, rfl⟩ := hi
      have h := congrFun hc' k
      simp only [Finset.sum_apply, Pi.smul_apply] at h ⊢
      simpa [extM_apply_range σ hσ M'] using h
    · have h1 : x i = 0 := hxoff i hi
      have h2 : (∑ j, c' j • extM σ M' j) i = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        simp [extM_apply_notMem σ M' j hi]
      rw [h2, h1]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mp_pullback -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD 09-29 20:15: multiplicity_prop DEGENERATE branch design (DESIGN.md below). The branch is TRUE as stated. Case (i) (B≠0 on Deg) is B_eq_zero_of_deg_lt_one, already PROVED. Case (ii) (B=0 on Deg) is the quotient route at level N′, with NO induction: ellW depends only on span_ℂ(range w), and the restricted family has the same span as (e₀,(0,c′)) for a ℚ-basis c′ of (B∘σ)^⊥; ze_engine runs unchanged at level N′<r. Lemmas 1-4 are dispatched top-level: quotient_reduction_core, reduced_span_eq, reduced_ellW_facts (do NOT skip N′=1), mp_pullback. mp_degenerate and the final proof go into multiplicity_prop.lean (owner H21); both are already elaborated in DESIGN.md.

# multiplicity_prop: the degenerate branch (design, 2026-09-29)


Notation: `Deg = {k : Fin r | 𝒟 k.succ < 1}` are the degenerate torus coordinates. (H21's notes
call this `Z`. Careful: inside `quotient_reduction.lean` the Finset named `Z` is the complement,
the kept coordinates `{k | 1 ≤ 𝒟 k.succ}`.) `σ : Fin N' → Fin r` enumerates the kept coordinates
in increasing order, and `B' = B ∘ σ`, `ℓ' = ℓ ∘ σ`.

## 1. Rulings

**The degenerate branch is TRUE as stated.** There is no counterexample, and the statement of
`multiplicity_prop` does not need to change, so `group_reduction` is unaffected. The branch splits
by whether `B` vanishes on `Deg`:

* **(i) `B k ≠ 0` for some `k ∈ Deg`: the hypotheses are contradictory.** This is route B1, and
  it holds for every `r` and every `|Deg|`. **It is already proved:** see
  `B_eq_zero_of_deg_lt_one` below.
* **(ii) `B` vanishes on `Deg`: the quotient route works for every `|Deg| ≥ 1`.** This is route B2,
  repaired. H21's worry about `dim span w < N'+1` comes from a false premise. H21 wanted to feed
  the family `c ∘ σ` (`r − 1` vectors, dependent once `|Deg| ≥ 2`) to `ellW_dichotomy`. But `ellW`
  depends **only on `span_ℂ (range w)`**: this is definitional (`ellW := finrank span −
  finrank (span ⊓ lieSub)`). In case (ii) that span is exactly `ℂe₀ ⊕ (B'^⊥ ⊗ ℂ)`, of dimension
  `N'`. It equals the span of `(e₀, (0, c'_m))` for a `ℚ`-basis `c' : Fin (N'−1) → Fin N' → ℚ` of
  `B'^⊥`. That family has the exact shape the proved `ellW_dichotomy`, `ellW_B_mem_span` and
  `one_le_ellW_false` consume, at level `r := N'`, when `N' ≥ 2`. The case `N' = 1` is a direct
  two-line computation. `ze_engine` is already stated for `ZEData N r` with `N ≤ r`, and when
  `N < r` the ρ = r exclusions (E2)/(E3) are never reached, because `ρ ≤ N' < r`. So the engine
  runs unchanged at level `N'`.

**`B_eq_zero_of_deg_lt_one` is TRUE, and it is already PROVED.**
* The file `Submission/Work/BW/B_eq_zero_of_deg_lt_one.lean` has no `sorry`. I elaborated it on
  3.144 today in 6 s with `lake env lean`: no errors, only unused-variable lint.
* `#print axioms` shows `sorryAx` only through the sibling `zero_estimate_stepwise` (P86*).
  `prim_basis_from_minors` and `ze_engine` are axiom-clean.
* The review said "either true-vacuously or false". It is the first: when `B i ≠ 0` the
  hypotheses are inconsistent. That inconsistency is exactly the content we need, so the lemma is
  useful and not a defect.
* Its proof: `quotient_reduction` shows that `(e₀, (0, c_m ∘ σ))` spans all of `ℂ^{N'+1}`, since
  `B^⊥ + ℚ^{Deg} = ℚ^r` when `B|_Deg ≠ 0`. Then `ellW = k` for every subgroup the zero estimate
  can return, and `transversal_exclusion_spec` rules out every `ℓ = k` output by (E0)/(E1).
  The ellW = k exclusions do not need `B` or `hΛ`, so no reduced linear form is needed.
* Consequence: in the degenerate case, `B` vanishes on `Deg`. Case (i) never has to be treated
  again; `mp_degenerate` simply calls this lemma.

## 2. Mathematics of case (ii)

**Setting.** `B|_Deg = 0` and `B ≠ 0`. So `range σ ≠ ∅`, `1 ≤ N' < r`, and `B' ≠ 0`.

**Step 1: Reduction.** `P` has degree `0` in `Y_{k+1}` for `k ∈ Deg`, so `P = rename (liftIdx σ) P'`
(`zeroDeg_reduce`). For every family `W` on `G`,
`eval (ptS ℓ s) (applyW W t P) = eval (ptTheta (exp∘ℓ∘σ) s) (applyW (W ∘ liftIdx σ) t P')`.
So `hvan` becomes the vanishing hypothesis of `zero_estimate_stepwise` at level `N'`, with
`w = (e₀, (0, c_m ∘ σ))` (`q = r−1+1`) and `D = ⌊𝒟 ∘ liftIdx σ⌋ ≥ 1`. This is the proof of
`quotient_reduction` with the span bullet deleted.

**Step 2: The hypothesis package `ZEData N' r`.**
* The data: `δ = 𝒟 ∘ liftIdx σ`, `B'`, `ℓ'`.
* (E0): immediate from `hE0 (σ j)`.
* (E1): `hE1_extend`. The factor `(r+1)!/(r−m)!` stays at the ambient `r`, which is what the
  engine's `descFactorial_le` expects.
* (E2)/(E3): vacuous, because `N' ≠ r`.
* `ℓ'` is `ℚ`-independent, since `σ` is injective.
* `hΛ` transfers exactly, because `∑ B'_j ℓ'_j = ∑ B_i ℓ_i` when `B|_Deg = 0`.
* `hSsum` holds because the sum runs over fewer steps.

**Step 3: The Lie algebra.**
* `span_ℚ {c_m ∘ σ} = B'^⊥` (in `ℚ^{N'}`):
  * `⊆`: `⟨c_m∘σ, B'⟩ = ⟨c_m, B⟩ = 0`, since `B|_Deg = 0`.
  * `⊇`: take `v ⊥ B'`. Extending by zero gives `ṽ = extend σ v 0 ⊥ B`. Since `B^⊥ = span_ℚ c`
    (`r − 1` independent vectors in an `(r−1)`-dimensional space), `ṽ = ∑ μ_m c_m`. Restricting
    along `σ` gives `v = ∑ μ_m (c_m∘σ)`.
* Hence `span_ℂ(range w) = ℂe₀ ⊕ span_ℂ(B'^⊥) = span_ℂ(range w')` with
  `w' = (e₀, (0, c'_m))_{m < N'−1}` and `c'` a `ℚ`-basis of `B'^⊥` (`finrank B'^⊥ = N' − 1`).
* `ellW w ε M = ellW w' ε M`, by `rw` of the spans inside `ellW`.

**Step 4: The dichotomy, positivity and good-case identification at level `N'`.**
* **`N' ≥ 2`:** `ellW_dichotomy (r := N') c'`, `one_le_ellW_false (r := N') c'` and
  `ellW_B_mem_span (r := N') c' B'`. `hcB` for `c'` holds by construction; `1 ≤ ρ` in the good
  case comes from `hε` for `ε = true`, and from positivity for `ε = false`.
* **`N' = 1`:**
  * `B'^⊥ = 0`, so every `c_m(σ 0) = 0` and `span w = ℂe₀`.
  * `e₀ ∈ lieSub 1 ρ ε M` iff `ε = true`, because the `M`-conditions only see the coordinates
    `succ`.
  * So `ellW = 0` if `ε = true`, forcing `ρ = 1` and `k = 1`, and `ellW = 1` if `ε = false`,
    giving `k = 1 + ρ` with `ρ ∈ {0, 1}`. The dichotomy and positivity follow.
  * The good case forces `ρ = 1`. Then `M 0 ∈ ℤ^1` is nonzero, its `ℚ`-span is `⊤`, and
    `B' ∈ ⊤`.

**Step 5: The engine.**
* `ze_engine (D : ZEData N' r)` receives:
  * the zero-estimate output at level `N'`;
  * `hLdich`, `hLpos` and `hGoodB` from step 4;
  * `hmin` from `prim_basis_from_minors (r := N')`, with the `ρ = 0` case exactly as in `mp_main`.
* It returns `ρ` with `1 ≤ ρ < r`. For all `a' > 0` it gives a primitive `M'` on `Fin N'` with
  `B' ∈ ℚ-span M'`, and `J' ⊆ Fin N'` with the case-A/B inequality, **already with the ambient
  constants `constA r ρ` / `constB r ρ`** and `δ i.succ = 𝒟 (σ i).succ`.
* Why the induction measure drops, if one asks: the ambient dimension goes from `r` to `N' < r`.
  But no induction is actually needed. The engine at level `N'` is applied once, and its outputs
  with `ρ = N'` ("`G_a × 1`" and "`0 × 1`" of the quotient) are legitimate, since
  `N' < r = the bound on ρ`.

**Step 6: Pull back.** Given `a > 0` on `Fin r`, set `a' = a ∘ σ`, `M = extM σ M'` and
`J = J'.map σ`.
* `PrimSys` comes from `extM_primSys`.
* `B ∈ ℚ-span M` comes from `mem_span_extM`, which needs `B|_Deg = 0`.
* `∏_j ∑_i a_i|M_ji| = ∏_j ∑_i a'_i|M'_ji|` comes from `extM_sum_abs`.
* `∏_{i∈J} a_i 𝒟_{i+1} = ∏_{i∈J'} a'_i δ_{i+1}` comes from `Finset.prod_map`, `hδeq` and
  `liftIdx σ i.succ = (σ i).succ` (`rfl`, `zeroDeg_liftIdx_succ`).
* `δ 0 = 𝒟 0`.

## 3. The lemmas (one `.stmt` each in this directory)

| # | name | content | size | proof sketch |
|---|---|---|---|---|
| 1 | `quotient_reduction_core` | step 1 without `B`: outputs `N' < r`, `StrictMono σ`, `∀ k ∉ range σ, 𝒟 k.succ < 1`, `P'`, `δ`, `w`, degree and vanishing | 0.2–0.4k | Copy `quotient_reduction`'s proof. `σ := (univ.filter (1 ≤ 𝒟 ·.succ)).orderEmbOfFin rfl`. Delete the `span = ⊤` bullet and the `B`/`hker`/`hBi` arguments. The new conjuncts are `hσmono` and `hσlt`, which the old proof already builds. |
| 2 | `reduced_span_eq` | a `ℚ`-basis `c'` of `(B∘σ)^⊥` with `span_ℂ (range w) = span_ℂ (range (e₀,(0,c')))` | 0.5–1k | Step 3. `K := LinearMap.ker (∑ⱼ B(σ j) • proj j)` over `ℚ`, `finrank K = N' − 1` (rank–nullity, the functional ≠ 0). `c' := Module.finBasisOfFinrankEq ℚ K h` coerced. For `B^⊥ ⊆ span c`: `span c ≤ B^⊥` by `hcB`, equal finrank `r − 1` (`finrank_span_eq_card hc`), `Submodule.eq_of_le_of_finrank_eq`. Extension and restriction via `Function.extend σ · 0` and `zeroDeg_sum_range_eq` (as in `qr_rat_rows_span`). ℚ→ℂ: a ℚ-combination `v = ∑ μ_m u_m` casts to `(0, v) = ∑ (μ_m:ℂ) • (0, u_m)`, so use `Submodule.span_le` + `Submodule.sum_mem`/`smul_mem` in both directions, with `e₀` matched to `e₀`. |
| 3 | `reduced_ellW_facts` | the dichotomy, `1 ≤ ellW` for `ε = false`, and `ellW = k−1 → B∘σ ∈ ℚ-span M` | 0.4–0.8k | `ellW w = ellW w'` by `unfold ellW; rw [span_eq]` (lemma 2). **N' ≥ 2:** `ellW_dichotomy (r := N')` then the `omega` conversion of `ldich_of_dichotomy`; `one_le_ellW_false`; `ellW_B_mem_span (r := N') (B := B∘σ)`, with `B∘σ ≠ 0` from `hB` + `hBZ` and `1 ≤ ρ` from `hε` or positivity. **N' = 1:** from `hBZ`, `hcB` and `B(σ 0) ≠ 0`, `c m (σ 0) = 0`, so `span w = span {e₀}`, finrank 1. `e₀ ∈ lieSub` ↔ `ε` (unfold `lieSub`: `proj 0 e₀ = 1`, `proj i.succ e₀ = 0`). So `span ⊓ lieSub` is `span{e₀}` or `⊥`, giving `ellW ∈ {0, 1}` as in §2 step 4. Good case: `ρ = 1`, `M 0 0 ≠ 0` (lin. indep.), so `span_ℚ {M 0} = ⊤` in `ℚ^1`. |
| 4 | `mp_pullback` | level-`N'` conclusion ⇒ level-`r` conclusion | 0.3–0.5k | Step 6. `⟨ρ, h1, h2, fun a ha => …⟩`: apply `h` to `a ∘ σ`, then `extM σ M'`, `extM_primSys`, `mem_span_extM σ hσ M' B hBZ`, `J'.map ⟨σ, hσ⟩` (`Finset.card_map`), `extM_sum_abs`, `Finset.prod_map`, `hδeq`. `Or.imp` on the two cases. |
| 5 | `mp_degenerate` | the degenerate branch | **done, below** | Verified assembly over lemmas 1–4 (sorried) plus the proved siblings. |

**`mp_degenerate`'s proof and the final `multiplicity_prop` proof were both elaborated on 3.144**

`B_eq_zero_of_deg_lt_one`, `prim_basis_from_minors`, `hE1_extend`, `zeroDeg_reduce`, `DefsMP`).
The result was: `sorry` warnings **only** on lemmas 1–4, and no errors. So once lemmas 1–4 land,
`multiplicity_prop` is closed.

The proof of `mp_degenerate` (to be pasted after its statement; the file needs imports of
`multiplicity_prop` or its pieces, `B_eq_zero_of_deg_lt_one`, `prim_basis_from_minors`,
`hE1_extend`, `zeroDeg_reduce`, and lemmas 1–4):

```lean
  classical
  obtain ⟨i, hi⟩ := hdg
  have hBZdeg : ∀ k : Fin r, 𝒟 k.succ < 1 → B k = 0 := fun k hk =>
    B_eq_zero_of_deg_lt_one hr P hP 𝒟 hdeg h𝒟0 𝒮 𝒯 Sq Tq hSa hTa hSsum hTsum hE0 hE1 hE2 hE3
      B hB c hc hcB ℓ hℓ hΛ hvan k hk
  obtain ⟨N', σ, P', δ, w, hN'lt, hσmono, hσdeg, hP'ne, hδnn, hδ0, hδ1, hdeg', hδeq, hw1, hw0,
      hvan'⟩ := quotient_reduction_core P hP 𝒟 hdeg h𝒟0 Sq Tq 𝒮 𝒯 hSsum hTsum c ℓ hvan i hi
  have hσinj : Function.Injective σ := hσmono.injective
  have hBZ : ∀ k, k ∉ Set.range σ → B k = 0 := fun k hk => hBZdeg k (hσdeg k hk)
  have hBσ : (fun j => B (σ j)) ≠ 0 := by
    intro h0; apply hB; funext k
    by_cases hk : k ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hk; exact congr_fun h0 j
    · exact hBZ k hk
  have hΛσ : ‖∑ j, ((B (σ j) : ℤ) : ℂ) * ℓ (σ j)‖ < Real.pi / 𝒮 := by
    have h : ∑ k, (B k : ℂ) * ℓ k = ∑ j, ((B (σ j) : ℤ) : ℂ) * ℓ (σ j) :=
      zeroDeg_sum_range_eq σ hσinj (fun k => (B k : ℂ) * ℓ k) (fun k hk => by simp [hBZ k hk])
    rw [← h]; exact hΛ
  have hSpos : 0 < 𝒮 := Spos_of_hLambda B ℓ 𝒮 hΛ
  have hsub : Finset.range (N' + 1) ⊆ Finset.range (r + 1) := Finset.range_mono (by omega)
  have hSsum' : ((∑ m ∈ Finset.range (N' + 1), Sq m : ℕ) : ℝ) ≤ 𝒮 :=
    le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset hsub) hSsum
  have hE1δ : ∀ m, m < r → ∀ e : Fin (N' + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ) := by
    intro m hm e he hs
    have h := hE1_extend σ hσmono 𝒟 Sq Tq m hm hE1 e he hs
    simpa only [← hδeq] using h
  let D : ZEData N' r :=
    { hNr := hN'lt.le, hr := hr, δ := δ, hδnn := hδnn, hδ0 := hδ0, hδ1 := hδ1, 𝒮 := 𝒮,
      hSpos := hSpos, Sq := Sq, Tq := Tq, hSa := fun m hm => hSa m (by omega),
      hTa := fun m hm => hTa m (by omega), hSsum := hSsum',
      hE0 := fun j => by rw [hδeq, zeroDeg_liftIdx_succ]; exact hE0 (σ j),
      hE1 := hE1δ, hE2 := fun h => absurd h (by omega), hE3 := fun h => absurd h (by omega),
      B := fun j => B (σ j), hB := hBσ, ℓ := fun j => ℓ (σ j), hℓ := hℓ.comp σ hσinj,
      hΛ := hΛσ }
  obtain ⟨ε, ρ, M, hρN, hM, hε0, m, hm, hineq⟩ :=
    zero_estimate_stepwise (N := N') (q := r - 1 + 1) P' hP'ne (fun j => ⌊δ j⌋₊) hδ1 hdeg' w
      (fun j => Complex.exp (ℓ (σ j))) (fun j => Complex.exp_ne_zero _) Sq Tq hvan'
  obtain ⟨hLdich, hLpos, hGoodB⟩ :=
    reduced_ellW_facts σ hσinj c hc B hB hcB hBZ w hw0 hw1 hρN M hM ε hε0
  have hminr : ∀ (a : Fin N' → ℝ), (∀ i, 0 < a i) →
      ∀ (J₀ : Finset (Fin N')) (hJ₀ : J₀.card = ρ),
        (∀ (I : Finset (Fin N')) (hI : I.card = ρ),
          |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
        ∃ M' : Fin ρ → Fin N' → ℤ, PrimSys M' ∧
          Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
          (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
            (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N' : ℝ) ^ ρ *
              |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    intro a ha J₀ hJ₀ hmax
    rcases Nat.eq_zero_or_pos ρ with h0 | hρ1
    · subst h0
      refine ⟨M, hM, rfl, ?_⟩
      have hΔ : minorJ M J₀ hJ₀ = 1 := minorJ_zero hJ₀ hJ₀
      have hJ0' : J₀ = ∅ := Finset.card_eq_zero.mp hJ₀
      have hleft : (∏ j : Fin 0, ∑ i : Fin N', a i * |(M j i : ℝ)|) = 1 := by simp
      rw [hleft, hΔ, hJ0']
      norm_num
    · exact prim_basis_from_minors hρ1 hρN M hM a ha J₀ hJ₀ hmax
  have hout := ze_engine D ε ρ M m (ellW w ε M) hρN hM hε0 hm hLdich hLpos hGoodB hminr hineq
  exact mp_pullback σ hσinj 𝒟 δ hδeq Sq Tq B hBZ hout
```

The final `multiplicity_prop` proof (replaces `:= by sorry` at line 825):

```lean
  by_cases hnd : ∀ j : Fin r, 1 ≤ 𝒟 j.succ
  · exact mp_main hr P hP 𝒟 hdeg h𝒟0 𝒮 𝒯 Sq Tq hSa hTa hSsum hTsum hnd hE0 hE1 hE2 hE3 B hB c hc
      hcB ℓ hℓ hΛ hvan (fun ρ h1 h2 M hM a ha J hJ hmax =>
        prim_basis_from_minors h1 h2 M hM a ha J hJ hmax)
  · push_neg at hnd   -- works (deprecation lint only); or `push Not at hnd`
    exact mp_degenerate hr P hP 𝒟 hdeg h𝒟0 𝒮 𝒯 Sq Tq hSa hTa hSsum hTsum hE0 hE1 hE2 hE3 B hB c
      hc hcB ℓ hℓ hΛ hvan hnd
```

**Placement.**
* `mp_degenerate` needs `mp_main`'s file only for `Spos_of_hLambda` and `minorJ_zero`.
* Simplest placement: put lemmas 1–4 in their own modules, and put `mp_degenerate` plus the final
  proof at the bottom of `multiplicity_prop.lean`, importing the four modules together with
  `B_eq_zero_of_deg_lt_one`, `prim_basis_from_minors`, `hE1_extend` and `zeroDeg_reduce`.
* Import cycle check: `B_eq_zero_of_deg_lt_one` imports `multiplicity_engine`, not
  `multiplicity_prop`, so there is no cycle.

## 4. Risks

* **Low overall.** Every hard analytic step is already proved: (E)-table, collision analysis, the
  full-span contradiction (`B_eq_zero_of_deg_lt_one`), and Minkowski (`prim_basis_from_minors`).
  The remaining lemmas are linear algebra and reindexing.
* **The largest remaining item is lemma 2.** It needs ℚ→ℂ span bookkeeping and the finrank of a
  hyperplane. That is mechanical, but `Fin.cons`-typed families can be fiddly. Suggestion: first
  prove `span_ℂ (range w) = span_ℂ ({e₀} ∪ range (fun v : K => (0, cast v)))` for both families,
  then compare.
* **Lemma 3 at `N' = 1`.** This is a separate small computation. It is needed because
  `ellW_dichotomy` requires `2 ≤ r`. Do not skip it: `N' = 1` really occurs, for example `r = 2`
  with one degenerate coordinate.
* **The only unproved input under all of this is the sibling `zero_estimate_stepwise` (P86\*).**
  It carries `sorryAx` into `B_eq_zero_of_deg_lt_one` and `mp_main` alike.
-/

namespace Work.BW

/-- Pull the conclusion of `ze_engine` at level `N'` (data `δ = 𝒟 ∘ liftIdx σ`, `B ∘ σ`) back to
the conclusion of `multiplicity_prop` at level `r`: `M = extM σ M'`, `J = J'.map σ`,
`a' = a ∘ σ`. Needs `B` to vanish off `range σ`. -/
theorem mp_pullback {r N' : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (𝒟 : Fin (r + 1) → ℝ) (δ : Fin (N' + 1) → ℝ) (hδeq : ∀ j, δ j = 𝒟 (liftIdx σ j))
    (Sq Tq : ℕ → ℕ) (B : Fin r → ℤ)
    (hBZ : ∀ k : Fin r, k ∉ Set.range σ → B k = 0)
    (h : ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < r ∧ ∀ a : Fin N' → ℝ, (∀ i, 0 < a i) →
      ∃ M : Fin ρ → Fin N' → ℤ, PrimSys M ∧
        (fun i => (B (σ i) : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) ∧
        ∃ J : Finset (Fin N'), J.card = ρ ∧
          ((∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq (ρ - 1) : ℝ) + 1) *
                ((Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
              constA r ρ * ∏ i ∈ J, (a i * δ i.succ) ∨
            (∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq ρ : ℝ) + 1) * ((Tq ρ + ρ).choose ρ : ℝ) ≤
              constB r ρ * δ 0 * ∏ i ∈ J, (a i * δ i.succ))) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < r ∧ ∀ a : Fin r → ℝ, (∀ i, 0 < a i) →
      ∃ M : Fin ρ → Fin r → ℤ, PrimSys M ∧
        (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) ∧
        ∃ J : Finset (Fin r), J.card = ρ ∧
          ((∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq (ρ - 1) : ℝ) + 1) *
                ((Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
              constA r ρ * ∏ i ∈ J, (a i * 𝒟 i.succ) ∨
            (∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq ρ : ℝ) + 1) * ((Tq ρ + ρ).choose ρ : ℝ) ≤
              constB r ρ * 𝒟 0 * ∏ i ∈ J, (a i * 𝒟 i.succ)) := by
  classical
  obtain ⟨ρ, hρ1, hρr, hmain⟩ := h
  refine ⟨ρ, hρ1, hρr, fun a ha => ?_⟩
  obtain ⟨M', hM', hBσ, J', hJ'c, hineq⟩ := hmain (fun i => a (σ i)) (fun i => ha (σ i))
  refine ⟨extM σ M', extM_primSys σ hσ M' hM', mem_span_extM σ hσ M' B hBZ hBσ, ?_⟩
  refine ⟨J'.map ⟨σ, hσ⟩, by rw [Finset.card_map, hJ'c], ?_⟩
  have hsum : (∏ j, ∑ i : Fin r, a i * |(extM σ M' j i : ℝ)|) =
      ∏ j, ∑ i : Fin N', a (σ i) * |(M' j i : ℝ)| := extM_sum_abs σ hσ M' a
  have hprod : (∏ i ∈ J'.map ⟨σ, hσ⟩, (a i * 𝒟 i.succ)) =
      ∏ i ∈ J', (a (σ i) * δ i.succ) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hδeq]
    rfl
  rw [hsum, hprod]
  rcases hineq with hA | hB
  · exact Or.inl hA
  · refine Or.inr ?_
    have hδ0 : δ (0 : Fin (N' + 1)) = 𝒟 (0 : Fin (r + 1)) := hδeq 0
    rw [← hδ0]
    exact hB

end Work.BW

end

/- SOURCE: Submission.Work.BW.multiplicity_prop -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `multiplicity_prop`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-! ### Status 2026-09-29 (session notes for the next stretch)

**PROVED IN THIS FILE (sorry-free, verified by `lake build Submission.Work.BW.multiplicity_prop`).**
* `Spos_of_hLambda` — `hΛ` forces `0 < 𝒮`.
* `ze_hvan_full` — the vanishing hypothesis of `zero_estimate_stepwise` in the operator family
  `w = (e₀, (0, c_m))` containing `∂₀` (uses the delegated `applyW_cons_eq_applyDer`).
* `one_le_floor_of` — `1 ≤ ⌊𝒟 i⌋₊` from `h𝒟0` and the non-degeneracy `𝒟 j.succ ≥ 1`.
* `minorJ_zero` — the minor of a `0 × N` matrix on an empty column set is `1`.
* `zedata_nondegenerate` — in the non-degenerate case the `ZEData r r` of the engine is the
  theorem's own data with `δ = 𝒟`.
* `ldich_of_dichotomy` — `ellW_dichotomy` in the shape `ze_engine` consumes.
* **`mp_main`** — the *whole non-degenerate case of `multiplicity_prop`*: builds the hypothesis
  package, runs `zero_estimate_stepwise` (level `N = r`, `q = r-1+1`, `P`, `D = ⌊𝒟⌋`, `w` as above,
  `θ = exp ∘ ℓ`), and feeds its output to `ze_engine` (with `L = ellW w ε M`, `hLdich` from
  `ldich_of_dichotomy`, `hLpos` from `one_le_ellW_false`, `hGoodB` from `ellW_B_mem_span`,
  `hmin` from `prim_basis_from_minors` passed in as the hypothesis `hmin`).  `mp_main` therefore
  *is* `multiplicity_prop` modulo (a) `prim_basis_from_minors` and (b) the degenerate case.

**DELEGATED.**
* proved: `applyW_cons_eq_applyDer`, `one_le_ellW_false`, `hE1_extend` (the `(E1)` transfer along
  `liftIdx σ`), `extM_sum_abs` (reindexing `∏ ∑ a|M|` along `σ`);
* in flight: `B_eq_zero_of_deg_lt_one` (if `𝒟 i.succ < 1` then `B i = 0`) and `mem_span_extM`
  (pulling `B ∘ σ ∈ ℚ-span M'` back to `B ∈ ℚ-span (extM σ M')`).

**THE REMAINING GAP: the degenerate case (`∃ i, 𝒟 i.succ < 1`).**  The design's route (drop the
coordinates with `𝒟 < 1`, apply the zero estimate on the quotient `G_a × G_m^{Z^c}`, pull the answer
back with `extM`) has **two structural problems** that the design does not address:

1. **The lattice transfer needs `B` supported off `Z`.**  With `M = extM σ M'` every column outside
   `range σ` is zero, so `B ∈ ℚ-span M` forces `B i = 0` for `i ∉ range σ`.  Nothing in the
   hypotheses obviously forces this (delegated as `B_eq_zero_of_deg_lt_one`); the evidence (exact
   searches for `r = 2`, and the «no two exponents of `P` differ by a rational multiple of `B`»
   argument which holds as soon as `B` has a non-zero coordinate in `Z`) is that instead the
   *degenerate case is contradictory* whenever some such `B i ≠ 0`.
2. **The engine does not apply at level `N' < r`.**  `ze_engine`, `ellW_dichotomy` and
   `ellW_B_mem_span` are all stated for an operator family `w : Fin (r'-1+1) → Fin (r'+1) → ℂ`
   whose `r'-1` torus directions are ℚ-independent, so that `dim span w = r'` and
   `ellW w ε M ∈ {k-1, k}` — the latter needs `dim W + dim Lie G' ≥` (ambient) `- 1`.  In the
   quotient the (`r-1`) restricted directions `c_m ∘ σ` live in `ℚ^{N'}`; their rank is `≤ min(r-1,N')`:
   * if `|Z| = 1` (`N' = r-1`) the restricted family can still be ℚ-independent, and then
     `dim span w = 1 + (r-1) = r` and a **generalized** `ellW_dichotomy` (arbitrary operator-index
     type, or rank-formulated) would give the dichotomy;
   * if `|Z| ≥ 2` (`N' < r-1`) the `c_m ∘ σ` are **dependent**, `dim span w ≤ 1 + N' < r`, and
     neither the dichotomy nor the `ℓ = k-1 ⟹ B' ∈ ℚ-span M'` analysis is available, because the
     exclusions (E0)–(E3) and the collision analysis are calibrated to `k = (if ε then 0 else 1)+ρ`
     with `dim W = r` the ambient dimension.  (BW themselves avoid this: their operators
     `a_j = B_jY_j∂_j - B_0Y_0∂_0` always have `dim W = r`, the ambient dimension — they work with a
     *fixed* ambient and never quotient.)
   So the fix (if the quotient route is kept) is to generalise `ellW_dichotomy` / `ellW_B_mem_span`
   to an arbitrary `w : Fin q → Fin (N+1) → ℂ` with `dim span w` replaced by an explicit rank, and to
   redo the (E)-table with `k` measured against `dim span w` rather than the ambient dimension.
So the degenerate case needs either a *generalized* engine (family of arbitrary rank) or a
contradiction argument; the numerical evidence of `hE0`+`hE1`+`hvan` (see also the delegated
`not_fully_degenerate`, which handles `Z = Fin r`) points to the contradiction.

**Also needed to finish.**  `Submission.Work.BW.prim_basis_from_minors` does not build (it imports
`minkowski_basis`, which needs the empty stub `Submission.Work.BW.minkowski_second_l1`, being
proved by agent `…-H9-L68`).  Once it lands: instantiate `mp_main`'s `hmin` with it, and handle the
degenerate case; then `multiplicity_prop` is done.
-/

namespace Work.BW

/-! ### Glue lemmas for the assembly (BW §10 restated, P86* route)

`hvan` is stated with `ptS ℓ` (points `(s, e^{sℓ})`) and `applyDer c` (the operators
`∂₀^{t0} ∏_m (eulerDer (c m))^{t m}`), while the zero estimate `zero_estimate_stepwise` is stated
with `ptTheta θ` (points `(s, θ^s)`) and `applyW w` (the operators `∏_k (derC (w k))^{t k}`).
The two formalisms agree:

* `ptS_eq_ptTheta : ptS ℓ = ptTheta (fun i => exp (ℓ i))`;
* `derC_cons_zero_eq_eulerDer : derC (Fin.cons 0 c) = eulerDer c`, hence
  `applyDer_eq_pderiv_applyW : applyDer c t0 t P = ∂₀^{[t0]} (applyW w t P)` for
  `w m = Fin.cons 0 (c m)` — in particular `applyDer c 0 t P = applyW w t P`, which is the form
  needed to feed `hvan` into `zero_estimate_stepwise` (taking `t0 = 0` and using `hTsum`,
  `∑ Tq ≤ 𝒯`). -/

/-- `List.foldr` respects pointwise equal step functions. -/
lemma foldr_congr_poly {n q : ℕ} (l : List (Fin q))
    (F G : Fin q → MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℂ)
    (h : ∀ m, F m = G m) (b : MvPolynomial (Fin n) ℂ) :
    l.foldr F b = l.foldr G b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons]; rw [h a, ih]

/-- The two conventions for the point `s·γ` of `G_a × G_m^r` agree. -/
lemma ptS_eq_ptTheta {r : ℕ} (ℓ : Fin r → ℂ) :
    ptS ℓ = ptTheta (fun i => Complex.exp (ℓ i)) := by
  funext s
  simp only [ptS, ptTheta]
  congr 1
  funext i
  exact Complex.exp_nat_mul (ℓ i) s

/-- A sequence that does not increase at every step is nonincreasing on `{0,…,r}`. -/
lemma sq_le {r : ℕ} {Sq : ℕ → ℕ} (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m)
    {m k : ℕ} (hm : m + 1 ≤ k) (hk : k ≤ r) :
    Sq (k - 1) + 1 ≤ Sq m + 1 := by
  have h1 : m ≤ k - 1 := by omega
  have h2 : k - 1 ≤ r := by omega
  exact Nat.succ_le_succ (anti_of_step hSa h1 h2)

/-- The degree bound needed to feed `zero_estimate_stepwise` (whose `hdeg` asks for `degreeOf i ≤ D i`
with `D i : ℕ`): from `(P.degreeOf i : ℝ) ≤ 𝒟 i` get `P.degreeOf i ≤ ⌊𝒟 i⌋₊`. -/
lemma degreeOf_le_floor {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℂ) (𝒟 : Fin (r+1) → ℝ)
    (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j) (j : Fin (r+1)) :
    P.degreeOf j ≤ ⌊𝒟 j⌋₊ :=
  Nat.le_floor (hdeg j)

/-- `cardMod` is at least `1`, so the factor `#((Σ_m+G')/G') ≥ 1` can be dropped when transferring
the zero estimate's inequality to the theorem's conclusion. -/
lemma applyDer_eq_pderiv_applyW {r : ℕ} (c : Fin (r-1) → Fin r → ℚ) (t0 : ℕ)
    (t : Fin (r-1) → ℕ) (P : MvPolynomial (Fin (r+1)) ℂ) :
    (MvPolynomial.pderiv (0 : Fin (r+1)))^[t0]
        (applyW (N := r) (q := r-1)
          (fun m => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) t P)
      = applyDer c t0 t P := by
  simp only [applyDer, applyW]
  congr 1
  refine foldr_congr_poly _ _ _ (fun m => ?_) _
  rw [derC_cons_zero_eq_eulerDer (c m)]


/-! ### Status of the assembly (notes for the next stretch of work)

**Verified here (sorry-free).** The glue lemmas above identify the two formalisms
(`ptS`/`applyDer` vs `ptTheta`/`applyW`), so `hvan` for `t0 = 0` *is* the hypothesis of
`zero_estimate_stepwise` with `w = (e₀, (0, c_m))`, `θ i = exp (ℓ i)`, `N = r`, `q = r-1`, using
`hTsum : ∑ Tq ≤ 𝒯`. Concretely: `derC_cons_zero_eq_eulerDer`, `foldr_congr_poly`,
`ptS_eq_ptTheta`, `applyDer_eq_pderiv_applyW`, `ze_hvan_of_hvan` (this last one *derives* the zero
estimate's vanishing hypothesis from `hvan`), plus the pieces the transfer needs:
`degreeOf_le_floor` (feeds the zero estimate's `Dᵢ = ⌊𝒟ᵢ⌋`), `anti_of_step`, `sq_le`,
`choose_mono_top` (the monotonicity of `Sq`/`Tq` along the steps, giving
`Sq(k-1)+1 ≤ Sq m + 1` and `C(Tq(k-1)+k-1,k-1) ≤ C(Tq m+k-1,k-1)` for `m+1 ≤ k`).

**Delegated pieces (both proved, imported above).**
* `Submission.Work.BW.ellW_B_mem_span` — the case-analysis core: `ellW w ε M = k-1` (with
  `w = (e₀,(0,c_m))`, `k = ρ` resp. `1+ρ`) forces `B ∈ ℚ-span M`.
* `Submission.Work.BW.not_fully_degenerate` — the fully degenerate case (`∀ i : Fin r, 𝒟 i.succ < 1`,
  i.e. all torus coordinates drop in step 1) is contradictory, as the lead requested: `P ∈ ℂ[Y₀]`
  plus `hvan` gives `(⌊𝒯⌋+1)(⌊𝒮⌋+1) ≤ deg_{Y₀}P`, contradicting (E1) at `m = 0`.

**Still to be written (the assembly proper).**
* The partial-degeneracy reduction (design step 1): for `{i ≥ 1 : 𝒟ᵢ < 1} ≠ ∅` work on
  `G/T_Z`, where `P` has degree `0` in the dropped coordinates, and pull the quotient's
  case-A/case-B output back.
* The (E)-exclusion analyses of the zero estimate's remaining outputs: `ℓ = k` (by (E1)), the
  collisions (`cardMod = Sq m + 1`, by (E0) with `hΛ`), and `0 × 1` (by (E2)).
* The final transfer: combine `zero_estimate_stepwise`'s inequality (with `m`, `ℓ = k-1`,
  `cardMod ≥ Sq m+1`), the imported `prim_basis_from_minors` bound and `Dᵢ = ⌊𝒟ᵢ⌋` via
  `choose_mono_top`, `sq_le`, `anti_of_step` to produce the two alternatives; the constant
  bookkeeping is verified above.

**Verified on paper (constants match the zero estimate exactly).** Write `Dᵢ = ⌊𝒟ᵢ⌋`, `k = ρ` in
the `G_a × H'` case (`ε = true`) and `k = ρ+1` in the `0 × H'` case (`ε = false`). The zero
estimate gives, for some step `m` and every `J` with `|J| = ρ` and `minorJ M J hJ ≠ 0`,

    C(Tq m + ℓ, ℓ) · (#((Σ_m+G')/G')) · (N+1-k)! · |Δ_J| · D₀^ε · ∏_{i∉J} D_{i+1} ≤ (N+1)! · ∏ D.

The case analysis supplies `ℓ = k-1` and (via the collision analysis of step 4, using (E0)) that the
classes of `{0,…,Sq m}` mod `G'` are all distinct, i.e. `cardMod ε M θ (Sq m) ≥ Sq m + 1`; the
monotonicity `hSa` gives `Sq m + 1 ≥ Sq (k-1) + 1`, and `m ≤ k-1` with `hTa` gives
`C(Tq m + ℓ, ℓ) = C(Tq m + k-1, k-1) ≥ C(Tq (k-1) + k-1, k-1)`. Hence
`(Sq(ρ-1)+1)·C(Tq(ρ-1)+ρ-1,ρ-1) ≤ cardMod ε M θ (Sq m) · C(Tq m + ℓ, ℓ)` in case A (`k = ρ`) and
likewise `(Sq ρ+1)·C(Tq ρ+ρ,ρ) ≤ cardMod · C(Tq m+ℓ,ℓ)` in case B (`k = 1+ρ`). Dividing the zero
estimate's inequality by `∏_{i∉J}D_{i+1}·D_0^ε = (∏D) / (D₀^{1-ε}∏_{i∈J}D_{i+1})`, using
`(N+1)!/(N+1-k)! = (r+1).descFactorial k`, `Dᵢ ≤ 𝒟ᵢ`, and `prim_basis_from_minors`'
`∏ℛ ≤ 2^{1-ρ}(ρ!)²r^ρ|Δ_J|∏_J a_i` gives exactly the theorem's two alternatives with
`constA r ρ = 2^{1-ρ}(ρ!)²r^ρ (r+1).descFactorial ρ` (case `ε=true`, `k = ρ`) and
`constB r ρ = 2^{1-ρ}(ρ!)²r^ρ (r+1).descFactorial (ρ+1)` (case `ε=false`, `k = ρ+1`).
So the constant bookkeeping is right; **no weakening of `constA`/`constB` is needed**, and
`one_le_cardMod` is not the right tool (the bound `cardMod ≥ Sq m + 1` from the collision analysis is).

**Case analysis (`ℓ = k-1`; design step 4) checked.** With `W = span (e₀, (0,c_m))`
(`dim W = r`, the `c_m` being ℚ-independent) and `G' = G_a^ε × ker 𝒵`:
`W ⊓ Lie G' = ℂe₀ ⊕ (span c ⊓ (span M)^⊥)` for `ε = true` (and `= span c ⊓ (span M)^⊥` for
`ε = false`); hence `ℓ = ellW w ε M` equals `(r-1) - dim(span c ⊓ (span M)^⊥)` resp.
`r - dim(span c ⊓ (span M)^⊥)`. So `ℓ = k-1` (`k = ρ` resp. `k = 1+ρ`) is equivalent to
`(span M)^⊥ ⊆ span c`, i.e. to `(span c)^⊥ ⊆ span M`, and since `B ≠ 0` is orthogonal to every
`c_m` (hypothesis `hcB`) we get `(span c)^⊥ = ℂ·B` and therefore **`B ∈ ℚ-span M`** — exactly the
second requirement of the conclusion. (So the case analysis is sound; only the two `sorry`'d
siblings and the quantitative collision analysis via (E0)–(E3) remain.)

**Blocking.** `zero_estimate_stepwise` (P86*) and `prim_basis_from_minors` are dispatched siblings
and are still `sorry`; this file's theorem cannot be *verified* before they land, since its proof
is an assembly over their statements (nothing about the statement itself is in doubt).
-/

/-- `hvan` (stated with `ptS`/`applyDer`) implies the vanishing hypothesis of
`zero_estimate_stepwise` (stated with `ptTheta θ`, `θ = exp ∘ ℓ`, and `applyW` with
`w = (e₀, (0, c m))`): take `t0 = 0` and use `hSsum`, `hTsum`. This is the instantiation the
assembly performs. -/
lemma ze_hvan_of_hvan {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℂ) (ℓ : Fin r → ℂ)
    (c : Fin (r-1) → Fin r → ℚ) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ)
    (hSsum : ((∑ m ∈ Finset.range (r+1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r+1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (hvan : ∀ s : ℕ, (s:ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r-1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0) :
    ∀ s : ℕ, s ≤ ∑ m ∈ Finset.range (r+1), Sq m → ∀ t : Fin (r-1) → ℕ,
      ∑ k, t k ≤ ∑ m ∈ Finset.range (r+1), Tq m →
      MvPolynomial.eval (ptTheta (fun i => Complex.exp (ℓ i)) s)
        (applyW (N := r) (q := r-1)
          (fun m => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) t P) = 0 := by
  intro s hs t ht
  have hs' : (s : ℝ) ≤ 𝒮 := le_trans (by exact_mod_cast hs) hSsum
  have ht' : ((0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 := by
    have h1 : ((∑ k, t k : ℕ) : ℝ) ≤ ((∑ m ∈ Finset.range (r+1), Tq m : ℕ) : ℝ) := by
      exact_mod_cast ht
    simpa using le_trans h1 hTsum
  have hw : applyW (N := r) (q := r-1)
      (fun m => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) t P = applyDer c 0 t P := by
    have h := applyDer_eq_pderiv_applyW c 0 t P
    simpa only [Function.iterate_zero, id_eq] using h
  rw [← ptS_eq_ptTheta, hw]
  exact hvan s hs' 0 t ht'

/-- `hΛ` forces the budget to be positive: if `𝒮 ≤ 0` then `π/𝒮 ≤ 0`, contradicting
`‖·‖ < π/𝒮`. -/
lemma Spos_of_hLambda {r : ℕ} (B : Fin r → ℤ) (ℓ : Fin r → ℂ) (𝒮 : ℝ)
    (hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮) : 0 < 𝒮 := by
  by_contra h
  have h𝒮 : 𝒮 ≤ 0 := not_lt.mp h
  have hle : Real.pi / 𝒮 ≤ 0 := by
    rcases lt_or_eq_of_le h𝒮 with h' | h'
    · exact le_of_lt (div_neg_of_pos_of_neg Real.pi_pos h')
    · rw [h', div_zero]
  have hnn : (0 : ℝ) ≤ ‖∑ i, (B i : ℂ) * ℓ i‖ := norm_nonneg _
  linarith

/-- The vanishing hypothesis of `zero_estimate_stepwise` at level `N = r`, in the operator family
`w = (e₀, (0, c_m))` (which contains `∂₀`, unlike the family used in `ze_hvan_of_hvan`). -/
lemma ze_hvan_full {r : ℕ} (P : MvPolynomial (Fin (r + 1)) ℂ) (ℓ : Fin r → ℂ)
    (c : Fin (r - 1) → Fin r → ℚ) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0) :
    ∀ s : ℕ, s ≤ ∑ m ∈ Finset.range (r + 1), Sq m → ∀ t : Fin (r - 1 + 1) → ℕ,
      ∑ k, t k ≤ ∑ m ∈ Finset.range (r + 1), Tq m →
      MvPolynomial.eval (ptTheta (fun i => Complex.exp (ℓ i)) s)
        (applyW (N := r) (q := r - 1 + 1)
          (Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
            (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ)))) t P) = 0 := by
  intro s hs t ht
  have hs' : (s : ℝ) ≤ 𝒮 := le_trans (by exact_mod_cast hs) hSsum
  have htsum : (∑ k : Fin (r - 1 + 1), t k) = t 0 + ∑ m : Fin (r - 1), t m.succ :=
    Fin.sum_univ_succ t
  have ht' : ((t 0 + ∑ m : Fin (r - 1), t m.succ : ℕ) : ℝ) ≤ 𝒯 := by
    rw [← htsum]
    exact le_trans (by exact_mod_cast ht) hTsum
  rw [← ptS_eq_ptTheta, applyW_cons_eq_applyDer c t P]
  exact hvan s hs' (t 0) (fun m => t m.succ) ht'

/-- `1 ≤ ⌊𝒟 i⌋₊` from the two degree hypotheses of `multiplicity_prop`. -/
lemma one_le_floor_of {r : ℕ} {𝒟 : Fin (r + 1) → ℝ} (h𝒟0 : 1 ≤ 𝒟 0)
    (hnd : ∀ j : Fin r, 1 ≤ 𝒟 j.succ) : ∀ i : Fin (r + 1), 1 ≤ ⌊𝒟 i⌋₊ := by
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact Nat.le_floor (by exact_mod_cast h𝒟0)
  · exact Nat.le_floor (by exact_mod_cast hnd j)

/-- **Non-degenerate hypothesis package.** If every torus degree is at least `1`, the data of
`multiplicity_prop` at level `N = r` with `δ = 𝒟` is a valid `ZEData r r`. -/
noncomputable def zedata_nondegenerate {r : ℕ} (hr : 2 ≤ r) (𝒟 : Fin (r + 1) → ℝ)
    (hδnn : ∀ i, 0 ≤ 𝒟 i) (h𝒟0 : 1 ≤ 𝒟 0) (hnd : ∀ j : Fin r, 1 ≤ 𝒟 j.succ)
    (𝒮 : ℝ) (hSpos : 0 < 𝒮) (Sq Tq : ℕ → ℕ)
    (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m) (hTa : ∀ m, m < r → Tq (m + 1) ≤ Tq m)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hE0 : ∀ j : Fin r, ((r : ℝ) + 1) * 𝒟 j.succ < (Tq 0 : ℝ) + 1)
    (hE1 : ∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, 𝒟 i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (hE2 : ((r + 1).factorial : ℝ) * ∏ i, 𝒟 i < ((Sq r : ℝ) + 1) * ((Tq r + r).choose r : ℝ))
    (hE3 : ((r + 1).factorial : ℝ) * ∏ i : Fin r, 𝒟 i.succ <
      ((Sq (r - 1) : ℝ) + 1) * ((Tq (r - 1) + (r - 1)).choose (r - 1) : ℝ))
    (B : Fin r → ℤ) (hB : B ≠ 0) (ℓ : Fin r → ℂ) (hℓ : LinearIndependent ℚ ℓ)
    (hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮) : ZEData r r := by
  have hE2' : ((r + 1).factorial : ℝ) * ∏ i : Fin (r + 1), ((⌊𝒟 i⌋₊ : ℕ) : ℝ) <
      ((Sq r : ℝ) + 1) * ((Tq r + r).choose r : ℝ) := by
    have hle : (∏ i : Fin (r + 1), ((⌊𝒟 i⌋₊ : ℕ) : ℝ)) ≤ ∏ i : Fin (r + 1), 𝒟 i :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le (hδnn i))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hE2
  have hE3' : ((r + 1).factorial : ℝ) * ∏ i : Fin r, ((⌊𝒟 i.succ⌋₊ : ℕ) : ℝ) <
      ((Sq (r - 1) : ℝ) + 1) * ((Tq (r - 1) + (r - 1)).choose (r - 1) : ℝ) := by
    have hle : (∏ i : Fin r, ((⌊𝒟 i.succ⌋₊ : ℕ) : ℝ)) ≤ ∏ i : Fin r, 𝒟 i.succ :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le (hδnn i.succ))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hE3
  exact
  { hNr := le_rfl
    hr := hr
    δ := 𝒟
    hδnn := hδnn
    hδ0 := h𝒟0
    hδ1 := one_le_floor_of h𝒟0 hnd
    𝒮 := 𝒮
    hSpos := hSpos
    Sq := Sq
    Tq := Tq
    hSa := hSa
    hTa := hTa
    hSsum := hSsum
    hE0 := hE0
    hE1 := hE1
    hE2 := fun _ => hE2'
    hE3 := fun _ => hE3'
    B := B
    hB := hB
    ℓ := ℓ
    hℓ := hℓ
    hΛ := hΛ }

/-- `ellW_dichotomy` in the form consumed by `ze_engine` (with `(if ε then 0 else 1) + ρ - 1`
instead of `(if ε then ρ else ρ + 1) - 1`). -/
lemma ldich_of_dichotomy {r : ℕ} (hr : 2 ≤ r) (ρ : ℕ) (hρr : ρ ≤ r)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (M : Fin ρ → Fin r → ℤ) (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) (ε : Bool) :
    ellW (N := r) (q := r - 1 + 1)
        (Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
          (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ)))) ε M =
      (if ε then 0 else 1) + ρ - 1 ∨
    ellW (N := r) (q := r - 1 + 1)
        (Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
          (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ)))) ε M =
      (if ε then 0 else 1) + ρ := by
  have h := ellW_dichotomy hr hρr c hc M hM ε
    (Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))))
    (Fin.cons_zero _ _) (fun m => Fin.cons_succ _ _ m)
  rcases h with h | h
  · left
    rw [h]
    rcases ε with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · right
    rw [h]
    rcases ε with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The minor of a `0 × N` matrix on an empty column set is `1`. -/
lemma minorJ_zero {N ρ : ℕ} {M : Fin ρ → Fin N → ℤ} {J : Finset (Fin N)} (hJ : J.card = ρ)
    (h0 : J.card = 0) : minorJ M J hJ = 1 := by
  obtain rfl : J = ∅ := Finset.card_eq_zero.mp h0
  have hρ : ρ = 0 := by
    rw [← hJ]
    simp
  subst hρ
  rw [minorJ]
  exact Matrix.det_fin_zero

/-- **The non-degenerate case of `multiplicity_prop`.** The mathematics is entirely in
`ze_engine`; here we build the hypothesis package, run `zero_estimate_stepwise` in the operator
family `w = (e₀, (0, c_m))` (which contains `∂₀`) and feed its output to the engine. `hmin` is the
interface to `prim_basis_from_minors`. -/
theorem mp_main {r : ℕ} (hr : 2 ≤ r) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : P ≠ 0) (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j)
    (h𝒟0 : 1 ≤ 𝒟 0) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < r → Tq (m + 1) ≤ Tq m)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (hnd : ∀ j : Fin r, 1 ≤ 𝒟 j.succ)
    (hE0 : ∀ j : Fin r, ((r : ℝ) + 1) * 𝒟 j.succ < (Tq 0 : ℝ) + 1)
    (hE1 : ∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, 𝒟 i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (hE2 : ((r + 1).factorial : ℝ) * ∏ i, 𝒟 i < ((Sq r : ℝ) + 1) * ((Tq r + r).choose r : ℝ))
    (hE3 : ((r + 1).factorial : ℝ) * ∏ i : Fin r, 𝒟 i.succ <
      ((Sq (r - 1) : ℝ) + 1) * ((Tq (r - 1) + (r - 1)).choose (r - 1) : ℝ))
    (B : Fin r → ℤ) (hB : B ≠ 0) (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0) (ℓ : Fin r → ℂ) (hℓ : LinearIndependent ℚ ℓ)
    (hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0)
    (hmin : ∀ (ρ : ℕ), 1 ≤ ρ → ρ ≤ r → ∀ (M : Fin ρ → Fin r → ℤ), PrimSys M →
      ∀ (a : Fin r → ℝ), (∀ i, 0 < a i) →
      ∀ (J₀ : Finset (Fin r)) (hJ₀ : J₀.card = ρ),
        (∀ (I : Finset (Fin r)) (hI : I.card = ρ),
          |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
        ∃ M' : Fin ρ → Fin r → ℤ, PrimSys M' ∧
          Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
          (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
            (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ *
              |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < r ∧ ∀ a : Fin r → ℝ, (∀ i, 0 < a i) →
      ∃ M : Fin ρ → Fin r → ℤ, PrimSys M ∧
        (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) ∧
        ∃ J : Finset (Fin r), J.card = ρ ∧
          ((∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq (ρ - 1) : ℝ) + 1) *
                ((Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
              constA r ρ * ∏ i ∈ J, (a i * 𝒟 i.succ) ∨
            (∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq ρ : ℝ) + 1) * ((Tq ρ + ρ).choose ρ : ℝ) ≤
              constB r ρ * 𝒟 0 * ∏ i ∈ J, (a i * 𝒟 i.succ)) := by
  classical
  have hδnn : ∀ i : Fin (r + 1), 0 ≤ 𝒟 i := fun i => le_trans (Nat.cast_nonneg _) (hdeg i)
  have hSpos : 0 < 𝒮 := Spos_of_hLambda B ℓ 𝒮 hΛ
  let hD : ZEData r r :=
    zedata_nondegenerate hr 𝒟 hδnn h𝒟0 hnd 𝒮 hSpos Sq Tq hSa hTa hSsum hE0 hE1 hE2 hE3 B hB ℓ hℓ
      hΛ
  set w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ :=
    Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) with hw
  have hw0 : w 0 = Pi.single (0 : Fin (r + 1)) (1 : ℂ) := by rw [hw]; exact Fin.cons_zero _ _
  have hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ)) := by
    intro m; rw [hw]; exact Fin.cons_succ _ _ m
  have hθ : ∀ i : Fin r, Complex.exp (ℓ i) ≠ 0 := fun i => Complex.exp_ne_zero (ℓ i)
  obtain ⟨ε, ρ, M, hρr, hM, hε0, m, hm, hineq⟩ :=
    zero_estimate_stepwise (N := r) (q := r - 1 + 1) P hP (fun i => ⌊𝒟 i⌋₊)
      (one_le_floor_of h𝒟0 hnd) (fun i => Nat.le_floor (hdeg i)) w (fun i => Complex.exp (ℓ i)) hθ
      Sq Tq (ze_hvan_full P ℓ c 𝒮 𝒯 Sq Tq hSsum hTsum hvan)
  have hLpos : ε = false → 1 ≤ ellW w ε M := by
    intro hε
    rw [hε, hw]
    exact one_le_ellW_false c ρ M
  have hLdich := ldich_of_dichotomy hr ρ hρr c hc M hM.1 ε
  have hGoodB : ellW w ε M = (if ε then 0 else 1) + ρ - 1 →
      (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) := by
    intro hL
    have hρ1 : 1 ≤ ρ := by
      by_contra hlt
      have h0 : ρ = 0 := by omega
      rcases ε with _ | _
      · have h1 := hLpos rfl
        have h2 : ellW w false M = 0 := by
          have h3 : (if (false : Bool) = true then (0 : ℕ) else 1) + ρ - 1 = 0 := by
            rw [h0]
            simp
          exact hL.trans h3
        omega
      · exact hε0 ⟨rfl, h0⟩
    have hL' : ellW w ε M = (if ε then ρ else ρ + 1) - 1 := by
      rw [hL]
      rcases ε with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    exact ellW_B_mem_span hr hρ1 hρr c hc M hM.1 B hB hcB ε w hw0 hw1 hL'
  have hminr : ∀ (a : Fin r → ℝ), (∀ i, 0 < a i) →
      ∀ (J₀ : Finset (Fin r)) (hJ₀ : J₀.card = ρ),
        (∀ (I : Finset (Fin r)) (hI : I.card = ρ),
          |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
        ∃ M' : Fin ρ → Fin r → ℤ, PrimSys M' ∧
          Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
          (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
            (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ *
              |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    intro a ha J₀ hJ₀ hmax
    rcases Nat.eq_zero_or_pos ρ with h0 | hρ1
    · subst h0
      refine ⟨M, hM, rfl, ?_⟩
      have hΔ : minorJ M J₀ hJ₀ = 1 := minorJ_zero hJ₀ hJ₀
      have hJ0' : J₀ = ∅ := Finset.card_eq_zero.mp hJ₀
      have hleft : (∏ j : Fin 0, ∑ i : Fin r, a i * |(M j i : ℝ)|) = 1 := by simp
      have hright : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * (((0 : ℕ).factorial : ℝ) ^ 2) *
          (r : ℝ) ^ (0 : ℕ) * |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i = 2 := by
        rw [hΔ, hJ0']
        norm_num
      rw [hleft, hright]
      norm_num
    · exact hmin ρ hρ1 hρr M hM a ha J₀ hJ₀ hmax
  obtain ⟨ρ', hρ'1, hρ'r, hconcl⟩ :=
    ze_engine hD ε ρ M m (ellW w ε M) hρr hM hε0 hm hLdich hLpos hGoodB hminr hineq
  exact ⟨ρ', hρ'1, hρ'r, hconcl⟩

/-- **The degenerate case of `multiplicity_prop`.** When some coordinate has `𝒟 i.succ < 1`,
`P` has degree `0` in `Y_{i+1}`. `B_eq_zero_of_deg_lt_one` first shows that `B` vanishes on every
degenerate coordinate; `quotient_reduction_core` then drops those coordinates (renaming `P` to
`P'` with `P = rename (liftIdx σ) P'`) and transports the vanishing of `applyDer` to the vanishing
of `applyW` for the restricted family `w = (e₀, (0, c m ∘ σ))` at level `N' < r`; the engine
`ze_engine` runs at that level with `B ∘ σ`, and `mp_pullback` returns the conclusion to level
`r` via `M = extM σ M'`, `J = J'.map σ`. -/
theorem mp_degenerate {r : ℕ} (hr : 2 ≤ r) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : P ≠ 0) (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j)
    (h𝒟0 : 1 ≤ 𝒟 0) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < r → Tq (m + 1) ≤ Tq m)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (hE0 : ∀ j : Fin r, ((r : ℝ) + 1) * 𝒟 j.succ < (Tq 0 : ℝ) + 1)
    (hE1 : ∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, 𝒟 i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (hE2 : ((r + 1).factorial : ℝ) * ∏ i, 𝒟 i < ((Sq r : ℝ) + 1) * ((Tq r + r).choose r : ℝ))
    (hE3 : ((r + 1).factorial : ℝ) * ∏ i : Fin r, 𝒟 i.succ <
      ((Sq (r - 1) : ℝ) + 1) * ((Tq (r - 1) + (r - 1)).choose (r - 1) : ℝ))
    (B : Fin r → ℤ) (hB : B ≠ 0) (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0) (ℓ : Fin r → ℂ) (hℓ : LinearIndependent ℚ ℓ)
    (hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0)
    (hdg : ∃ i : Fin r, 𝒟 i.succ < 1) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < r ∧ ∀ a : Fin r → ℝ, (∀ i, 0 < a i) →
      ∃ M : Fin ρ → Fin r → ℤ, PrimSys M ∧
        (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) ∧
        ∃ J : Finset (Fin r), J.card = ρ ∧
          ((∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq (ρ - 1) : ℝ) + 1) *
                ((Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
              constA r ρ * ∏ i ∈ J, (a i * 𝒟 i.succ) ∨
            (∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq ρ : ℝ) + 1) * ((Tq ρ + ρ).choose ρ : ℝ) ≤
              constB r ρ * 𝒟 0 * ∏ i ∈ J, (a i * 𝒟 i.succ)) := by
  classical
  obtain ⟨i, hi⟩ := hdg
  have hBZdeg : ∀ k : Fin r, 𝒟 k.succ < 1 → B k = 0 := fun k hk =>
    B_eq_zero_of_deg_lt_one hr P hP 𝒟 hdeg h𝒟0 𝒮 𝒯 Sq Tq hSa hTa hSsum hTsum hE0 hE1 hE2 hE3
      B hB c hc hcB ℓ hℓ hΛ hvan k hk
  obtain ⟨N', σ, P', δ, w, hN'lt, hσmono, hσdeg, hP'ne, hδnn, hδ0, hδ1, hdeg', hδeq, hw1, hw0,
      hvan'⟩ := quotient_reduction_core P hP 𝒟 hdeg h𝒟0 Sq Tq 𝒮 𝒯 hSsum hTsum c ℓ hvan i hi
  have hσinj : Function.Injective σ := hσmono.injective
  have hBZ : ∀ k, k ∉ Set.range σ → B k = 0 := fun k hk => hBZdeg k (hσdeg k hk)
  have hBσ : (fun j => B (σ j)) ≠ 0 := by
    intro h0; apply hB; funext k
    by_cases hk : k ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hk; exact congr_fun h0 j
    · exact hBZ k hk
  have hΛσ : ‖∑ j, ((B (σ j) : ℤ) : ℂ) * ℓ (σ j)‖ < Real.pi / 𝒮 := by
    have h : ∑ k, (B k : ℂ) * ℓ k = ∑ j, ((B (σ j) : ℤ) : ℂ) * ℓ (σ j) :=
      zeroDeg_sum_range_eq σ hσinj (fun k => (B k : ℂ) * ℓ k) (fun k hk => by simp [hBZ k hk])
    rw [← h]; exact hΛ
  have hSpos : 0 < 𝒮 := Spos_of_hLambda B ℓ 𝒮 hΛ
  have hsub : Finset.range (N' + 1) ⊆ Finset.range (r + 1) := Finset.range_mono (by omega)
  have hSsum' : ((∑ m ∈ Finset.range (N' + 1), Sq m : ℕ) : ℝ) ≤ 𝒮 :=
    le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset hsub) hSsum
  have hE1δ : ∀ m, m < r → ∀ e : Fin (N' + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ) := by
    intro m hm e he hs
    have h := hE1_extend σ hσmono 𝒟 Sq Tq m hm hE1 e he hs
    simpa only [← hδeq] using h
  let D : ZEData N' r :=
    { hNr := hN'lt.le, hr := hr, δ := δ, hδnn := hδnn, hδ0 := hδ0, hδ1 := hδ1, 𝒮 := 𝒮,
      hSpos := hSpos, Sq := Sq, Tq := Tq, hSa := fun m hm => hSa m (by omega),
      hTa := fun m hm => hTa m (by omega), hSsum := hSsum',
      hE0 := fun j => by rw [hδeq, zeroDeg_liftIdx_succ]; exact hE0 (σ j),
      hE1 := hE1δ, hE2 := fun h => absurd h (by omega), hE3 := fun h => absurd h (by omega),
      B := fun j => B (σ j), hB := hBσ, ℓ := fun j => ℓ (σ j), hℓ := hℓ.comp σ hσinj,
      hΛ := hΛσ }
  obtain ⟨ε, ρ, M, hρN, hM, hε0, m, hm, hineq⟩ :=
    zero_estimate_stepwise (N := N') (q := r - 1 + 1) P' hP'ne (fun j => ⌊δ j⌋₊) hδ1 hdeg' w
      (fun j => Complex.exp (ℓ (σ j))) (fun j => Complex.exp_ne_zero _) Sq Tq hvan'
  obtain ⟨hLdich, hLpos, hGoodB⟩ :=
    reduced_ellW_facts σ hσinj c hc B hB hcB hBZ w hw0 hw1 hρN M hM ε hε0
  have hminr : ∀ (a : Fin N' → ℝ), (∀ i, 0 < a i) →
      ∀ (J₀ : Finset (Fin N')) (hJ₀ : J₀.card = ρ),
        (∀ (I : Finset (Fin N')) (hI : I.card = ρ),
          |(minorJ M I hI : ℝ)| * ∏ i ∈ I, a i ≤ |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i) →
        ∃ M' : Fin ρ → Fin N' → ℤ, PrimSys M' ∧
          Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
          (∏ j, ∑ i, a i * |(M' j i : ℝ)|) ≤
            (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (N' : ℝ) ^ ρ *
              |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i := by
    intro a ha J₀ hJ₀ hmax
    rcases Nat.eq_zero_or_pos ρ with h0 | hρ1
    · subst h0
      refine ⟨M, hM, rfl, ?_⟩
      have hΔ : minorJ M J₀ hJ₀ = 1 := minorJ_zero hJ₀ hJ₀
      have hJ0' : J₀ = ∅ := Finset.card_eq_zero.mp hJ₀
      have hleft : (∏ j : Fin 0, ∑ i : Fin N', a i * |(M j i : ℝ)|) = 1 := by simp
      have hright : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * (((0 : ℕ).factorial : ℝ) ^ 2) *
          (N' : ℝ) ^ (0 : ℕ) * |(minorJ M J₀ hJ₀ : ℝ)| * ∏ i ∈ J₀, a i = 2 := by
        rw [hΔ, hJ0']
        norm_num
      rw [hleft, hright]
      norm_num
    · exact prim_basis_from_minors hρ1 hρN M hM a ha J₀ hJ₀ hmax
  have hout := ze_engine D ε ρ M m (ellW w ε M) hρN hM hε0 hm hLdich hLpos hGoodB hminr hineq
  exact mp_pullback σ hσinj 𝒟 δ hδeq Sq Tq B hBZ hout

/-- BW §10 Proposition, restated for the P86* route. Changes from BW: the budgets are sums
(`∑ 𝒮ₘ ≤ 𝒮`, `∑ 𝒯ₘ ≤ 𝒯`, as on BW p. 32); (5) is replaced by the exclusion conditions (E0)–(E3)
with Philippon's normalisation `(r+1)!/(r-m)!`; `B` is integral; the conclusion has two cases
(`G_a × H'` and `0 × H'`) with constants `constA`, `constB`. Route: reduce to the torus
coordinates with `𝒟ᵢ ≥ 1` (a coordinate with `𝒟ᵢ < 1` has degree `0`, so `P` lives on the
quotient by that `G_m`; `ℓ` is unchanged), apply `zero_estimate_stepwise` with `Dᵢ = ⌊𝒟ᵢ⌋`,
`W = span(∂₀, D_m)`, `Σ_m = {0..Sq m}`, split into cases by `ℓ ∈ {k−1, k}` (`ℓ = k−1 ⇔ B ∈ ℚ𝒵`),
exclude `ℓ = k`, `G_a × 1`, `0 × 1` and point collisions by (E0)–(E3) and `hΛ`, then
`prim_basis_from_minors`. -/
theorem multiplicity_prop {r : ℕ} (hr : 2 ≤ r) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : P ≠ 0) (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j)
    (h𝒟0 : 1 ≤ 𝒟 0) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < r → Tq (m + 1) ≤ Tq m)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (hE0 : ∀ j : Fin r, ((r : ℝ) + 1) * 𝒟 j.succ < (Tq 0 : ℝ) + 1)
    (hE1 : ∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, 𝒟 i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (hE2 : ((r + 1).factorial : ℝ) * ∏ i, 𝒟 i < ((Sq r : ℝ) + 1) * ((Tq r + r).choose r : ℝ))
    (hE3 : ((r + 1).factorial : ℝ) * ∏ i : Fin r, 𝒟 i.succ <
      ((Sq (r - 1) : ℝ) + 1) * ((Tq (r - 1) + (r - 1)).choose (r - 1) : ℝ))
    (B : Fin r → ℤ) (hB : B ≠ 0) (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0) (ℓ : Fin r → ℂ) (hℓ : LinearIndependent ℚ ℓ)
    (hΛ : ‖∑ i, (B i : ℂ) * ℓ i‖ < Real.pi / 𝒮)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < r ∧ ∀ a : Fin r → ℝ, (∀ i, 0 < a i) →
      ∃ M : Fin ρ → Fin r → ℤ, PrimSys M ∧
        (fun i => (B i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (M j i : ℚ)) ∧
        ∃ J : Finset (Fin r), J.card = ρ ∧
          ((∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq (ρ - 1) : ℝ) + 1) *
                ((Tq (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) ≤
              constA r ρ * ∏ i ∈ J, (a i * 𝒟 i.succ) ∨
            (∏ j, ∑ i, a i * |(M j i : ℝ)|) * ((Sq ρ : ℝ) + 1) * ((Tq ρ + ρ).choose ρ : ℝ) ≤
              constB r ρ * 𝒟 0 * ∏ i ∈ J, (a i * 𝒟 i.succ)) := by
  by_cases hnd : ∀ j : Fin r, 1 ≤ 𝒟 j.succ
  · exact mp_main hr P hP 𝒟 hdeg h𝒟0 𝒮 𝒯 Sq Tq hSa hTa hSsum hTsum hnd hE0 hE1 hE2 hE3 B hB c hc
      hcB ℓ hℓ hΛ hvan (fun ρ h1 h2 M hM a ha J hJ hmax =>
        prim_basis_from_minors h1 h2 M hM a ha J hJ hmax)
  · push Not at hnd
    exact mp_degenerate hr P hP 𝒟 hdeg h𝒟0 𝒮 𝒯 Sq Tq hSa hTa hSsum hTsum hE0 hE1 hE2 hE3 B hB c
      hc hcB ℓ hℓ hΛ hvan hnd

end Work.BW

end

/- SOURCE: Submission.Work.BW.rdnDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Auxiliary closed-form quantities for `Work.BW.rank_drop_numerics` (BW §21 check (30)). -/

namespace Work.BW

/-- `u = 2rd`, the base of the real powers. -/
noncomputable def rdnU (r d : ℕ) : ℝ := 2 * (r : ℝ) * (d : ℝ)

/-- `log u = log(2rd)`. -/
noncomputable def rdnL (r d : ℕ) : ℝ := Real.log (rdnU r d)

/-- The exponent `50·cap(r) = 26.8·r/(r − 0.536)` bounding `−r log ξ`. -/
noncomputable def rdnCap (r : ℕ) : ℝ := 26.8 * (r : ℝ) / ((r : ℝ) - 0.536)

/-- `u^(50 cap)`. -/
noncomputable def rdnPowD (r d : ℕ) : ℝ := (rdnU r d) ^ (rdnCap r)

/-- `u^26.8`, the guaranteed growth of `ξ^{-rI}`. -/
noncomputable def rdnPC (r d : ℕ) : ℝ := (rdnU r d) ^ (26.8 : ℝ)

/-- `δ = 11.75/(8 u^(50cap))`. -/
noncomputable def rdnDel (r d : ℕ) : ℝ := 11.75 / (8 * rdnPowD r d)

/-- `γ = 4/(u · u^(50 log 2)) = 2/(r d u^{50 log 2})`. -/
noncomputable def rdnGam (r d : ℕ) : ℝ := 4 / (rdnU r d * (rdnU r d) ^ (50 * Real.log 2))

/-- `C = 2 r^r (32d)^{r+1} log(2rd)`; `pD r d σ = C · ∏ σ` by definition. -/
noncomputable def rdnC (r d : ℕ) : ℝ :=
  2 * (r : ℝ) ^ r * ((32 : ℝ) * (d : ℝ)) ^ (r + 1) * rdnL r d

theorem rdnU_pos {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) : 0 < rdnU r d := by
  unfold rdnU; positivity

theorem rdnU_one_le {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) : 1 ≤ rdnU r d := by
  unfold rdnU
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  have : (1:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem pD_eq_rdnC {r d : ℕ} (σ : Fin r → ℝ) :
    pD r d σ = rdnC r d * ∏ j, σ j := by
  unfold pD rdnC rdnL rdnU
  push_cast
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.rdnNumB -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## Helper estimates for `rdnNumB`

The main inequality is proved by taking logarithms of both sides.  All the
quantities involved are positive, and writing `A = log 2`, `B = log r`,
`C = log d`, `log u = A + B + C` (with `u = rdnU r d = 2 r d`) the target turns
into a *linear* inequality in `A, B, C` whose coefficients are all negative.
-/

/-- The cap `rdnCap r = 26.8 r/(r−0.536)` satisfies `cap·ρ ≤ 26.8ρ + 14.4`. -/
lemma rdnCap_mul_le {r ρ : ℕ} (hr : 2 ≤ r) (hρr : ρ < r) :
    rdnCap r * (ρ : ℝ) ≤ 26.8 * (ρ : ℝ) + 14.4 := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hpos : 0 < (r:ℝ) - 0.536 := by linarith
  have hρr' : (ρ:ℝ) + 1 ≤ (r:ℝ) := by
    have h : ρ + 1 ≤ r := by omega
    exact_mod_cast h
  unfold rdnCap
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [hr2, hρr']

/-- `log (rdnU r d) = log 2 + log r + log d`. -/
lemma log_rdnU {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    Real.log (rdnU r d) = Real.log 2 + Real.log r + Real.log d := by
  have hr' : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  rw [rdnU, Real.log_mul (by positivity) hd'.ne', Real.log_mul (by norm_num) hr'.ne']

/-- Upper bound for `log (constB r ρ)`. -/
lemma log_constB_le {r ρ : ℕ} (hr : 2 ≤ r) (hρ1 : 1 ≤ ρ) (hρr : ρ < r) :
    Real.log (constB r ρ) ≤
      (1 - (ρ:ℝ)) * Real.log 2 + 3*(ρ:ℝ)*Real.log r + ((ρ:ℝ)+1)*(Real.log 2 + Real.log r) := by
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hρpos : (0:ℝ) < (ρ:ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hfactpos : (0:ℝ) < (ρ.factorial : ℝ) := by exact_mod_cast ρ.factorial_pos
  have hdfpos : (0:ℝ) < ((r+1).descFactorial (ρ+1) : ℝ) := by
    have : 0 < (r+1).descFactorial (ρ+1) := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this
  have hlog : Real.log (constB r ρ) =
      (1 - (ρ:ℝ)) * Real.log 2 + 2 * Real.log (ρ.factorial:ℝ) + (ρ:ℝ) * Real.log r
        + Real.log ((r+1).descFactorial (ρ+1) : ℝ) := by
    unfold constB
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_zpow]
    push_cast
    ring
  rw [hlog]
  have h1 : Real.log (ρ.factorial:ℝ) ≤ (ρ:ℝ)*Real.log r := by
    have hfe : ((ρ.factorial:ℝ)) ≤ ((r:ℝ)^ρ) := by
      have h1' : (ρ.factorial:ℝ) ≤ (ρ:ℝ)^ρ := by exact_mod_cast Nat.factorial_le_pow ρ
      have h2' : (ρ:ℝ)^ρ ≤ (r:ℝ)^ρ :=
        pow_le_pow_left₀ (le_of_lt hρpos) (by exact_mod_cast (le_of_lt hρr)) _
      linarith
    calc Real.log (ρ.factorial:ℝ) ≤ Real.log ((r:ℝ)^ρ) := Real.log_le_log hfactpos hfe
      _ = (ρ:ℝ) * Real.log r := by rw [Real.log_pow]
  have h2 : Real.log ((r+1).descFactorial (ρ+1) : ℝ) ≤ ((ρ:ℝ)+1)*(Real.log 2 + Real.log r) := by
    have hdle : ((r+1).descFactorial (ρ+1) : ℝ) ≤ ((r+1:ℝ))^(ρ+1) := by
      exact_mod_cast Nat.descFactorial_le_pow (r+1) (ρ+1)
    have h2r : ((r+1:ℝ)) ≤ 2 * (r:ℝ) := by linarith
    have hpow : ((r+1:ℝ))^(ρ+1) ≤ (2*(r:ℝ))^(ρ+1) := pow_le_pow_left₀ (by positivity) h2r _
    calc Real.log ((r+1).descFactorial (ρ+1) : ℝ) ≤ Real.log (((r+1:ℝ))^(ρ+1)) :=
          Real.log_le_log hdfpos hdle
      _ ≤ Real.log ((2*(r:ℝ))^(ρ+1)) := Real.log_le_log (by positivity) hpow
      _ = ((ρ:ℝ)+1) * (Real.log 2 + Real.log r) := by
            rw [Real.log_pow, Real.log_mul (by norm_num) hrpos.ne']
            push_cast; ring
  linarith

/-- Upper bound for `log (rdnGam r d)`. -/
lemma log_rdnGam_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    Real.log (rdnGam r d) ≤ 2 * Real.log 2 - 35.65 * Real.log (rdnU r d) := by
  have hr1 : 1 ≤ r := by omega
  have hu : 0 < rdnU r d := rdnU_pos hr1 hd
  have hu1 : 1 ≤ rdnU r d := rdnU_one_le hr1 hd
  have hupos : (0:ℝ) < (rdnU r d) ^ (50 * Real.log 2) := Real.rpow_pos_of_pos hu _
  have hlogu : 0 ≤ Real.log (rdnU r d) := Real.log_nonneg hu1
  have hl2 : (34.65:ℝ) ≤ 50 * Real.log 2 := by
    have h := Real.log_two_gt_d9; nlinarith
  have hexp : Real.log (rdnGam r d) =
      2 * Real.log 2 - (1 + 50 * Real.log 2) * Real.log (rdnU r d) := by
    unfold rdnGam
    rw [Real.log_div (by norm_num) (by positivity),
        Real.log_mul hu.ne' hupos.ne', Real.log_rpow hu]
    rw [show Real.log 4 = 2 * Real.log 2 from by
      rw [show (4:ℝ) = 2^2 from by norm_num, Real.log_pow]; norm_num]
    ring
  rw [hexp]
  have : 35.65 * Real.log (rdnU r d) ≤ (1 + 50 * Real.log 2) * Real.log (rdnU r d) :=
    mul_le_mul_of_nonneg_right (by linarith) hlogu
  linarith

/-- `log (rdnPC r d) = 26.8 log (rdnU r d)`. -/
lemma log_rdnPC {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    Real.log (rdnPC r d) = 26.8 * Real.log (rdnU r d) := by
  unfold rdnPC
  rw [Real.log_rpow (rdnU_pos hr hd)]

/-- Lower bound for `ρ · log (rdnDel r d)`. -/
lemma rho_logRdnDel_ge {r ρ d : ℕ} (hr : 2 ≤ r) (hρ1 : 1 ≤ ρ) (hρr : ρ < r) (hd : 1 ≤ d) :
    -((26.8 * (ρ:ℝ) + 14.4) * Real.log (rdnU r d)) ≤ (ρ:ℝ) * Real.log (rdnDel r d) := by
  have hr1 : 1 ≤ r := by omega
  have hu : 0 < rdnU r d := rdnU_pos hr1 hd
  have hupos : (0:ℝ) < (rdnU r d) ^ (rdnCap r) := Real.rpow_pos_of_pos hu _
  have hlogu : 0 ≤ Real.log (rdnU r d) := Real.log_nonneg (rdnU_one_le hr1 hd)
  have hρpos : (0:ℝ) < (ρ:ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hdel : Real.log (rdnDel r d) =
      Real.log (11.75/8) - rdnCap r * Real.log (rdnU r d) := by
    unfold rdnDel rdnPowD
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hupos.ne',
        Real.log_rpow hu]
    rw [Real.log_div (by norm_num : (11.75:ℝ) ≠ 0) (by norm_num : (8:ℝ) ≠ 0)]
    ring
  rw [hdel]
  have h11 : 0 ≤ Real.log (11.75/8) := Real.log_nonneg (by norm_num)
  have hcap : rdnCap r * (ρ:ℝ) ≤ 26.8 * (ρ:ℝ) + 14.4 := rdnCap_mul_le hr hρr
  nlinarith [h11, hcap, hlogu, mul_nonneg hlogu hρpos.le]

/-- **BW §21 check (30), case `0 × H'`** (`rdnNumB`). Let `u = rdnU r d`, `cap = rdnCap r`
(so `u = 2rd`, `cap = 26.8 r/(r-0.536)`). Route: first prove the "reduced" inequality
`2 * ρ^(2ρ) * ρ! * (r+1)^(ρ+1) * r^(ρ+1) * 32^(r+1) ≤ 64^(r-ρ) * 4 * u^(26.8+34.65ρ - cap*ρ)`
using `ρ^(2ρ) ≤ r^(2ρ)`, `(r+1)^(ρ+1) ≤ (2r)^(ρ+1)`, `u ≥ 2r`, `cap*ρ ≤ 26.8ρ+14.4`, `ρ < r`;
then derive this statement from it with `Nat.factorial_le_pow`, `Nat.descFactorial_le_pow`,
`50*Real.log 2 ≥ 34.65` (`Real.log_two_gt_d9`), `u ≥ 2r ≥ 1`, and `Real.rpow_add`. -/
theorem rdnNumB {r ρ : ℕ} (hr : 2 ≤ r) (hρ1 : 1 ≤ ρ) (hρr : ρ < r) (d : ℕ) (hd : 1 ≤ d) :
    constB r ρ * ((r : ℝ) ^ (r + 1) * ((32 : ℝ) * (d : ℝ)) ^ (r + 1)) * (rdnGam r d) ^ ρ *
        (ρ.factorial : ℝ) ≤
      (64 * (r : ℝ) * (d : ℝ)) ^ (r - ρ) * 4 * (d : ℝ) * rdnPC r d * (rdnDel r d) ^ ρ := by
  have hr1 : 1 ≤ r := by omega
  have hd2 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hrp : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdp : (0:ℝ) < (d:ℝ) := by linarith
  have hρnn : (0:ℝ) ≤ (ρ:ℝ) := by exact_mod_cast (by omega : 0 ≤ ρ)
  have hu : 0 < rdnU r d := rdnU_pos hr1 hd
  have hcb : 0 < constB r ρ := by
    have hfactpos : (0:ℝ) < (ρ.factorial : ℝ) := by exact_mod_cast ρ.factorial_pos
    have hdfpos : (0:ℝ) < ((r+1).descFactorial (ρ+1) : ℝ) := by
      have : 0 < (r+1).descFactorial (ρ+1) := Nat.descFactorial_pos.mpr (by omega)
      exact_mod_cast this
    unfold constB
    exact mul_pos (mul_pos (mul_pos (zpow_pos (by norm_num) _) (pow_pos hfactpos 2))
      (pow_pos hrp ρ)) hdfpos
  have hgam : 0 < rdnGam r d := by unfold rdnGam; positivity
  have hdel : 0 < rdnDel r d := by unfold rdnDel rdnPowD; positivity
  have hpc : 0 < rdnPC r d := by unfold rdnPC; positivity
  have hF : 0 < (ρ.factorial : ℝ) := by exact_mod_cast ρ.factorial_pos
  have hA : 0 < (r : ℝ) ^ (r + 1) * ((32 : ℝ) * (d : ℝ)) ^ (r + 1) := by positivity
  have hLpos : 0 < constB r ρ * ((r : ℝ) ^ (r + 1) * ((32 : ℝ) * (d : ℝ)) ^ (r + 1)) *
      (rdnGam r d) ^ ρ * (ρ.factorial : ℝ) := by positivity
  have hRpos : 0 < (64 * (r : ℝ) * (d : ℝ)) ^ (r - ρ) * 4 * (d : ℝ) * rdnPC r d *
      (rdnDel r d) ^ ρ := by positivity
  rw [← Real.log_le_log_iff hLpos hRpos]
  -- log of the left-hand side
  have hlogL : Real.log (constB r ρ * ((r : ℝ) ^ (r + 1) * ((32 : ℝ) * (d : ℝ)) ^ (r + 1)) *
        (rdnGam r d) ^ ρ * (ρ.factorial : ℝ))
      = Real.log (constB r ρ) + Real.log ((r:ℝ)^(r+1)) + Real.log (((32:ℝ)*(d:ℝ))^(r+1))
        + (ρ:ℝ) * Real.log (rdnGam r d) + Real.log (ρ.factorial:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow (rdnGam r d) ρ]
    ring
  -- log of the right-hand side
  have hlogR : Real.log ((64 * (r : ℝ) * (d : ℝ)) ^ (r - ρ) * 4 * (d : ℝ) * rdnPC r d *
        (rdnDel r d) ^ ρ)
      = ((r:ℝ) - (ρ:ℝ)) * (6 * Real.log 2 + Real.log r + Real.log d) + 2 * Real.log 2
        + Real.log d + 26.8 * Real.log (rdnU r d) + (ρ:ℝ) * Real.log (rdnDel r d) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow (rdnDel r d) ρ]
    rw [Real.log_pow (64 * (r:ℝ) * (d:ℝ)) (r - ρ)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by norm_num) hrp.ne']
    rw [log_rdnPC hr1 hd]
    have h64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 from by norm_num, Real.log_pow]; norm_num
    have h4log : Real.log (4:ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 from by norm_num, Real.log_pow]; norm_num
    have hsub : ((r - ρ : ℕ) : ℝ) = (r:ℝ) - (ρ:ℝ) := Nat.cast_sub (le_of_lt hρr)
    rw [h64, h4log, hsub]
  rw [log_rdnU hr1 hd] at hlogR
  rw [hlogL, hlogR]
  -- the linear comparison
  have h1 : Real.log (constB r ρ) ≤ (1 - (ρ:ℝ)) * Real.log 2 + 3*(ρ:ℝ)*Real.log r
      + ((ρ:ℝ)+1)*(Real.log 2 + Real.log r) := log_constB_le hr hρ1 hρr
  have h2 : Real.log ((r:ℝ)^(r+1)) = ((r:ℝ)+1)*Real.log r := by rw [Real.log_pow]; push_cast; ring
  have h3 : Real.log (((32:ℝ)*(d:ℝ))^(r+1)) = ((r:ℝ)+1)*(5*Real.log 2 + Real.log d) := by
    rw [Real.log_pow, Real.log_mul (by norm_num) hdp.ne']
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32:ℝ) = 2^5 from by norm_num, Real.log_pow]; norm_num
    rw [h32]; push_cast; ring
  have h4 : Real.log (rdnGam r d) ≤ 2 * Real.log 2
      - 35.65 * (Real.log 2 + Real.log r + Real.log d) := by
    have h := log_rdnGam_le hr hd
    rwa [log_rdnU hr1 hd] at h
  have h4' : (ρ:ℝ) * Real.log (rdnGam r d) ≤ (ρ:ℝ) * (2 * Real.log 2
      - 35.65 * (Real.log 2 + Real.log r + Real.log d)) := mul_le_mul_of_nonneg_left h4 hρnn
  have h5 : Real.log (ρ.factorial:ℝ) ≤ (ρ:ℝ)*Real.log r := by
    have hfe : ((ρ.factorial:ℝ)) ≤ ((r:ℝ)^ρ) := by
      have h1' : (ρ.factorial:ℝ) ≤ (ρ:ℝ)^ρ := by exact_mod_cast Nat.factorial_le_pow ρ
      have h2' : (ρ:ℝ)^ρ ≤ (r:ℝ)^ρ :=
        pow_le_pow_left₀ hρnn (by exact_mod_cast (le_of_lt hρr)) _
      linarith
    calc Real.log (ρ.factorial:ℝ) ≤ Real.log ((r:ℝ)^ρ) :=
          Real.log_le_log (by exact_mod_cast ρ.factorial_pos) hfe
      _ = (ρ:ℝ) * Real.log r := by rw [Real.log_pow]
  have h6 := rho_logRdnDel_ge hr hρ1 hρr hd
  rw [log_rdnU hr1 hd] at h6
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hρ2 : (1:ℝ) ≤ (ρ:ℝ) := by exact_mod_cast hρ1
  have hG2 : (0:ℝ) ≤ Real.log 2 := by
    exact le_of_lt (Real.log_pos (by norm_num))
  have hGr : (0:ℝ) ≤ Real.log r := Real.log_nonneg (by linarith)
  have hGd : (0:ℝ) ≤ Real.log d := Real.log_nonneg hd2
  nlinarith [h1, h2, h3, h4', h5, h6, hG2, hGr, hGd, hr2, hρ2,
    mul_nonneg hG2 (le_of_lt hrp), mul_nonneg hGr (le_of_lt hrp), mul_nonneg hGd (le_of_lt hrp),
    mul_nonneg hG2 hρnn, mul_nonneg hGr hρnn, mul_nonneg hGd hρnn,
    mul_nonneg hG2 (mul_nonneg hρnn (le_of_lt hrp)), mul_nonneg hGr (mul_nonneg hρnn (le_of_lt hrp)),
    mul_nonneg hGd (mul_nonneg hρnn (le_of_lt hrp))]

end Work.BW

end

/- SOURCE: Submission.Work.BW.rank_drop_numerics -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

/-! # `Work.BW.rank_drop_numerics`

BW §21 numerics, part 2: the check (30), p. 60–61, redone for the two cases of
`multiplicity_prop` with the half split.
-/

namespace Work.BW

/-! ## Elementary auxiliary facts -/

theorem rdnU_eq (r d : ℕ) : rdnU r d = ((2 * r * d : ℕ) : ℝ) := by
  unfold rdnU; push_cast; ring

theorem pI_eq (r d : ℕ) : pI r d = ⌊50 * rdnL r d⌋₊ := rfl

theorem pD0_eq (r d : ℕ) (σ : Fin r → ℝ) :
    pD0 r d σ = ⌊(r : ℝ) * pD r d σ / (2 * rdnL r d)⌋₊ := rfl

theorem pDj_eq (r d : ℕ) (σ : Fin r → ℝ) (j : Fin r) :
    pDj r d σ j = ⌊pD r d σ / ((r : ℝ) * (d : ℝ) * σ j)⌋₊ := rfl

theorem pT_eq (r d : ℕ) (σ : Fin r → ℝ) :
    pT r d σ = ⌊(11.75 : ℝ) * (r : ℝ) * pD r d σ⌋₊ := rfl

theorem pS_cast (r d h : ℕ) : (pS r d h : ℝ) = 16 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
  unfold pS; push_cast; ring

private theorem bwLocal878_calD_zero (r d h : ℕ) (σ : Fin r → ℝ) :
    calD r d h σ 0 = (h : ℝ) * ((pD0 r d σ : ℝ) + 1) := by
  unfold calD; rw [Fin.cons_zero]

private theorem bwLocal878_calD_succ (r d h : ℕ) (σ : Fin r → ℝ) (i : Fin r) :
    calD r d h σ i.succ = (pDj r d σ i : ℝ) / (2 : ℝ) ^ pI r d := by
  unfold calD; rw [Fin.cons_succ]

theorem halfSplit_ge (r : ℕ) (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x / (2 * (r : ℝ)) ≤ (halfSplit r x m : ℝ) + 1 := by
  unfold halfSplit
  split_ifs with hm
  · have h1 : x / 2 < (⌊x / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : x / (2 * (r : ℝ)) ≤ x / 2 := by
      apply div_le_div_of_nonneg_left hx (by norm_num)
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    linarith
  · have h1 : x / (2 * (r : ℝ)) < (⌊x / (2 * (r : ℝ))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

theorem choose_ge (N k : ℕ) :
    ((N + 1 : ℝ) ^ k) ≤ ((N + k).choose k : ℝ) * (k.factorial : ℝ) := by
  have hnat : (N + 1) ^ k ≤ (N + k).choose k * k.factorial := by
    rw [Nat.mul_comm ((N + k).choose k) k.factorial,
      ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (N + 1) ^ k = ∏ i ∈ Finset.range k, (N + 1) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (N + k - i) := by
          apply Finset.prod_le_prod'
          intro i hi
          simp only [Finset.mem_range] at hi
          omega
  calc ((N + 1 : ℝ) ^ k) = ((N + 1) ^ k : ℕ) := by push_cast; ring
    _ ≤ ((N + k).choose k * k.factorial : ℕ) := by exact_mod_cast hnat
    _ = ((N + k).choose k : ℝ) * (k.factorial : ℝ) := by push_cast; ring

theorem pI_lower (r d : ℕ) : 50 * rdnL r d - 1 ≤ (pI r d : ℝ) := by
  have h := Nat.lt_floor_add_one (50 * rdnL r d)
  rw [pI_eq]
  push_cast
  linarith

theorem pI_upper {r d : ℕ} (h : 0 ≤ rdnL r d) : (pI r d : ℝ) ≤ 50 * rdnL r d := by
  rw [pI_eq]
  exact Nat.floor_le (mul_nonneg (by norm_num) h)

theorem rdnU_four_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : 4 ≤ rdnU r d := by
  unfold rdnU
  have h1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem rdnU_gt0 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : 0 < rdnU r d :=
  lt_of_lt_of_le (by norm_num) (rdnU_four_le hr hd)

theorem rdnU_ge1 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : 1 ≤ rdnU r d :=
  le_trans (by norm_num) (rdnU_four_le hr hd)

theorem rdnL_nonneg {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : 0 ≤ rdnL r d := by
  unfold rdnL
  exact Real.log_nonneg (rdnU_ge1 hr hd)

theorem rdnL_ge_one {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : 1 ≤ rdnL r d := by
  unfold rdnL
  rw [Real.le_log_iff_exp_le (rdnU_gt0 hr hd)]
  exact le_trans Real.exp_one_lt_three.le (le_trans (by norm_num) (rdnU_four_le hr hd))

/-- `2 ^ pI r d ≥ u ^ (50 log 2) / 2`. -/
theorem two_pow_pI_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    rdnU r d ^ (50 * Real.log 2) / 2 ≤ (2 : ℝ) ^ pI r d := by
  have hu : 0 < rdnU r d := rdnU_gt0 hr hd
  have h1 : 50 * rdnL r d - 1 ≤ (pI r d : ℝ) := pI_lower r d
  have h2 : (2 : ℝ) ^ (50 * rdnL r d - 1) ≤ (2 : ℝ) ^ ((pI r d : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast] at h2
  have h3 : (2 : ℝ) ^ (50 * rdnL r d) = rdnU r d ^ (50 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hu]
    unfold rdnL
    congr 1
    ring
  have h4 : (2 : ℝ) ^ (50 * rdnL r d - 1) = (2 : ℝ) ^ (50 * rdnL r d) / 2 := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [h4, h3] at h2
  linarith

/-! ## The two elementary power bounds for `ξ = pxi r` -/

private theorem bwLocal878_pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h : (0.536 : ℝ) / (r : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hp : pxi r = 1 - (0.536 : ℝ) / (r : ℝ) := rfl
  rw [hp]; linarith

theorem pxi_lt_one {r : ℕ} (hr : 1 ≤ r) : pxi r < 1 := by
  have h : (0 : ℝ) < (0.536 : ℝ) / (r : ℝ) := by positivity
  have hp : pxi r = 1 - (0.536 : ℝ) / (r : ℝ) := rfl
  rw [hp]; linarith

theorem pxi_half_le {r : ℕ} (hr : 2 ≤ r) : 1 / 2 ≤ pxi r := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h : (0.536 : ℝ) / (r : ℝ) ≤ 0.268 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hp : pxi r = 1 - (0.536 : ℝ) / (r : ℝ) := rfl
  rw [hp]; linarith

theorem log_pxi_le {r : ℕ} (hr : 2 ≤ r) : Real.log (pxi r) ≤ -((0.536 : ℝ) / (r : ℝ)) := by
  have hp : 0 < pxi r := bwLocal878_pxi_pos hr
  have h1 : Real.log (pxi r) ≤ pxi r - 1 := Real.log_le_sub_one_of_pos hp
  have hp' : pxi r = 1 - (0.536 : ℝ) / (r : ℝ) := rfl
  rw [hp'] at h1 ⊢
  linarith

theorem log_pxi_ge {r : ℕ} (hr : 2 ≤ r) :
    -((0.536 : ℝ) / ((r : ℝ) - 0.536)) ≤ Real.log (pxi r) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hx : (0.536 : ℝ) / (r : ℝ) < 1 := by rw [div_lt_one hrpos]; linarith
  have hpos : 0 < 1 - (0.536 : ℝ) / (r : ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have h2 : (1 - (0.536 : ℝ) / (r : ℝ))⁻¹ - 1 = (0.536 : ℝ) / ((r : ℝ) - 0.536) := by
    have hA : (1 - (0.536 : ℝ) / (r : ℝ)) ≠ 0 := ne_of_gt hpos
    have hB : ((r : ℝ) - 0.536) ≠ 0 := by linarith
    have hC : (r : ℝ) ≠ 0 := ne_of_gt hrpos
    field_simp
    ring
  rw [h2] at h
  have hp : pxi r = 1 - (0.536 : ℝ) / (r : ℝ) := rfl
  rw [hp]
  linarith

theorem rdnCap_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ rdnCap r := by
  unfold rdnCap
  apply div_nonneg (by positivity)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  linarith

theorem rdnCap_eq (r : ℕ) : rdnCap r = 50 * ((0.536 : ℝ) * r / ((r:ℝ) - 0.536)) := by
  unfold rdnCap; ring

theorem capR_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ (0.536 : ℝ) * r / ((r:ℝ) - 0.536) := by
  apply div_nonneg (by positivity)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  linarith

/-- `ξ^{-(r I)} ≥ u^{26.8}/2`, where `I = pI r d`. -/
theorem pxi_zpow_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    rdnPC r d / 2 ≤ pxi r ^ (-((r * pI r d : ℕ) : ℤ)) := by
  have hu : 0 < rdnU r d := rdnU_gt0 hr hd
  have hp : 0 < pxi r := bwLocal878_pxi_pos hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hI : 50 * rdnL r d - 1 ≤ (pI r d : ℝ) := pI_lower r d
  have hlogr : (r : ℝ) * Real.log (pxi r) ≤ -0.536 := by
    have h1 : Real.log (pxi r) ≤ -((0.536 : ℝ) / (r:ℝ)) := log_pxi_le hr
    have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
    rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hrpos)] at h2
    linarith
  have hlog : ((r * pI r d : ℕ) : ℝ) * Real.log (pxi r) ≤ -26.8 * rdnL r d + 0.536 := by
    have h4 : ((r * pI r d : ℕ) : ℝ) * Real.log (pxi r)
        = (pI r d : ℝ) * ((r:ℝ) * Real.log (pxi r)) := by push_cast; ring
    rw [h4]
    have h5 : (pI r d : ℝ) * ((r:ℝ) * Real.log (pxi r)) ≤ (pI r d : ℝ) * (-0.536) :=
      mul_le_mul_of_nonneg_left hlogr (by positivity)
    have h6 : (pI r d : ℝ) * (-0.536) ≤ -26.8 * rdnL r d + 0.536 := by nlinarith [hI]
    linarith
  have hpc_eq : Real.exp (26.8 * rdnL r d) = rdnPC r d := by
    rw [rdnPC, Real.rpow_def_of_pos hu]
    unfold rdnL
    congr 1
    ring
  have hξ : pxi r ^ (r * pI r d) ≤ 2 * (rdnPC r d)⁻¹ := by
    have hξeq : pxi r ^ (r * pI r d)
        = Real.exp (Real.log (pxi r) * ((r * pI r d : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (pxi r) (r * pI r d), Real.rpow_def_of_pos hp]
    rw [hξeq]
    have hexp : Real.exp (-26.8 * rdnL r d + 0.536) ≤ 2 * (rdnPC r d)⁻¹ := by
      have h1 : Real.exp (-26.8 * rdnL r d + 0.536)
          = Real.exp 0.536 * (rdnPC r d)⁻¹ := by
        rw [Real.exp_add, show -26.8 * rdnL r d = -(26.8 * rdnL r d) by ring,
          Real.exp_neg, hpc_eq]
        ring
      rw [h1]
      have he : Real.exp 0.536 ≤ 2 :=
        (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
          (by have := Real.log_two_gt_d9; linarith)
      have hpc : 0 < (rdnPC r d)⁻¹ := inv_pos.mpr (by rw [rdnPC]; positivity)
      nlinarith [mul_le_mul_of_nonneg_right he hpc.le]
    have hle : Real.exp (Real.log (pxi r) * ((r * pI r d : ℕ) : ℝ))
        ≤ Real.exp (-26.8 * rdnL r d + 0.536) := by
      apply Real.exp_le_exp.mpr
      rw [mul_comm]
      exact hlog
    exact le_trans hle hexp
  rw [zpow_neg, zpow_natCast]
  have hA : 0 < 2 * (rdnPC r d)⁻¹ := by
    have : 0 < (rdnPC r d)⁻¹ := inv_pos.mpr (by rw [rdnPC]; positivity)
    linarith
  have hB : 0 < pxi r ^ (r * pI r d) := pow_pos hp _
  have h3 := (inv_le_inv₀ hA hB).mpr hξ
  rw [show (2 * (rdnPC r d)⁻¹)⁻¹ = rdnPC r d / 2 by field_simp] at h3
  exact h3

/-- `ξ^{r I} ≥ u^{-(50 cap)}`, where `I = pI r d`. -/
theorem pxi_pow_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (rdnPowD r d)⁻¹ ≤ pxi r ^ (r * pI r d) := by
  have hu : 0 < rdnU r d := rdnU_gt0 hr hd
  have hp : 0 < pxi r := bwLocal878_pxi_pos hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hL : 0 ≤ rdnL r d := rdnL_nonneg hr hd
  have hIu : (pI r d : ℝ) ≤ 50 * rdnL r d := pI_upper hL
  have hc : 0 ≤ (0.536 : ℝ) * r / ((r:ℝ) - 0.536) := capR_nonneg hr
  have hlogr : -((0.536 : ℝ) * r / ((r:ℝ) - 0.536)) ≤ (r : ℝ) * Real.log (pxi r) := by
    have h1 : -((0.536 : ℝ) / ((r:ℝ) - 0.536)) ≤ Real.log (pxi r) := log_pxi_ge hr
    have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
    have h3 : (r:ℝ) * -((0.536:ℝ) / ((r:ℝ)-0.536))
        = -((0.536:ℝ)*r/((r:ℝ)-0.536)) := by field_simp
    linarith [h2, h3]
  have hlog : -(rdnCap r * rdnL r d) ≤ Real.log (pxi r) * ((r * pI r d : ℕ) : ℝ) := by
    have h4 : Real.log (pxi r) * ((r * pI r d : ℕ) : ℝ)
        = (pI r d : ℝ) * ((r:ℝ) * Real.log (pxi r)) := by push_cast; ring
    rw [h4]
    have h5 : (pI r d : ℝ) * (-((0.536:ℝ)*r/((r:ℝ)-0.536)))
        ≤ (pI r d : ℝ) * ((r:ℝ) * Real.log (pxi r)) :=
      mul_le_mul_of_nonneg_left hlogr (by positivity)
    have h6 : (50 * rdnL r d) * (-((0.536:ℝ)*r/((r:ℝ)-0.536)))
        ≤ (pI r d : ℝ) * (-((0.536:ℝ)*r/((r:ℝ)-0.536))) :=
      mul_le_mul_of_nonpos_right hIu (by linarith)
    have h7 : (50 * rdnL r d) * (-((0.536:ℝ)*r/((r:ℝ)-0.536)))
        = -(rdnCap r * rdnL r d) := by rw [rdnCap_eq]; ring
    linarith [h5, h6, h7]
  have hbase : (rdnPowD r d)⁻¹ = Real.exp (-(rdnCap r * rdnL r d)) := by
    rw [rdnPowD, ← Real.rpow_neg hu.le, Real.rpow_def_of_pos hu]
    unfold rdnL
    congr 1
    ring
  have hξeq : pxi r ^ (r * pI r d)
      = Real.exp (Real.log (pxi r) * ((r * pI r d : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (pxi r) (r * pI r d), Real.rpow_def_of_pos hp]
  rw [hbase, hξeq]
  exact Real.exp_le_exp.mpr hlog

/-! ## Main bounds -/

theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans hfa (h a (Finset.mem_insert_self a s))
      have hf' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h' : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ihg : 0 ≤ ∏ i ∈ s, g i := le_trans (Finset.prod_nonneg hf') (ih hf' h')
      exact mul_le_mul (h a (Finset.mem_insert_self a s)) (ih hf' h')
        (Finset.prod_nonneg hf') hga

private theorem bwLocal878_pD_nonneg {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 0 ≤ σ j) : 0 ≤ pD r d σ := by
  have hL : 0 ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := rdnL_nonneg hr hd
  have hPi : 0 ≤ ∏ j, σ j := by
    apply Finset.prod_nonneg
    intro j _
    exact hσ j
  have h2 : (0:ℝ) ≤ (r:ℝ)^r := by positivity
  have h3 : (0:ℝ) ≤ ((32:ℝ)*(d:ℝ))^(r+1) := by positivity
  rw [pD]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) h3) hL) hPi

private theorem bwLocal878_pDj_le {r d : ℕ} (σ : Fin r → ℝ) (i : Fin r) (hQ : 0 ≤ pD r d σ) (hσi : 0 < σ i) :
    (pDj r d σ i : ℝ) ≤ pD r d σ / ((r:ℝ)*(d:ℝ)*σ i) := by
  rw [pDj_eq]
  exact Nat.floor_le (div_nonneg hQ (by positivity))

/-- `∏_{i ∈ J} σ i · calD r d h σ i.succ ≤ (γ · pD r d σ)^{J.card}`. -/
theorem prod_le {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 0 < σ j) (J : Finset (Fin r)) :
    ∏ i ∈ J, (σ i * calD r d h σ i.succ) ≤ (rdnGam r d * pD r d σ) ^ J.card := by
  have hu : 0 < rdnU r d := rdnU_gt0 hr hd
  have hpB : 0 < rdnU r d ^ (50 * Real.log 2) := Real.rpow_pos_of_pos hu _
  have h2I : rdnU r d ^ (50 * Real.log 2) / 2 ≤ (2:ℝ)^pI r d := two_pow_pI_ge hr hd
  have h2Ipos : 0 < (2:ℝ)^pI r d := by positivity
  have hinv : (1:ℝ)/(2:ℝ)^pI r d ≤ 2/rdnU r d^(50*Real.log 2) := by
    have hcross : rdnU r d^(50*Real.log 2) ≤ 2 * (2:ℝ)^pI r d := by linarith
    have hpos2 : 0 < (2:ℝ)^pI r d * rdnU r d^(50*Real.log 2) := mul_pos h2Ipos hpB
    calc (1:ℝ)/(2:ℝ)^pI r d
        = rdnU r d^(50*Real.log 2) / ((2:ℝ)^pI r d * rdnU r d^(50*Real.log 2)) := by
          field_simp
      _ ≤ (2 * (2:ℝ)^pI r d) / ((2:ℝ)^pI r d * rdnU r d^(50*Real.log 2)) :=
          div_le_div_of_nonneg_right hcross hpos2.le
      _ = 2/rdnU r d^(50*Real.log 2) := by field_simp
  have hQ0 : 0 ≤ pD r d σ := bwLocal878_pD_nonneg hr hd σ (fun j => (hσ j).le)
  have hterm : ∀ i ∈ J, σ i * calD r d h σ i.succ ≤ rdnGam r d * pD r d σ := by
    intro i _
    have hσi : 0 < σ i := hσ i
    have hDj : (pDj r d σ i : ℝ) ≤ pD r d σ / ((r:ℝ)*(d:ℝ)*σ i) :=
      bwLocal878_pDj_le σ i hQ0 hσi
    have hratio : 0 ≤ pD r d σ / ((r:ℝ)*(d:ℝ)*σ i) := div_nonneg hQ0 (by positivity)
    have hmul := mul_le_mul hDj hinv (le_of_lt (by positivity : (0:ℝ) < (1:ℝ)/(2:ℝ)^pI r d)) hratio
    have hmul' : (pDj r d σ i : ℝ) * ((1:ℝ)/(2:ℝ)^pI r d)
        ≤ (pD r d σ / ((r:ℝ)*(d:ℝ)*σ i)) * (2/rdnU r d^(50*Real.log 2)) := hmul
    have h1 : (pDj r d σ i : ℝ)/(2:ℝ)^pI r d
        ≤ (pD r d σ / ((r:ℝ)*(d:ℝ)*σ i)) * (2/rdnU r d^(50*Real.log 2)) := by
      simpa [div_eq_mul_inv] using hmul'
    have h2 : σ i * ((pD r d σ / ((r:ℝ)*(d:ℝ)*σ i)) * (2/rdnU r d^(50*Real.log 2)))
        = rdnGam r d * pD r d σ := by
      rw [rdnGam, show rdnU r d = 2*(r:ℝ)*(d:ℝ) from rfl]
      have hrne : (r:ℝ) ≠ 0 := by positivity
      have hdne : (d:ℝ) ≠ 0 := by positivity
      have hsne : σ i ≠ 0 := ne_of_gt hσi
      have hBne : rdnU r d ^ (50*Real.log 2) ≠ 0 := ne_of_gt hpB
      field_simp
      ring
    rw [bwLocal878_calD_succ]
    calc σ i * ((pDj r d σ i : ℝ)/(2:ℝ)^pI r d)
        ≤ σ i * ((pD r d σ / ((r:ℝ)*(d:ℝ)*σ i)) * (2/rdnU r d^(50*Real.log 2))) :=
          mul_le_mul_of_nonneg_left h1 hσi.le
      _ = rdnGam r d * pD r d σ := h2
  have hcalDnn : ∀ i : Fin r, 0 ≤ calD r d h σ i.succ := by
    intro i; rw [bwLocal878_calD_succ]; positivity
  calc ∏ i ∈ J, (σ i * calD r d h σ i.succ)
      ≤ ∏ _i ∈ J, (rdnGam r d * pD r d σ) :=
        prod_le_prod_nonneg J (fun i _ => mul_nonneg (hσ i).le (hcalDnn i)) hterm
    _ = (rdnGam r d * pD r d σ) ^ J.card := by rw [Finset.prod_const]


theorem rdnDel_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : 0 < rdnDel r d := by
  rw [rdnDel]
  apply div_pos (by norm_num)
  have : 0 < rdnPowD r d := by
    rw [rdnPowD]; exact Real.rpow_pos_of_pos (rdnU_gt0 hr hd) _
  linarith

/-- `calD r d h σ 0 ≤ 2 h r^{r+1} (32d)^{r+1} ∏σ`. -/
private theorem bwLocal878_pD0_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hPi : 0 ≤ ∏ j, σ j)
    (hone : 1 ≤ (r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j) :
    (pD0 r d σ : ℝ) + 1 ≤ 2 * (r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j := by
  have hL : 0 < rdnL r d := lt_of_lt_of_le (by norm_num) (rdnL_ge_one hr hd)
  have hC : 0 ≤ rdnC r d := by
    have := rdnL_nonneg hr hd
    rw [rdnC]; positivity
  have hQn : 0 ≤ pD r d σ := by rw [pD_eq_rdnC]; exact mul_nonneg hC hPi
  have h1 : (pD0 r d σ : ℝ) ≤ (r:ℝ)*pD r d σ/(2*rdnL r d) := by
    rw [pD0_eq]
    apply Nat.floor_le
    exact div_nonneg (mul_nonneg (by positivity) hQn) (by positivity)
  have h2 : (r:ℝ)*pD r d σ/(2*rdnL r d)
      = (r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j := by
    rw [pD_eq_rdnC, rdnC]
    have hLne : rdnL r d ≠ 0 := ne_of_gt hL
    field_simp
    rw [pow_succ]
    ring
  linarith

/-- `8 d h u^{26.8} ≤ halfSplit r (calS r d h) m + 1`. -/
theorem calS_lower {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (m : ℕ) :
    8 * (d:ℝ) * (h:ℝ) * rdnPC r d ≤ (halfSplit r (calS r d h) m : ℝ) + 1 := by
  have hr1 : 1 ≤ r := by omega
  have hp : 0 < pxi r := bwLocal878_pxi_pos hr
  have hz : rdnPC r d / 2 ≤ pxi r ^ (-((r * pI r d : ℕ) : ℤ)) := pxi_zpow_ge hr hd
  have hcs : 0 ≤ calS r d h := by rw [calS]; positivity
  have hS := halfSplit_ge r hr1 hcs m
  have heq : calS r d h / (2*(r:ℝ))
      = pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (16 * (d:ℝ) * (h:ℝ)) := by
    rw [calS, pS_cast]; field_simp
  have h16 : (0:ℝ) ≤ 16*(d:ℝ)*(h:ℝ) := by positivity
  have h2 : 8*(d:ℝ)*(h:ℝ)*rdnPC r d ≤ calS r d h/(2*(r:ℝ)) := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hz h16]
  linarith

/-- `δ · pD r d σ ≤ halfSplit r (calT r d σ) m + 1`. -/
theorem calT_lower {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ) (m : ℕ)
    (hQ : 2 ≤ 11.75 * (r:ℝ) * pD r d σ) (hQnn : 0 ≤ pD r d σ) :
    rdnDel r d * pD r d σ ≤ (halfSplit r (calT r d σ) m : ℝ) + 1 := by
  have hr1 : 1 ≤ r := by omega
  have hp : 0 < pxi r := bwLocal878_pxi_pos hr
  have hct : 0 ≤ calT r d σ := by rw [calT]; positivity
  have hS := halfSplit_ge r hr1 hct m
  have h1 : (11.75:ℝ)*(r:ℝ)*pD r d σ - 1 ≤ (pT r d σ : ℝ) := by
    have := Nat.lt_floor_add_one ((11.75:ℝ)*(r:ℝ)*pD r d σ)
    rw [pT_eq]
    push_cast
    linarith
  have hT : (11.75:ℝ)*(r:ℝ)*pD r d σ/2 ≤ (pT r d σ : ℝ) := by linarith
  have hpxi : (1/2) * (rdnPowD r d)⁻¹ ≤ pxi r * pxi r ^ (r * pI r d) := by
    have h1 : (1/2:ℝ) ≤ pxi r := pxi_half_le hr
    have h2 : (rdnPowD r d)⁻¹ ≤ pxi r ^ (r * pI r d) := pxi_pow_ge hr hd
    have h3 : (0:ℝ) ≤ (rdnPowD r d)⁻¹ := by
      rw [rdnPowD]
      exact inv_nonneg.mpr (Real.rpow_pos_of_pos (rdnU_gt0 hr hd) _).le
    nlinarith [mul_le_mul h1 h2 h3 hp.le]
  have hle : (1/2) * (rdnPowD r d)⁻¹ * ((11.75:ℝ)*(r:ℝ)*pD r d σ/2) ≤ calT r d σ := by
    have h5 : (1/2) * (rdnPowD r d)⁻¹ * ((11.75:ℝ)*(r:ℝ)*pD r d σ/2)
        ≤ pxi r * pxi r ^ (r*pI r d) * ((11.75:ℝ)*(r:ℝ)*pD r d σ/2) :=
      mul_le_mul_of_nonneg_right hpxi (by positivity)
    have h6 : pxi r * pxi r ^ (r*pI r d) * ((11.75:ℝ)*(r:ℝ)*pD r d σ/2) ≤ calT r d σ := by
      rw [calT]
      exact mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hkey : rdnDel r d * pD r d σ
      = (1/2) * (rdnPowD r d)⁻¹ * ((11.75:ℝ)*(r:ℝ)*pD r d σ/2) / (2*(r:ℝ)) := by
    rw [rdnDel]; field_simp; ring
  have hdiv : (1/2) * (rdnPowD r d)⁻¹ * ((11.75:ℝ)*(r:ℝ)*pD r d σ/2)/(2*(r:ℝ))
      ≤ calT r d σ/(2*(r:ℝ)) := div_le_div_of_nonneg_right hle (by positivity)
  linarith

/-- `(N+k).choose k ≥ (δ pD)^k / k!`. -/
theorem binom_bound {r d : ℕ} (σ : Fin r → ℝ) (m k : ℕ) (hQnn : 0 ≤ pD r d σ)
    (hδ : 0 ≤ rdnDel r d)
    (hT : rdnDel r d * pD r d σ ≤ (halfSplit r (calT r d σ) m : ℝ) + 1) :
    (rdnDel r d * pD r d σ)^k / (k.factorial : ℝ)
      ≤ ((halfSplit r (calT r d σ) m + k).choose k : ℝ) := by
  have h1 : ((halfSplit r (calT r d σ) m : ℝ) + 1)^k
      ≤ ((halfSplit r (calT r d σ) m + k).choose k : ℝ) * (k.factorial : ℝ) := by
    simpa using (choose_ge (halfSplit r (calT r d σ) m) k)
  have hδQ : 0 ≤ rdnDel r d * pD r d σ := mul_nonneg hδ hQnn
  have h2 : (rdnDel r d * pD r d σ)^k
      ≤ ((halfSplit r (calT r d σ) m : ℝ) + 1)^k := pow_le_pow_left₀ hδQ hT k
  have hkf : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc (rdnDel r d * pD r d σ)^k / (k.factorial : ℝ)
      ≤ ((halfSplit r (calT r d σ) m : ℝ) + 1)^k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right h2 hkf.le
    _ ≤ ((halfSplit r (calT r d σ) m + k).choose k : ℝ) := by
        rw [div_le_iff₀ hkf]
        linarith

/-- `Work.BW.rdnNumA`, proved here. -/
theorem numA {r ρ : ℕ} (hr : 2 ≤ r) (hρ1 : 1 ≤ ρ) (hρr : ρ < r) (d : ℕ) (hd : 1 ≤ d)
    (h : ℕ) (hh : 1 ≤ h) :
    constA r ρ * (rdnGam r d) ^ ρ * rdnC r d * ((ρ - 1).factorial : ℝ) ≤
      (64 * (r : ℝ) * (d : ℝ)) ^ (r - ρ) * 8 * (d : ℝ) * (h : ℝ) * rdnPC r d *
        (rdnDel r d) ^ (ρ - 1) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hh1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith
  have hd0 : (0:ℝ) < (d:ℝ) := by linarith
  have hρ0 : (0:ℝ) < (ρ:ℝ) := by exact_mod_cast hρ1
  have hρle : ρ ≤ r := le_of_lt hρr
  have hρle' : (ρ:ℝ) ≤ (r:ℝ) := by exact_mod_cast hρle
  have hu : 0 < rdnU r d := rdnU_gt0 hr hd
  have hu1 : (1:ℝ) ≤ rdnU r d := rdnU_ge1 hr hd
  have hlog2 : (34.65:ℝ) ≤ 50 * Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set E : ℝ := 26.8 + (ρ:ℝ)*(1+50*Real.log 2) - rdnCap r*((ρ:ℝ)-1) with hEdef
  have hE1 : (39.2:ℝ) + 8.85*(ρ:ℝ) ≤ E := by
    have hcap : rdnCap r * ((ρ:ℝ) - 1) ≤ 26.8 * ((ρ:ℝ) - 1) + 14.37 := by
      have hden : (0:ℝ) < (r:ℝ) - 0.536 := by linarith
      have hfr : ((ρ:ℝ)-1) / ((r:ℝ)-0.536) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have hid : 26.8*(r:ℝ)/((r:ℝ)-0.536) * ((ρ:ℝ)-1)
          = 26.8*((ρ:ℝ)-1) + 26.8*0.536*(((ρ:ℝ)-1)/((r:ℝ)-0.536)) := by
        field_simp; ring
      rw [rdnCap, hid]
      have h2 : 26.8*0.536*(((ρ:ℝ)-1)/((r:ℝ)-0.536)) ≤ 26.8*0.536 :=
        mul_le_of_le_one_right (by norm_num) hfr
      nlinarith [h2]
    have h3 : (ρ:ℝ)*(1+34.65) ≤ (ρ:ℝ)*(1+50*Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hlog2]) (le_of_lt hρ0)
    rw [hEdef]
    nlinarith [hcap, h3]
  have hcond_a : 2*(ρ:ℝ) + 5*(r:ℝ) + 7 ≤ 6*((r:ℝ)-(ρ:ℝ)) + 3 + E := by
    rw [hEdef]; linarith [hE1]
  have hcond_b : (r:ℝ) + 6*(ρ:ℝ) + 1 ≤ ((r:ℝ) - (ρ:ℝ)) + E := by
    rw [hEdef]; linarith [hE1]
  have hcond_c : (r:ℝ) + 2 ≤ ((r:ℝ) - (ρ:ℝ)) + E := by
    rw [hEdef]; linarith [hE1]
  have hγ : ((ρ:ℝ)*(1+50*Real.log 2)) = (ρ:ℝ) + (50*Real.log 2)*(ρ:ℝ) := by ring
  have hKL : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * (rdnGam r d)^ρ = (4:ℝ)^ρ := by
    have h1 : (rdnGam r d)^ρ = (4:ℝ)^ρ / ((rdnU r d)^ρ * ((rdnU r d)^(50*Real.log 2))^ρ) := by
      rw [rdnGam, div_pow, mul_pow]
    rw [h1]
    have h2 : ((rdnU r d)^(50*Real.log 2))^ρ = (rdnU r d)^((50*Real.log 2)*(ρ:ℝ)) := by
      rw [← Real.rpow_natCast ((rdnU r d)^(50*Real.log 2)) ρ, ← Real.rpow_mul hu.le]
    rw [h2]
    have h3 : (rdnU r d)^ρ * (rdnU r d)^((50*Real.log 2)*(ρ:ℝ))
        = (rdnU r d)^((ρ:ℝ) + (50*Real.log 2)*(ρ:ℝ)) := by
      rw [← Real.rpow_natCast (rdnU r d) ρ, ← Real.rpow_add hu]
    rw [h3, ← hγ]
    rw [div_eq_mul_inv]
    rw [show (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * ((4:ℝ)^ρ * ((rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)))⁻¹)
        = (4:ℝ)^ρ * ((rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * ((rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)))⁻¹) by ring,
      mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hu _)), mul_one]
  have hKR : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * rdnPC r d * (rdnDel r d)^(ρ-1)
      = (11.75/8)^(ρ-1) * (rdnU r d)^E := by
    have hpow : (rdnDel r d)^(ρ-1)
        = (11.75/8)^(ρ-1) * (rdnU r d)^(-(rdnCap r*((ρ:ℝ)-1))) := by
      have hpowD : ((rdnU r d)^(rdnCap r))^(ρ-1) = (rdnU r d)^(rdnCap r*((ρ:ℝ)-1)) := by
        rw [← Real.rpow_natCast ((rdnU r d)^(rdnCap r)) (ρ-1), ← Real.rpow_mul hu.le]
        congr 1
        have : ((ρ-1:ℕ):ℝ) = (ρ:ℝ)-1 := by rw [Nat.cast_sub hρ1]; norm_num
        rw [this]
      have h1 : (11.75 / (8 * (rdnU r d)^(rdnCap r)))^(ρ-1)
          = (11.75/8)^(ρ-1) * (((rdnU r d)^(rdnCap r))^(ρ-1))⁻¹ := by
        have hne : ((rdnU r d)^(rdnCap r)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu _)
        rw [show (11.75:ℝ) / (8 * (rdnU r d)^(rdnCap r))
            = (11.75/8) * ((rdnU r d)^(rdnCap r))⁻¹ by field_simp]
        rw [mul_pow, inv_pow]
      rw [rdnDel, rdnPowD, h1, hpowD, ← Real.rpow_neg hu.le]
    rw [hpow]
    have hexp : ((ρ:ℝ)*(1+50*Real.log 2)) + 26.8 + (-(rdnCap r*((ρ:ℝ)-1))) = E := by
      rw [hEdef, hγ]; ring
    have hcomb : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * (rdnU r d)^(26.8:ℝ) *
          ((rdnU r d)^(-(rdnCap r*((ρ:ℝ)-1))))
        = (rdnU r d)^E := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu, hexp]
    have hQ : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * rdnPC r d * ((11.75/8)^(ρ-1) * (rdnU r d)^(-(rdnCap r*((ρ:ℝ)-1))))
        = (11.75/8)^(ρ-1) * ((rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) * (rdnU r d)^(26.8:ℝ) * (rdnU r d)^(-(rdnCap r*((ρ:ℝ)-1)))) := by
      rw [rdnPC]; ring
    rw [hQ, hcomb]
  have hCnn : (0:ℝ) ≤ rdnC r d := by
    have := rdnL_nonneg hr hd; rw [rdnC]; positivity
  have hXnn : (0:ℝ) ≤ 2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d) := by positivity
  have hR2 : (0:ℝ) ≤ (ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ) := by positivity
  have hRAn : (0:ℝ) ≤ ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (2:ℝ)^(2*ρ) *
        (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) hXnn
  have hlog_le : Real.log (rdnU r d) ≤ rdnU r d := by
    have := Real.log_le_sub_one_of_pos hu; linarith
  have hfact : ((ρ-1).factorial : ℝ) ≤ (ρ:ℝ)^ρ := by
    have h1 : ((ρ-1).factorial : ℝ) ≤ (ρ.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : ρ - 1 ≤ ρ)
    have h2 : (ρ.factorial : ℝ) ≤ (ρ:ℝ)^ρ := by exact_mod_cast (Nat.factorial_le_pow ρ)
    linarith [h1, h2]
  have hconstA : constA r ρ ≤ (ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ) := by
    have h1 : (2:ℝ)^(1-(ρ:ℤ)) ≤ 1 := by
      have h2 : (2:ℝ)^(1-(ρ:ℤ)) = 2 / (2:ℝ)^ρ := by
        rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast]
      rw [h2, div_le_one (by positivity)]
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hρ1
    have h2 : ((ρ.factorial:ℝ))^2 ≤ (ρ:ℝ)^(2*ρ) := by
      have hf : (ρ.factorial:ℝ) ≤ (ρ:ℝ)^ρ := by exact_mod_cast (Nat.factorial_le_pow ρ)
      calc ((ρ.factorial:ℝ))^2 ≤ ((ρ:ℝ)^ρ)^2 := pow_le_pow_left₀ (by positivity) hf 2
        _ = (ρ:ℝ)^(2*ρ) := by ring_nf
    have hdesc : ((r+1).descFactorial ρ : ℝ) ≤ (r:ℝ)^(2*ρ) := by
      have hd1' : ((r+1).descFactorial ρ : ℝ) ≤ ((r:ℝ)+1)^ρ := by
        have := Nat.descFactorial_le_pow (r+1) ρ
        push_cast
        exact_mod_cast this
      have hd2 : ((r:ℝ)+1)^ρ ≤ ((2:ℝ)*(r:ℝ))^ρ :=
        pow_le_pow_left₀ (by linarith) (by linarith) ρ
      have hd3 : ((2:ℝ)*(r:ℝ))^ρ = (2:ℝ)^ρ*(r:ℝ)^ρ := mul_pow _ _ _
      have hd4 : (2:ℝ)^ρ ≤ (r:ℝ)^ρ := pow_le_pow_left₀ (by norm_num) hr2 ρ
      have hd5 : (2:ℝ)^ρ*(r:ℝ)^ρ ≤ (r:ℝ)^ρ*(r:ℝ)^ρ :=
        mul_le_mul_of_nonneg_right hd4 (by positivity)
      have hd6 : (r:ℝ)^ρ*(r:ℝ)^ρ = (r:ℝ)^(2*ρ) := by ring_nf
      linarith [hd1', hd2, hd3, hd4, hd5, hd6]
    rw [constA]
    calc (2:ℝ)^(1-(ρ:ℤ)) * ((ρ.factorial:ℝ))^2 * (r:ℝ)^ρ * ((r+1).descFactorial ρ : ℝ)
        ≤ ((1:ℝ) * (ρ:ℝ)^(2*ρ)) * (r:ℝ)^ρ * (r:ℝ)^(2*ρ) :=
          mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num))
            (le_refl _) (by positivity) (by positivity)) hdesc (by positivity) (by positivity)
      _ = (ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ) := by rw [one_mul]; ring_nf
  have hCbound : rdnC r d ≤ 2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d) := by
    rw [rdnC, rdnL]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hLHS1 : constA r ρ * (4:ℝ)^ρ * rdnC r d * ((ρ-1).factorial:ℝ)
      ≤ ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (4:ℝ)^ρ * rdnC r d * ((ρ-1).factorial:ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconstA (by positivity)) (by positivity))
      (by positivity)
  have hLHS2 : ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (4:ℝ)^ρ * rdnC r d * ((ρ-1).factorial:ℝ)
      ≤ ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (2:ℝ)^(2*ρ) *
          (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d)) * ((ρ-1).factorial:ℝ) := by
    have h4 : (4:ℝ)^ρ = (2:ℝ)^(2*ρ) := by rw [show (4:ℝ) = 2^2 by norm_num, pow_mul]
    have hmid : (4:ℝ)^ρ * rdnC r d ≤ (2:ℝ)^(2*ρ) * (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d)) := by
      rw [h4]
      exact mul_le_mul (le_refl _) hCbound (by positivity) (by positivity)
    have ht : ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * ((4:ℝ)^ρ * rdnC r d)
        ≤ ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * ((2:ℝ)^(2*ρ) * (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d))) :=
      mul_le_mul_of_nonneg_left hmid (by positivity : (0:ℝ) ≤ (ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ))
    have ht2 := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ ((ρ-1).factorial:ℝ))
    convert ht2 using 1 <;> first | rfl | ring
  have hLHS3 : ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (2:ℝ)^(2*ρ) *
          (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d)) * ((ρ-1).factorial:ℝ)
      ≤ ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (2:ℝ)^(2*ρ) *
          (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d)) * ((ρ:ℝ)^ρ) :=
    mul_le_mul_of_nonneg_left hfact hRAn
  have hLHS4 : ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (2:ℝ)^(2*ρ) *
          (2*(r:ℝ)^r * ((32:ℝ)*(d:ℝ))^(r+1) * (rdnU r d)) * ((ρ:ℝ)^ρ)
      ≤ 2^(2*ρ+5*r+7) * (r:ℝ)^(r+6*ρ+1) * (d:ℝ)^(r+2) := by
    have h32 : ((32:ℝ)*(d:ℝ))^(r+1) = (2:ℝ)^(5*(r+1)) * (d:ℝ)^(r+1) := by
      rw [show ((32:ℝ)*(d:ℝ)) = (2:ℝ)^5 * (d:ℝ) by ring, mul_pow, ← pow_mul]
    have hρ3 : (ρ:ℝ)^(3*ρ) ≤ (r:ℝ)^(3*ρ) := pow_le_pow_left₀ (by positivity) hρle' (3*ρ)
    rw [h32, show rdnU r d = 2*(r:ℝ)*(d:ℝ) from rfl]
    have hstep : ((ρ:ℝ)^(2*ρ) * (r:ℝ)^(3*ρ)) * (2:ℝ)^(2*ρ) *
          (2*(r:ℝ)^r * ((2:ℝ)^(5*(r+1)) * (d:ℝ)^(r+1)) * (2*(r:ℝ)*(d:ℝ))) * ((ρ:ℝ)^ρ)
        = (ρ:ℝ)^(3*ρ) * ((r:ℝ)^(3*ρ) * (r:ℝ)^r * (r:ℝ)) *
          ((2:ℝ)^(2*ρ) * 2 * (2:ℝ)^(5*(r+1)) * 2) * ((d:ℝ)^(r+1) * (d:ℝ)) := by ring_nf
    rw [hstep]
    have hstep2 : (ρ:ℝ)^(3*ρ) * ((r:ℝ)^(3*ρ) * (r:ℝ)^r * (r:ℝ)) *
          ((2:ℝ)^(2*ρ) * 2 * (2:ℝ)^(5*(r+1)) * 2) * ((d:ℝ)^(r+1) * (d:ℝ))
        ≤ (r:ℝ)^(3*ρ) * ((r:ℝ)^(3*ρ) * (r:ℝ)^r * (r:ℝ)) *
          ((2:ℝ)^(2*ρ) * 2 * (2:ℝ)^(5*(r+1)) * 2) * ((d:ℝ)^(r+1) * (d:ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hρ3 (by positivity : (0:ℝ) ≤
        ((r:ℝ)^(3*ρ) * (r:ℝ)^r * (r:ℝ)) * ((2:ℝ)^(2*ρ) * 2 * (2:ℝ)^(5*(r+1)) * 2) * ((d:ℝ)^(r+1) * (d:ℝ)))
      convert h using 1 <;> first | rfl | ring
    exact le_trans hstep2 (le_of_eq (by ring_nf))
  have hLHSb := hLHS1.trans (hLHS2.trans (hLHS3.trans hLHS4))
  have hMID : 2^(2*ρ+5*r+7) * (r:ℝ)^(r+6*ρ+1) * (d:ℝ)^(r+2)
      ≤ 2^(6*(r-ρ)+3) * (2:ℝ)^E * (r:ℝ)^(r-ρ+E) * (d:ℝ)^(r-ρ+E) := by
    have h1 : (2:ℝ)^(2*ρ+5*r+7) ≤ 2^(6*(r-ρ)+3) * (2:ℝ)^E := by
      rw [← Real.rpow_natCast (2:ℝ) (2*ρ+5*r+7), ← Real.rpow_natCast (2:ℝ) (6*(r-ρ)+3),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      push_cast [Nat.cast_sub hρle]
      linarith [hcond_a]
    have h2 : (r:ℝ)^(r+6*ρ+1) ≤ (r:ℝ)^(r-ρ+E) := by
      rw [← Real.rpow_natCast (r:ℝ) (r+6*ρ+1),
        show ((r:ℝ) - (ρ:ℝ) + E) = (((r-ρ:ℕ):ℝ) + E) by push_cast [Nat.cast_sub hρle]; ring]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ (r:ℝ))
      push_cast [Nat.cast_sub hρle]
      linarith [hcond_b]
    have h3 : (d:ℝ)^(r+2) ≤ (d:ℝ)^(r-ρ+E) := by
      rw [← Real.rpow_natCast (d:ℝ) (r+2),
        show ((r:ℝ) - (ρ:ℝ) + E) = (((r-ρ:ℕ):ℝ) + E) by push_cast [Nat.cast_sub hρle]; ring]
      apply Real.rpow_le_rpow_of_exponent_le hd1
      push_cast [Nat.cast_sub hρle]
      linarith [hcond_c]
    calc 2^(2*ρ+5*r+7) * (r:ℝ)^(r+6*ρ+1) * (d:ℝ)^(r+2)
        ≤ (2^(6*(r-ρ)+3) * (2:ℝ)^E) * (r:ℝ)^(r-ρ+E) * (d:ℝ)^(r-ρ+E) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
      _ = 2^(6*(r-ρ)+3) * (2:ℝ)^E * (r:ℝ)^(r-ρ+E) * (d:ℝ)^(r-ρ+E) := by ring
  have huE : (rdnU r d)^E = (2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E := by
    rw [rdnU, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have hRHSb : 2^(6*(r-ρ)+3) * (2:ℝ)^E * (r:ℝ)^(r-ρ+E) * (d:ℝ)^(r-ρ+E)
      ≤ (64*(r:ℝ)*(d:ℝ))^(r-ρ)*8*(d:ℝ)*(h:ℝ)*((11.75/8)^(ρ-1)*(rdnU r d)^E) := by
    have h64 : (64*(r:ℝ)*(d:ℝ))^(r-ρ)
        = (2:ℝ)^(6*(r-ρ)) * (r:ℝ)^(r-ρ) * (d:ℝ)^(r-ρ) := by
      rw [show ((64:ℝ)*(r:ℝ)*(d:ℝ)) = ((2:ℝ)^6) * (r:ℝ) * (d:ℝ) by ring,
        mul_pow, mul_pow, ← pow_mul]
    rw [huE, h64]
    have hfac : (1:ℝ) ≤ (d:ℝ)*(h:ℝ)*((11.75/8:ℝ)^(ρ-1)) := by
      have h118 : (1:ℝ) ≤ (11.75/8:ℝ)^(ρ-1) := one_le_pow₀ (by norm_num)
      have hdh : (1:ℝ) ≤ (d:ℝ)*(h:ℝ) := by
        have := mul_le_mul hd1 hh1 (by norm_num) (by norm_num)
        simpa using this
      calc (1:ℝ) = 1*1 := by ring
        _ ≤ (d:ℝ)*(h:ℝ)*((11.75/8:ℝ)^(ρ-1)) :=
            mul_le_mul hdh h118 (by norm_num) (by positivity)
    have hY0 : (0:ℝ) ≤ (2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E := by positivity
    have hone' : (1:ℝ) * ((2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E) ≤
        ((d:ℝ)*(h:ℝ)*((11.75/8:ℝ)^(ρ-1))) * ((2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E) :=
      mul_le_mul_of_nonneg_right hfac hY0
    have hfin : 8 * ((2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E)
        ≤ 8 * (((d:ℝ)*(h:ℝ)*((11.75/8:ℝ)^(ρ-1))) * ((2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E)) :=
      mul_le_mul_of_nonneg_left (by simpa using hone') (by norm_num)
    have heq1 : 2^(6*(r-ρ)+3) * (2:ℝ)^E * (r:ℝ)^(r-ρ+E) * (d:ℝ)^(r-ρ+E)
        = (2:ℝ)^(6*(r-ρ)) * (r:ℝ)^(r-ρ) * (d:ℝ)^(r-ρ) * (8 * ((2:ℝ)^E * (r:ℝ)^E * (d:ℝ)^E)) := by
      have hr1' : (r:ℝ)^(r-ρ+E) = (r:ℝ)^(r-ρ) * (r:ℝ)^E := by
        rw [← Real.rpow_natCast (r:ℝ) (r-ρ), ← Real.rpow_add (by positivity),
          show ((r:ℝ) - (ρ:ℝ) + E) = (((r-ρ:ℕ):ℝ) + E) by rw [Nat.cast_sub hρle]]
      have hr2' : (d:ℝ)^(r-ρ+E) = (d:ℝ)^(r-ρ) * (d:ℝ)^E := by
        rw [← Real.rpow_natCast (d:ℝ) (r-ρ), ← Real.rpow_add (by positivity),
          show ((r:ℝ) - (ρ:ℝ) + E) = (((r-ρ:ℕ):ℝ) + E) by rw [Nat.cast_sub hρle]]
      rw [hr1', hr2']
      rw [show (2:ℝ)^(6*(r-ρ)+3) = (2:ℝ)^(6*(r-ρ)) * 8 by rw [pow_add]; norm_num]
      ring
    rw [heq1]
    exact le_trans (mul_le_mul_of_nonneg_left hfin (by positivity)) (le_of_eq (by ring_nf))
  have hAB := hLHSb.trans (hMID.trans hRHSb)
  have h1 : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) *
        (constA r ρ * (rdnGam r d)^ρ * rdnC r d * ((ρ-1).factorial:ℝ))
      = constA r ρ * (4:ℝ)^ρ * rdnC r d * ((ρ-1).factorial:ℝ) := by
    rw [← hKL]; ring
  have h2 : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) *
        ((64*(r:ℝ)*(d:ℝ))^(r-ρ)*8*(d:ℝ)*(h:ℝ)*rdnPC r d*(rdnDel r d)^(ρ-1))
      = (64*(r:ℝ)*(d:ℝ))^(r-ρ)*8*(d:ℝ)*(h:ℝ)*((11.75/8)^(ρ-1)*(rdnU r d)^E) := by
    rw [← hKR]; ring
  have hmul : (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) *
        (constA r ρ * (rdnGam r d)^ρ * rdnC r d * ((ρ-1).factorial:ℝ))
      ≤ (rdnU r d)^((ρ:ℝ)*(1+50*Real.log 2)) *
        ((64*(r:ℝ)*(d:ℝ))^(r-ρ)*8*(d:ℝ)*(h:ℝ)*rdnPC r d*(rdnDel r d)^(ρ-1)) := by
    rw [h1, h2]; exact hAB
  exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hu _)

theorem rdn_aux_pow {r d : ℕ} (hd : 1 ≤ d) :
    ((32:ℝ)*(d:ℝ))^(r+1) * (1/(d:ℝ))^r = (32:ℝ)^(r+1)*(d:ℝ) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by positivity
  rw [mul_pow, div_pow, one_pow, mul_one_div, pow_succ]
  field_simp
  ring

/-- BW §21 numerics, part 2 (the check (30), p. 60–61, redone for the two cases of
`multiplicity_prop` with the half split). -/
theorem rank_drop_numerics {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (ρ : ℕ) (hρ1 : 1 ≤ ρ) (hρr : ρ < r) (J : Finset (Fin r))
    (hJ : J.card = ρ) :
    constA r ρ * ∏ i ∈ J, (σ i * calD r d h σ i.succ) ≤
        (64 * r * d : ℝ) ^ (r - ρ) * (∏ j, σ j) *
          (((halfSplit r (calS r d h) (ρ - 1) : ℝ) + 1) *
            ((halfSplit r (calT r d σ) (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ)) ∧
      constB r ρ * calD r d h σ 0 * ∏ i ∈ J, (σ i * calD r d h σ i.succ) ≤
        (64 * r * d : ℝ) ^ (r - ρ) * (∏ j, σ j) *
          (((halfSplit r (calS r d h) ρ : ℝ) + 1) *
            ((halfSplit r (calT r d σ) ρ + ρ).choose ρ : ℝ)) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hσpos : ∀ j, 0 < σ j := fun j => lt_of_lt_of_le (by positivity) (hσ j)
  have hσnn : ∀ j, 0 ≤ σ j := fun j => (hσpos j).le
  have hPpos : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσpos j)
  have hQnn : 0 ≤ pD r d σ := bwLocal878_pD_nonneg hr hd σ hσnn
  have hQeq : pD r d σ = rdnC r d * ∏ j, σ j := pD_eq_rdnC σ
  have hcA : 0 ≤ constA r ρ := by unfold constA; positivity
  have hcB : 0 ≤ constB r ρ := by unfold constB; positivity
  have hCnn : 0 ≤ rdnC r d := by
    have := rdnL_nonneg hr hd; rw [rdnC]; positivity
  have hPge : (1/(d:ℝ))^r ≤ ∏ j, σ j := by
    have h1 : (1/(d:ℝ))^r = ∏ _j : Fin r, (1/(d:ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    exact prod_le_prod_nonneg Finset.univ (fun j _ => by positivity) (fun j _ => hσ j)
  have hkey := rdn_aux_pow (r:=r) hd
  have hQ1 : 1 ≤ pD r d σ := by
    have hL1 : 1 ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := rdnL_ge_one hr hd
    have hrr : (1:ℝ) ≤ (r:ℝ)^r := one_le_pow₀ (by linarith)
    have h32d : (1:ℝ) ≤ (32:ℝ)^(r+1)*(d:ℝ) := by
      have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h32 (by linarith : (0:ℝ) ≤ (d:ℝ))]
    have hstep : (1:ℝ) ≤ (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*(1/(d:ℝ))^r := by
      have h2 : (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*(1/(d:ℝ))^r
          = ((r:ℝ)^r) * (2 * ((32:ℝ)^(r+1)*(d:ℝ))) := by
        rw [← hkey]; ring
      rw [h2]; nlinarith [hrr, h32d]
    rw [pD]
    have hmono : (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*(1/(d:ℝ))^r
        ≤ (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*(∏ j, σ j) :=
      mul_le_mul_of_nonneg_left hPge (by positivity)
    have hfin : (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*(∏ j, σ j)
        ≤ (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*Real.log (2*(r:ℝ)*(d:ℝ))*(∏ j, σ j) := by
      have h0 : (0:ℝ) ≤ (2:ℝ)*(r:ℝ)^r*((32:ℝ)*(d:ℝ))^(r+1)*(∏ j, σ j) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL1 h0]
    linarith
  have hQge2 : 2 ≤ 11.75 * (r:ℝ) * pD r d σ := by nlinarith [hQ1, hr2]
  have hPprod : ∏ i ∈ J, (σ i * calD r d h σ i.succ) ≤ (rdnGam r d * pD r d σ)^ρ := by
    have h := prod_le (h := h) hr hd σ hσpos J
    rwa [hJ] at h
  have hcalDnn : ∀ i : Fin r, 0 ≤ calD r d h σ i.succ := by
    intro i; rw [bwLocal878_calD_succ]; positivity
  have hprodn : 0 ≤ ∏ i ∈ J, (σ i * calD r d h σ i.succ) :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (hσpos i).le (hcalDnn i))
  have hDel0 : 0 ≤ rdnDel r d := (rdnDel_pos hr hd).le
  have hXnn : (0:ℝ) ≤ (r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) := by positivity
  constructor
  · -- case A
    have hS : 8*(d:ℝ)*(h:ℝ)*rdnPC r d ≤ (halfSplit r (calS r d h) (ρ-1) : ℝ) + 1 :=
      calS_lower hr hd (ρ-1)
    have hT : rdnDel r d * pD r d σ ≤ (halfSplit r (calT r d σ) (ρ-1) : ℝ) + 1 :=
      calT_lower hr hd σ (ρ-1) hQge2 hQnn
    have hbin : (rdnDel r d * pD r d σ)^(ρ-1) / ((ρ-1).factorial : ℝ)
        ≤ ((halfSplit r (calT r d σ) (ρ-1) + (ρ-1)).choose (ρ-1) : ℝ) :=
      binom_bound σ (ρ-1) (ρ-1) hQnn hDel0 hT
    have hnum := numA hr hρ1 hρr d hd h hh
    have hγQ : (rdnGam r d * pD r d σ)^ρ
        = (rdnGam r d)^ρ * (rdnC r d)^ρ * (∏ j, σ j)^ρ := by rw [hQeq]; ring
    have hδQ : (rdnDel r d * pD r d σ)^(ρ-1)
        = (rdnDel r d)^(ρ-1) * (rdnC r d)^(ρ-1) * (∏ j, σ j)^(ρ-1) := by rw [hQeq]; ring
    have hCm : rdnC r d * (rdnC r d)^(ρ-1) = (rdnC r d)^ρ := by
      rw [← pow_succ', Nat.sub_add_cancel hρ1]
    have hPm : (∏ j, σ j) * (∏ j, σ j)^(ρ-1) = (∏ j, σ j)^ρ := by
      rw [← pow_succ', Nat.sub_add_cancel hρ1]
    have hMA : 0 ≤ (rdnC r d)^(ρ-1) * (∏ j, σ j)^ρ / ((ρ-1).factorial : ℝ) :=
      div_nonneg (mul_nonneg (pow_nonneg hCnn _) (pow_nonneg hPpos.le _)) (by positivity)
    have hAB := mul_le_mul_of_nonneg_right hnum hMA
    have hstep2 : constA r ρ * (rdnGam r d * pD r d σ)^ρ
        ≤ (64*(r:ℝ)*(d:ℝ))^(r-ρ) * (∏ j, σ j) *
            (8*(d:ℝ)*(h:ℝ)*rdnPC r d * ((rdnDel r d * pD r d σ)^(ρ-1)/((ρ-1).factorial:ℝ))) := by
      have h1 : constA r ρ * (rdnGam r d * pD r d σ)^ρ
          = constA r ρ * (rdnGam r d)^ρ * rdnC r d * ((ρ-1).factorial : ℝ) *
              ((rdnC r d)^(ρ-1) * (∏ j, σ j)^ρ / ((ρ-1).factorial : ℝ)) := by
        rw [hγQ, ← hCm]; field_simp
      have h2 : (64*(r:ℝ)*(d:ℝ))^(r-ρ) * (∏ j, σ j) *
              (8*(d:ℝ)*(h:ℝ)*rdnPC r d * ((rdnDel r d * pD r d σ)^(ρ-1)/((ρ-1).factorial:ℝ)))
          = (64*(r:ℝ)*(d:ℝ))^(r-ρ) * 8*(d:ℝ)*(h:ℝ)*rdnPC r d * (rdnDel r d)^(ρ-1) *
              ((rdnC r d)^(ρ-1) * (∏ j, σ j)^ρ / ((ρ-1).factorial : ℝ)) := by
        rw [hδQ, ← hPm]; field_simp
      rw [h1, h2]; exact hAB
    have hinner : 8*(d:ℝ)*(h:ℝ)*rdnPC r d * ((rdnDel r d * pD r d σ)^(ρ-1)/((ρ-1).factorial:ℝ))
        ≤ ((halfSplit r (calS r d h) (ρ-1) : ℝ) + 1) *
            ((halfSplit r (calT r d σ) (ρ-1) + (ρ-1)).choose (ρ-1) : ℝ) :=
      mul_le_mul hS hbin (by positivity) (by positivity)
    have hstep3 := mul_le_mul_of_nonneg_left hinner
      (by positivity : (0:ℝ) ≤ (64*(r:ℝ)*(d:ℝ))^(r-ρ) * (∏ j, σ j))
    have hstep1 : constA r ρ * ∏ i ∈ J, (σ i * calD r d h σ i.succ)
        ≤ constA r ρ * (rdnGam r d * pD r d σ)^ρ := mul_le_mul_of_nonneg_left hPprod hcA
    linarith [hstep1, hstep2, hstep3]
  · -- case B
    have hS : 8*(d:ℝ)*(h:ℝ)*rdnPC r d ≤ (halfSplit r (calS r d h) ρ : ℝ) + 1 :=
      calS_lower hr hd ρ
    have hT : rdnDel r d * pD r d σ ≤ (halfSplit r (calT r d σ) ρ : ℝ) + 1 :=
      calT_lower hr hd σ ρ hQge2 hQnn
    have hbin : (rdnDel r d * pD r d σ)^ρ / (ρ.factorial : ℝ)
        ≤ ((halfSplit r (calT r d σ) ρ + ρ).choose ρ : ℝ) :=
      binom_bound σ ρ ρ hQnn hDel0 hT
    have hnum := rdnNumB hr hρ1 hρr d hd
    have hone : 1 ≤ (r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j := by
      have hrr : (1:ℝ) ≤ (r:ℝ)^(r+1) := one_le_pow₀ (by linarith)
      have h32d : (1:ℝ) ≤ (32:ℝ)^(r+1)*(d:ℝ) := by
        have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right h32 (by linarith : (0:ℝ) ≤ (d:ℝ))]
      have h2 : (1:ℝ) ≤ ((32:ℝ)*(d:ℝ))^(r+1) * (∏ j, σ j) := by
        have h3 : ((32:ℝ)*(d:ℝ))^(r+1) * (1/(d:ℝ))^r ≤ ((32:ℝ)*(d:ℝ))^(r+1)*(∏ j, σ j) :=
          mul_le_mul_of_nonneg_left hPge (by positivity)
        rw [hkey] at h3
        linarith
      have h4 : (1:ℝ) * 1 ≤ (r:ℝ)^(r+1) * (((32:ℝ)*(d:ℝ))^(r+1) * (∏ j, σ j)) :=
        mul_le_mul hrr h2 (by norm_num) (by linarith)
      linarith [h4, mul_assoc ((r:ℝ)^(r+1)) (((32:ℝ)*(d:ℝ))^(r+1)) (∏ j, σ j)]
    have hcalD0 : calD r d h σ 0 ≤ 2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j := by
      rw [bwLocal878_calD_zero]
      have hb := bwLocal878_pD0_le hr hd σ hPpos.le hone
      have hb2 := mul_le_mul_of_nonneg_left hb (le_of_lt (by positivity : (0:ℝ) < (h:ℝ)))
      calc (h:ℝ) * ((pD0 r d σ : ℝ) + 1)
          ≤ (h:ℝ) * (2*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j) := hb2
        _ = 2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j := by ring
    have hγQ : (rdnGam r d * pD r d σ)^ρ
        = (rdnGam r d)^ρ * (rdnC r d)^ρ * (∏ j, σ j)^ρ := by rw [hQeq]; ring
    have hδQ : (rdnDel r d * pD r d σ)^ρ
        = (rdnDel r d)^ρ * (rdnC r d)^ρ * (∏ j, σ j)^ρ := by rw [hQeq]; ring
    have hPm2 : (∏ j, σ j) * (∏ j, σ j)^ρ = (∏ j, σ j)^(ρ+1) := by rw [pow_succ']
    have hMB : 0 ≤ (rdnC r d)^ρ * (∏ j, σ j)^(ρ+1) / (ρ.factorial : ℝ) :=
      div_nonneg (mul_nonneg (pow_nonneg hCnn _) (pow_nonneg hPpos.le _)) (by positivity)
    have hAB := mul_le_mul_of_nonneg_right hnum hMB
    have hstep2 : constB r ρ * (2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j)
            * (rdnGam r d * pD r d σ)^ρ
        ≤ (64*(r:ℝ)*(d:ℝ))^(r-ρ) * (∏ j, σ j) *
            (8*(d:ℝ)*(h:ℝ)*rdnPC r d * ((rdnDel r d * pD r d σ)^ρ/(ρ.factorial:ℝ))) := by
      have h1 : constB r ρ * (2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j)
              * (rdnGam r d * pD r d σ)^ρ
          = 2*(h:ℝ) * (constB r ρ * ((r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1)) * (rdnGam r d)^ρ
              * (ρ.factorial:ℝ) * ((rdnC r d)^ρ * (∏ j, σ j)^(ρ+1) / (ρ.factorial:ℝ))) := by
        rw [hγQ, ← hPm2]; field_simp
      have h2 : (64*(r:ℝ)*(d:ℝ))^(r-ρ) * (∏ j, σ j) *
              (8*(d:ℝ)*(h:ℝ)*rdnPC r d * ((rdnDel r d * pD r d σ)^ρ/(ρ.factorial:ℝ)))
          = 2*(h:ℝ) * ((64*(r:ℝ)*(d:ℝ))^(r-ρ) * 4 * (d:ℝ) * rdnPC r d * (rdnDel r d)^ρ
              * ((rdnC r d)^ρ * (∏ j, σ j)^(ρ+1) / (ρ.factorial : ℝ))) := by
        rw [hδQ, ← hPm2]; field_simp; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hAB (by positivity)
    have hinner : 8*(d:ℝ)*(h:ℝ)*rdnPC r d * ((rdnDel r d * pD r d σ)^ρ/(ρ.factorial:ℝ))
        ≤ ((halfSplit r (calS r d h) ρ : ℝ) + 1) *
            ((halfSplit r (calT r d σ) ρ + ρ).choose ρ : ℝ) :=
      mul_le_mul hS hbin (by positivity) (by positivity)
    have hstep3 := mul_le_mul_of_nonneg_left hinner
      (by positivity : (0:ℝ) ≤ (64*(r:ℝ)*(d:ℝ))^(r-ρ) * (∏ j, σ j))
    have hstep1 : constB r ρ * calD r d h σ 0 * ∏ i ∈ J, (σ i * calD r d h σ i.succ)
        ≤ constB r ρ * (2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j)
            * (rdnGam r d * pD r d σ)^ρ := by
      have h1 : constB r ρ * calD r d h σ 0 * ∏ i ∈ J, (σ i * calD r d h σ i.succ)
          ≤ constB r ρ * (2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j)
              * ∏ i ∈ J, (σ i * calD r d h σ i.succ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcalD0 hcB) hprodn
      have h2 : 0 ≤ constB r ρ * (2*(h:ℝ)*(r:ℝ)^(r+1) * ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j, σ j) := by
        positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_left hPprod h2)
    linarith [hstep1, hstep2, hstep3]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E0 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # `Work.BW.split_E0`

The first exclusion condition (E0) of `multiplicity_prop` / `split_conditions`, for the
half split of the BW §21 budgets.

With `𝒟_j = calD r d h σ j`, `𝒮 = calS r d h`, `𝒯 = calT r d σ` and
`Sq m = halfSplit r 𝒮 m`, `Tq m = halfSplit r 𝒯 m`, condition (E0) reads

  `(r+1) · 𝒟_j < Tq 0 + 1`  for every `j ≥ 1`,

i.e. `(r+1) · 2^{-I} D_j < ⌊𝒯/2⌋ + 1`. It is what excludes point collisions in the
`G_a × ker χ` case (BW §21, condition (5) at `m = 0`).

The whole content is a numerical comparison. Writing `D = pD r d σ` and `I = pI r d`,
the chain is

  `(r+1) 𝒟_j = (r+1) D_j / 2^I ≤ (r+1) D / (r 2^I) ≤ 2 D / 2^I ≤ 𝒯 / 2 < ⌊𝒯/2⌋ + 1`,

where the middle inequality `4 D ≤ 2^I 𝒯` follows from
`pT ≥ 11 r D` (the definitional floor bound) and `2^I ξ^{rI} = (2 ξ^r)^I ≥ 1`, the last
being the numerical fact `ξ^r ≥ 1/2` for `r ≥ 2` (`ξ = 1 - 0.536/r`). -/

namespace Work.BW

/-- `ξ^r ≥ 1/2` for `r ≥ 2`, where `ξ = pxi r = 1 - 0.536/r`.

Equivalently `2 ξ^r ≥ 1` (see `one_le_two_mul_pxi_pow`). The minimum of `2 ξ^r` over
`r ≥ 2` is attained at `r = 2` (`2 · 0.732² = 1.0716`). -/
theorem pxi_pow_ge_half {r : ℕ} (hr : 2 ≤ r) : (1 / 2 : ℝ) ≤ pxi r ^ r := by
  rcases Nat.eq_or_lt_of_le hr with h | h
  · subst h; norm_num [pxi]
  · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
    have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
    have hden : (0 : ℝ) < (r : ℝ) - 0.536 := by linarith
    -- `-log ξ ≤ 0.536/(r - 0.536)`
    have hlog : -Real.log (pxi r) ≤ (0.536 : ℝ) / ((r : ℝ) - 0.536) := by
      have hInv : (1 - (0.536 : ℝ) / (r : ℝ))⁻¹ = (r : ℝ) / ((r : ℝ) - 0.536) := by
        field_simp
      rw [show pxi r = 1 - (0.536 : ℝ) / (r : ℝ) from rfl, ← Real.log_inv, hInv]
      have h1 : Real.log ((r : ℝ) / ((r : ℝ) - 0.536)) ≤
          (r : ℝ) / ((r : ℝ) - 0.536) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hrpos hden)
      have h2 : (r : ℝ) / ((r : ℝ) - 0.536) - 1 = (0.536 : ℝ) / ((r : ℝ) - 0.536) := by
        rw [div_sub_one hden.ne']; ring_nf
      linarith
    -- `r · (-log ξ) ≤ 0.536 r/(r - 0.536) ≤ 0.66`
    have hbound : (r : ℝ) * (-Real.log (pxi r)) ≤ 0.66 := by
      have hstep : (r : ℝ) * ((0.536 : ℝ) / ((r : ℝ) - 0.536)) ≤ 0.66 := by
        rw [← mul_div_assoc, div_le_iff₀ hden]
        nlinarith
      linarith [mul_le_mul_of_nonneg_left hlog hrpos.le]
    have hconv : (r : ℝ) * (-Real.log (pxi r)) = -((r : ℝ) * Real.log (pxi r)) := by ring
    rw [hconv] at hbound
    have hlog2 : (0.66 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmain : -Real.log 2 ≤ (r : ℝ) * Real.log (pxi r) := by linarith
    have heq : pxi r ^ r = Real.exp ((r : ℝ) * Real.log (pxi r)) := by
      rw [← Real.rpow_natCast (pxi r) r, Real.rpow_def_of_pos (pxi_pos hr)]
      congr 1
      ring
    rw [heq]
    have h1 : Real.exp (-Real.log 2) ≤ Real.exp ((r : ℝ) * Real.log (pxi r)) :=
      Real.exp_le_exp.mpr hmain
    have h2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rwa [h2] at h1

/-- `1 ≤ 2 ξ^r`, the form in which the growth of `(2 ξ^r)^I` is used. -/
theorem one_le_two_mul_pxi_pow {r : ℕ} (hr : 2 ≤ r) : (1 : ℝ) ≤ 2 * pxi r ^ r := by
  have h := pxi_pow_ge_half hr
  linarith

/-- **Condition (E0) of the half split**: `(r+1) 𝒟_j < Tq 0 + 1` for every `j ≥ 1`.
This is the exclusion of point collisions in the `G_a × ker χ` case of BW §21. -/
theorem split_E0 {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d : ℝ) ≤ σ j) :
    ∀ j : Fin r, ((r : ℝ) + 1) * calD r d h σ j.succ < (halfSplit r (calT r d σ) 0 : ℝ) + 1 := by
  intro j
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hpxi : (0.7 : ℝ) ≤ pxi r := pxi_ge hr
  have h2I : (0 : ℝ) < (2 : ℝ) ^ pI r d := by positivity
  -- `(2 ξ^r)^I ≥ 1`
  have hxi : (1 : ℝ) ≤ (2 : ℝ) ^ pI r d * pxi r ^ (r * pI r d) := by
    have hbase : (1 : ℝ) ≤ 2 * pxi r ^ r := one_le_two_mul_pxi_pow hr
    have : (2 : ℝ) ^ pI r d * pxi r ^ (r * pI r d) = (2 * pxi r ^ r) ^ pI r d := by
      rw [mul_pow, ← pow_mul]
    rw [this]
    exact one_le_pow₀ hbase
  -- `4 D ≤ 2^I 𝒯`
  have hkey : 4 * pD r d σ ≤ (2 : ℝ) ^ pI r d * calT r d σ := by
    have hT : 11 * (r : ℝ) * pD r d σ ≤ (pT r d σ : ℝ) := pT_ge hr hd σ hσ
    have hXnn : (0 : ℝ) ≤ (2 : ℝ) ^ pI r d * pxi r ^ (r * pI r d) := by positivity
    have hPnonneg : (0 : ℝ) ≤ (pT r d σ : ℝ) := Nat.cast_nonneg _
    have hQP : (0 : ℝ) ≤ 11 * (r : ℝ) * pD r d σ := by positivity
    have hmul1 : (1 : ℝ) * (11 * (r : ℝ) * pD r d σ) ≤
        ((2 : ℝ) ^ pI r d * pxi r ^ (r * pI r d)) * (pT r d σ : ℝ) :=
      mul_le_mul hxi hT hQP hXnn
    have hpxinn : (0 : ℝ) ≤ pxi r := by linarith
    have hmul2 : pxi r * ((1 : ℝ) * (11 * (r : ℝ) * pD r d σ)) ≤
        pxi r * (((2 : ℝ) ^ pI r d * pxi r ^ (r * pI r d)) * (pT r d σ : ℝ)) :=
      mul_le_mul_of_nonneg_left hmul1 hpxinn
    have h4 : 4 * pD r d σ ≤ pxi r * ((1 : ℝ) * (11 * (r : ℝ) * pD r d σ)) := by
      have h1 : (2 : ℝ) * 0.7 ≤ (r : ℝ) * pxi r :=
        mul_le_mul hr2 hpxi (by norm_num) (by norm_num)
      have h11 : (4 : ℝ) ≤ 11 * ((r : ℝ) * pxi r) := by nlinarith [h1]
      have h2 := mul_le_mul_of_nonneg_right h11 hDpos.le
      nlinarith [h2]
    have hring : pxi r * (((2 : ℝ) ^ pI r d * pxi r ^ (r * pI r d)) * (pT r d σ : ℝ))
        = (2 : ℝ) ^ pI r d * calT r d σ := by
      rw [calT]; ring
    linarith [h4, hmul2, hring]
  -- `(r+1) 𝒟_j ≤ 2 D / 2^I`
  have hL : ((r : ℝ) + 1) * calD r d h σ j.succ ≤ 2 * pD r d σ / (2 : ℝ) ^ pI r d := by
    have hDj := pDj_le_r hr hd σ hσ j
    have hnum : ((r : ℝ) + 1) * (pDj r d σ j : ℝ) ≤ 2 * pD r d σ := by
      have h1 : ((r : ℝ) + 1) * (pDj r d σ j : ℝ) ≤ ((r : ℝ) + 1) * (pD r d σ / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hDj (by positivity)
      have h2 : ((r : ℝ) + 1) * (pD r d σ / (r : ℝ)) = ((r : ℝ) + 1) / (r : ℝ) * pD r d σ := by
        field_simp
      have h3 : ((r : ℝ) + 1) / (r : ℝ) ≤ 2 := by rw [div_le_iff₀ hrpos]; linarith
      have h4 : ((r : ℝ) + 1) / (r : ℝ) * pD r d σ ≤ 2 * pD r d σ :=
        mul_le_mul_of_nonneg_right h3 hDpos.le
      linarith
    rw [calD_succ]
    have : ((r : ℝ) + 1) * ((pDj r d σ j : ℝ) / (2 : ℝ) ^ pI r d)
        = (((r : ℝ) + 1) * (pDj r d σ j : ℝ)) / (2 : ℝ) ^ pI r d := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hnum h2I.le
  -- `2 D / 2^I ≤ 𝒯/2`
  have hcalT : 2 * pD r d σ / (2 : ℝ) ^ pI r d ≤ calT r d σ / 2 := by
    rw [div_le_div_iff₀ h2I (by norm_num : (0 : ℝ) < 2)]
    linarith [hkey]
  have hfloor : calT r d σ / 2 < (⌊calT r d σ / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [halfSplit_zero]
  linarith [hL, hcalT, hfloor]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Elementary bounds on `pxi r = 1 - 0.536/r` used by `Work.BW.split_E23`. -/

namespace Work.BW

theorem pxi_nonneg (r : ℕ) : 0 ≤ pxi r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [pxi, h]
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h
    have h1 : (0.536 : ℝ) / r ≤ 0.536 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < r)]
      nlinarith
    simp only [pxi]; linarith

/-- `1.05 ≤ 2 ξ^r` for `r ≥ 2`. -/
theorem one05_le_two_mul_pxi_pow {r : ℕ} (hr : 2 ≤ r) : (1.05 : ℝ) ≤ 2 * (pxi r) ^ r := by
  rcases lt_or_ge r 21 with h | h
  · interval_cases r <;> norm_num [pxi]
  · have h21 : (21 : ℝ) ≤ r := by exact_mod_cast h
    have hr' : (0 : ℝ) < r := by linarith
    have hy : (0.536 : ℝ) / r < 1 := by rw [div_lt_one hr']; linarith
    have hpos1 : (0 : ℝ) < 1 - 0.536 / r := by linarith
    have ha : (0.536 : ℝ) / r ≤ 0.536 / 21 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h21
    have ha1 : ((0.536 : ℝ) / r) ≠ 1 := ne_of_lt hy
    have hA : -Real.log (1 - (0.536 : ℝ) / r) ≤ (0.536 : ℝ) / r * (1 - (0.536 : ℝ) / r)⁻¹ := by
      have h1 : -Real.log (1 - (0.536 : ℝ) / r) = Real.log ((1 - (0.536 : ℝ) / r)⁻¹) := by
        rw [Real.log_inv]
      rw [h1]
      have h2 : Real.log ((1 - (0.536 : ℝ) / r)⁻¹) ≤ (1 - (0.536 : ℝ) / r)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
      have h3 := inv_one_sub_sub_one ha1
      linarith
    have hkey : (r : ℝ) * (-Real.log (pxi r)) ≤ 0.64 := by
      have hxir : pxi r = 1 - 0.536 / r := rfl
      rw [hxir]
      have hmul : (r : ℝ) * (-Real.log (1 - (0.536 : ℝ) / r))
          ≤ (r : ℝ) * ((0.536 : ℝ) / r * (1 - (0.536 : ℝ) / r)⁻¹) :=
        mul_le_mul_of_nonneg_left hA (le_of_lt hr')
      have hsimp : (r : ℝ) * ((0.536 : ℝ) / r * (1 - (0.536 : ℝ) / r)⁻¹)
          = 0.536 * (1 - (0.536 : ℝ) / r)⁻¹ := by
        field_simp
      have hlast : 0.536 * (1 - (0.536 : ℝ) / r)⁻¹ ≤ 0.64 := by
        rw [inv_eq_one_div, ← div_eq_mul_one_div]
        rw [div_le_iff₀ hpos1]
        nlinarith [ha]
      linarith
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog105 : Real.log (1.05 : ℝ) ≤ 0.05 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.05 by norm_num)
      linarith
    have hlt : (0 : ℝ) < 2 * (pxi r) ^ r := by
      have := pxi_pos hr
      positivity
    have hpos105 : (0 : ℝ) < 1.05 := by norm_num
    have hloggoalle : Real.log (1.05 : ℝ) ≤ Real.log (2 * (pxi r) ^ r) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos (pxi_pos hr) r)), Real.log_pow]
      nlinarith
    exact (Real.log_le_log_iff hpos105 hlt).mp hloggoalle

theorem half_le_pxi_pow {r : ℕ} (hr : 2 ≤ r) : (1 / 2 : ℝ) ≤ (pxi r) ^ r := by
  have := one05_le_two_mul_pxi_pow hr; linarith

theorem bwDuplicate880_one_le_two_mul_pxi_pow {r : ℕ} (hr : 2 ≤ r) : (1 : ℝ) ≤ 2 * (pxi r) ^ r := by
  have := one05_le_two_mul_pxi_pow hr; linarith

theorem pxi_pow_pos {r : ℕ} (hr : 2 ≤ r) : (0 : ℝ) < (pxi r) ^ r := pow_pos (pxi_pos hr) r

theorem pxi_pow_le_one (r : ℕ) : (pxi r) ^ r ≤ 1 :=
  pow_le_one₀ (pxi_nonneg r) (pxi_le_one r)

theorem pxi_pow_pred_nonneg (r : ℕ) : 0 ≤ (pxi r) ^ (r - 1) := pow_nonneg (pxi_nonneg r) _

theorem half_le_pxi_pow_pred {r : ℕ} (hr : 2 ≤ r) : (1 / 2 : ℝ) ≤ (pxi r) ^ (r - 1) := by
  have h1 : (pxi r) ^ r ≤ (pxi r) ^ (r - 1) :=
    pow_le_pow_of_le_one (pxi_nonneg r) (pxi_le_one r) (Nat.sub_le r 1)
  linarith [half_le_pxi_pow hr]

theorem one_le_two_mul_pxi_pow_pred {r : ℕ} (hr : 2 ≤ r) : (1 : ℝ) ≤ 2 * (pxi r) ^ (r - 1) := by
  have := half_le_pxi_pow_pred hr; linarith

theorem pxi_pow_pred_le_one (r : ℕ) : (pxi r) ^ (r - 1) ≤ 1 :=
  pow_le_one₀ (pxi_nonneg r) (pxi_le_one r)

theorem one_le_two_mul_pxi_pow_pred2 {r : ℕ} (hr : 2 ≤ r) : (1 : ℝ) ≤ 2 * (pxi r) ^ (r - 2) := by
  have h1 : (pxi r) ^ (r - 1) ≤ (pxi r) ^ (r - 2) :=
    pow_le_pow_of_le_one (pxi_nonneg r) (pxi_le_one r) (by omega)
  linarith [half_le_pxi_pow_pred hr]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_facE2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem split_E23_facE2 (r : ℕ) (hr : 2 ≤ r) :
    ((r+1).factorial : ℝ) * (r.factorial : ℝ) * (r:ℝ) * (2:ℝ)^(6*r+6)
      ≤ (2:ℝ)^(7*r+7) * (r:ℝ)^(2*r+2) := by
  have h1 : ((r+1).factorial : ℝ) ≤ (2:ℝ)^(r+1) * (r:ℝ)^(r+1) := by
    have hc : ((r+1).factorial : ℝ) ≤ ((r+1:ℕ):ℝ)^(r+1) := by
      exact_mod_cast Nat.factorial_le_pow (r+1)
    have h2 : ((r+1:ℕ):ℝ) ≤ 2*(r:ℝ) := by
      have : ((r+1:ℕ):ℝ) = (r:ℝ)+1 := by push_cast; ring
      linarith [show (1:ℝ) ≤ (r:ℝ) by exact_mod_cast (by omega : 1 ≤ r)]
    calc ((r+1).factorial : ℝ) ≤ ((r+1:ℕ):ℝ)^(r+1) := hc
      _ ≤ (2*(r:ℝ))^(r+1) := pow_le_pow_left₀ (by positivity) h2 _
      _ = (2:ℝ)^(r+1) * (r:ℝ)^(r+1) := by rw [mul_pow]
  have h2 : (r.factorial : ℝ) * (r:ℝ) ≤ (r:ℝ)^(r+1) := by
    have hc : (r.factorial : ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
    calc (r.factorial : ℝ) * (r:ℝ) ≤ (r:ℝ)^r * (r:ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (r:ℝ)^(r+1) := by rw [pow_succ]
  have h3 : ((r+1).factorial : ℝ) * ((r.factorial : ℝ) * (r:ℝ)) * (2:ℝ)^(6*r+6)
      ≤ ((2:ℝ)^(r+1) * (r:ℝ)^(r+1)) * (r:ℝ)^(r+1) * (2:ℝ)^(6*r+6) := by
    apply mul_le_mul
    · exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · exact le_refl _
    · positivity
    · positivity
  rw [show ((r+1).factorial : ℝ) * (r.factorial : ℝ) * (r:ℝ) * (2:ℝ)^(6*r+6)
      = ((r+1).factorial : ℝ) * ((r.factorial : ℝ) * (r:ℝ)) * (2:ℝ)^(6*r+6) by ring]
  refine le_trans h3 (le_of_eq ?_)
  calc ((2:ℝ)^(r+1) * (r:ℝ)^(r+1)) * (r:ℝ)^(r+1) * (2:ℝ)^(6*r+6)
      = ((2:ℝ)^(r+1) * (2:ℝ)^(6*r+6)) * ((r:ℝ)^(r+1) * (r:ℝ)^(r+1)) := by ring
    _ = (2:ℝ)^(7*r+7) * (r:ℝ)^(2*r+2) := by
        rw [show (2:ℝ)^(r+1) * (2:ℝ)^(6*r+6) = (2:ℝ)^(7*r+7) by
              rw [← pow_add, show r+1+(6*r+6) = 7*r+7 by ring],
            show (r:ℝ)^(r+1) * (r:ℝ)^(r+1) = (r:ℝ)^(2*r+2) by
              rw [← pow_add, show r+1+(r+1) = 2*r+2 by ring]]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_facE3 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The purely arithmetic (natural number) core inequality.  For `r ≥ 2`:
`(r+1)! (r-1)! 2^(6r+5) (2r) ≤ 2^(8r+7) r^(2r+1)`. -/
private lemma bwLocal882_nat_core (r : ℕ) (hr : 2 ≤ r) :
    (r+1).factorial * (r-1).factorial * 2^(6*r+5) * (2*r)
      ≤ 2^(8*r+7) * r^(2*r+1) := by
  have h1 : (r+1).factorial ≤ (2*r)^(r+1) := by
    calc (r+1).factorial ≤ (r+1)^(r+1) := Nat.factorial_le_pow (r+1)
      _ ≤ (2*r)^(r+1) := Nat.pow_le_pow_left (by omega) (r+1)
  have h2 : (r-1).factorial ≤ r^(r-1) := by
    calc (r-1).factorial ≤ (r-1)^(r-1) := Nat.factorial_le_pow (r-1)
      _ ≤ r^(r-1) := Nat.pow_le_pow_left (by omega) (r-1)
  have h2a : (2:ℕ)^(r+1) * 2^(6*r+5) * 2 = 2^(7*r+7) := by
    calc (2:ℕ)^(r+1) * 2^(6*r+5) * 2
        = 2^((r+1)+(6*r+5)) * 2 := by rw [← pow_add]
      _ = 2^(((r+1)+(6*r+5))+1) := by rw [← pow_succ]
      _ = 2^(7*r+7) := by congr 1; omega
  have h3a : r^(r+1) * r^(r-1) * r = r^(2*r+1) := by
    calc r^(r+1) * r^(r-1) * r
        = r^((r+1)+(r-1)) * r := by rw [← pow_add]
      _ = r^(((r+1)+(r-1))+1) := by rw [← pow_succ]
      _ = r^(2*r+1) := by congr 1; omega
  calc (r+1).factorial * (r-1).factorial * 2^(6*r+5) * (2*r)
      = ((r+1).factorial * (r-1).factorial) * (2^(6*r+5) * (2*r)) := by ring
    _ ≤ ((2*r)^(r+1) * r^(r-1)) * (2^(6*r+5) * (2*r)) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul h1 h2
    _ = (2^(r+1) * r^(r+1) * r^(r-1)) * (2^(6*r+5) * (2*r)) := by rw [mul_pow]
    _ = (2^(r+1) * 2^(6*r+5) * 2) * (r^(r+1) * r^(r-1) * r) := by ring
    _ = 2^(7*r+7) * r^(2*r+1) := by rw [h2a, h3a]
    _ ≤ 2^(8*r+7) * r^(2*r+1) := by
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem split_E23_facE3 (r d : ℕ) (hr : 2 ≤ r) :
    ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5) * (2*(r:ℝ)*d)
      ≤ (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ) := by
  have hreal : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5) * (2*(r:ℝ))
      ≤ (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) := by
    exact_mod_cast bwLocal882_nat_core r hr
  calc ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5) * (2*(r:ℝ)*d)
      = (((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5) * (2*(r:ℝ))) * d := by ring
    _ ≤ ((2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1)) * d :=
          mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg d)
    _ = (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.pxi_pow_pred_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Elementary logarithm bound: for `0 ≤ a ≤ 1` and `2 ≤ n`,
`-a ≤ (n-1) · log (1 - a/n)`.  This is the numerical heart of the lower bound
`exp(-0.536) ≤ pxi r ^ (r-1)` for `r ≥ 2`. -/
theorem mul_log_one_sub_div_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    -a ≤ ((n : ℝ) - 1) * Real.log (1 - a / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have h : (0 : ℕ) < n := by omega
    exact_mod_cast h
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set u : ℝ := a / (n : ℝ) with hu
  have hu1 : u < 1 := by
    rw [hu, div_lt_one hnR]
    linarith
  have h1u : (0 : ℝ) < 1 - u := by linarith
  -- key arithmetic: `(n-1)·u ≤ a·(1-u)`
  have hnum : ((n : ℝ) - 1) * a ≤ a * ((n : ℝ) - a) := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hdiv : ((n : ℝ) - 1) * a / (n : ℝ) ≤ a * ((n : ℝ) - a) / (n : ℝ) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hnR)
  have e1 : ((n : ℝ) - 1) * u = ((n : ℝ) - 1) * a / (n : ℝ) := by
    rw [hu, mul_div_assoc]
  have e2 : a * (1 - u) = a * ((n : ℝ) - a) / (n : ℝ) := by
    have hnu : 1 - u = ((n : ℝ) - a) / (n : ℝ) := by
      rw [hu, sub_div, div_self (ne_of_gt hnR)]
    rw [hnu, mul_div_assoc]
  have hle : ((n : ℝ) - 1) * u ≤ a * (1 - u) := by rw [e1, e2]; exact hdiv
  -- logarithm bound: `1 - (1-u)⁻¹ ≤ log (1-u)`
  have hlog : 1 - (1 - u)⁻¹ ≤ Real.log (1 - u) := by
    have hpos : (0 : ℝ) < (1 - u)⁻¹ := by rw [inv_pos]; linarith
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv] at h
    linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hmul : ((n : ℝ) - 1) * (1 - (1 - u)⁻¹) ≤ ((n : ℝ) - 1) * Real.log (1 - u) :=
    mul_le_mul_of_nonneg_left hlog hn1
  -- arithmetic: `(n-1)·((1-u)⁻¹ - 1) ≤ a`
  have hident : (1 - u) * ((1 - u)⁻¹ - 1) = u := by
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1u), mul_one]
    ring
  have hkey : ((n : ℝ) - 1) * ((1 - u)⁻¹ - 1) ≤ a := by
    apply le_of_mul_le_mul_right _ h1u
    calc ((n : ℝ) - 1) * ((1 - u)⁻¹ - 1) * (1 - u)
        = ((n : ℝ) - 1) * ((1 - u) * ((1 - u)⁻¹ - 1)) := by ring
      _ = ((n : ℝ) - 1) * u := by rw [hident]
      _ ≤ a * (1 - u) := hle
  have hkey2 : -a ≤ ((n : ℝ) - 1) * (1 - (1 - u)⁻¹) := by
    have : ((n : ℝ) - 1) * (1 - (1 - u)⁻¹) = -(((n : ℝ) - 1) * ((1 - u)⁻¹ - 1)) := by ring
    rw [this]; linarith
  have hres : -a ≤ ((n : ℝ) - 1) * Real.log (1 - u) := le_trans hkey2 hmul
  rwa [hu] at hres

theorem pxi_pow_pred_lower {r : ℕ} (hr : 2 ≤ r) : Real.exp (-0.536) ≤ Work.BW.pxi r ^ (r - 1) := by
  have hlog := mul_log_one_sub_div_ge (a := 0.536) (by norm_num) (by norm_num) hr
  have hlog' : -0.536 ≤ ((r : ℝ) - 1) * Real.log (Work.BW.pxi r) := by
    rw [pxi]
    exact hlog
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    have h1 : 1 ≤ r := by omega
    push_cast [h1]; ring
  have hexp : Real.exp (((r : ℝ) - 1) * Real.log (Work.BW.pxi r)) = Work.BW.pxi r ^ (r - 1) := by
    rw [← hcast, Real.exp_nat_mul, Real.exp_log (pxi_pos hr)]
  calc Real.exp (-0.536) ≤ Real.exp (((r : ℝ) - 1) * Real.log (Work.BW.pxi r)) :=
        Real.exp_le_exp.mpr hlog'
    _ = Work.BW.pxi r ^ (r - 1) := hexp

end Work.BW

end

/- SOURCE: Submission.Work.BW.exp_neg_536_ge_05847 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric lower bound for the exponential:
`exp (-0.536) ≥ 0.5847`.

Proof: the truncated exponential series of order `5` at `x = -0.536` equals
`S = ∑_{m<5} x^m/m! = 0.585422015...`, and the standard tail bound
`Real.exp_bound` (valid since `|x| ≤ 1`) gives
`|exp x - S| ≤ |x|^5 * (6/(5! * 5)) = 0.0004424089...`.
Hence `exp x ≥ S - 0.000442409 = 0.58497960... > 0.5847`. -/
theorem exp_neg_536_ge_05847 : (0.5847 : ℝ) ≤ Real.exp (-0.536) := by
  have hx : |(-0.536 : ℝ)| ≤ 1 := by norm_num
  have h := Real.exp_bound (x := (-0.536 : ℝ)) hx (n := 5) (by norm_num)
  rw [abs_sub_le_iff] at h
  have hval : (0.5847 : ℝ) ≤ (∑ m ∈ Finset.range 5, (-0.536:ℝ)^m / m.factorial)
      - |(-0.536:ℝ)|^5 * ((Nat.succ 5 : ℝ) / ((5:ℕ).factorial * 5)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_two_pxi_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `1.15 ≤ 2 · ξ^(r-1)` for `r ≥ 2`, where `ξ = pxi r = 1 - 0.536/r`.
Combines the lower bound `exp(-0.536) ≤ ξ^(r-1)` (from concavity of `log`)
with the numerical bound `0.5847 ≤ exp(-0.536)`. -/
theorem split_E23_two_pxi_ge {r : ℕ} (hr : 2 ≤ r) : (1.15:ℝ) ≤ 2 * (pxi r)^(r-1) := by
  have h1 : (0.5847 : ℝ) ≤ Real.exp (-0.536) := exp_neg_536_ge_05847
  have h2 : Real.exp (-0.536) ≤ (pxi r) ^ (r - 1) := pxi_pow_pred_lower hr
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_pow115 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `pI r d = ⌊50 log(2rd)⌋₊` dominates `6 log(2rd)` from the base-`1.15`
logarithm: since `log 1.15 ≥ 3/23` and `2rd ≥ 4`, we have
`50 log 1.15 - 6 ≥ 12/23 > 0` and `log(2rd) ≥ 1`, so
`(50 log(2rd) - 1) log 1.15 ≥ 6 log(2rd)`; flooring costs at most `1`. -/
theorem split_E23_pow115 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (2*(r:ℝ)*d)^6 ≤ (1.15:ℝ)^(pI r d) := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hX4 : (4:ℝ) ≤ 2*(r:ℝ)*d := by nlinarith
  have hXpos : (0:ℝ) < 2*(r:ℝ)*d := by linarith
  have hlog4 : (1:ℝ) ≤ Real.log 4 := by
    have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
      have : (4:ℝ) = 2^2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [h4]
    have := Real.log_two_gt_d9
    linarith
  have hL : (1:ℝ) ≤ Real.log (2*(r:ℝ)*d) := by
    have := Real.log_le_log (show (0:ℝ) < 4 by norm_num) hX4
    linarith
  have hc_lo : (3/23 : ℝ) ≤ Real.log 1.15 := by
    have h115 : (1.15:ℝ) = 23/20 := by norm_num
    have hinv : Real.log ((20:ℝ)/23) = -Real.log ((23:ℝ)/20) := by
      rw [show (20:ℝ)/23 = ((23:ℝ)/20)⁻¹ by norm_num, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < (20:ℝ)/23 by norm_num)
    rw [hinv] at hle
    rw [h115]
    linarith
  have hc_hi : Real.log 1.15 ≤ 0.15 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.15 by norm_num)
    linarith
  have hc_pos : (0:ℝ) < Real.log 1.15 := by linarith [hc_lo]
  have hcoef : (0:ℝ) < 50 * Real.log 1.15 - 6 := by linarith [hc_lo]
  have h1 : (12/23 : ℝ) ≤ Real.log (2*(r:ℝ)*d) * (50 * Real.log 1.15 - 6) := by
    have := mul_le_mul_of_nonneg_right hL (le_of_lt hcoef)
    linarith [hc_lo]
  have h2 : Real.log 1.15 ≤ (12/23 : ℝ) := by linarith [hc_hi]
  have hcore : 6 * Real.log (2*(r:ℝ)*d) ≤
      (50 * Real.log (2*(r:ℝ)*d) - 1) * Real.log 1.15 := by
    nlinarith [h1, h2]
  have hn_lt : 50 * Real.log (2*(r:ℝ)*d) - 1 < (pI r d : ℝ) := by
    have h := Nat.lt_floor_add_one (50 * Real.log (2*(r:ℝ)*d))
    have heq : ((⌊50 * Real.log (2*(r:ℝ)*d)⌋₊ : ℕ) : ℝ) = (pI r d : ℝ) := by
      rw [← pI]
    rw [heq] at h; linarith
  have hmain : 6 * Real.log (2*(r:ℝ)*d) ≤ (pI r d : ℝ) * Real.log 1.15 := by
    have := mul_lt_mul_of_pos_right hn_lt hc_pos
    linarith
  have hX6 : (2*(r:ℝ)*d)^6 = Real.exp (6 * Real.log (2*(r:ℝ)*d)) := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < (2*(r:ℝ)*d)^6)]
    congr 1
    rw [Real.log_pow]; norm_num
  have h115n : (1.15:ℝ)^(pI r d) = Real.exp ((pI r d : ℝ) * Real.log 1.15) := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < (1.15:ℝ)^(pI r d))]
    congr 1
    rw [Real.log_pow]
  rw [hX6, h115n]
  exact Real.exp_le_exp.mpr hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_Ddiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The `D`-division identity used by `Work.BW.split_E23`:
`pD r d σ / (r^r d^r ∏σ) = log(2rd) · 2^(5r+6) d`. -/

namespace Work.BW

theorem split_E23_Ddiv {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ) (hP : 0 < ∏ j, σ j) :
    pD r d σ / ((r:ℝ)^r * (d:ℝ)^r * ∏ j, σ j)
      = Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ)) := by
  have hrne : (r:ℝ) ≠ 0 := by
    have h : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
    exact ne_of_gt h
  have hdne : (d:ℝ) ≠ 0 := by
    have h : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact ne_of_gt h
  have hPne : (∏ j, σ j) ≠ 0 := ne_of_gt hP
  have hDdiv : pD r d σ / (∏ j, σ j)
      = 2*(r:ℝ)^r*(32*(d:ℝ))^(r+1)*Real.log (2*(r:ℝ)*d) := by
    rw [pD]; field_simp
  have hdd : (d:ℝ)^(r+1)/(d:ℝ)^r = (d:ℝ) := by
    rw [div_eq_iff (pow_ne_zero r hdne), pow_succ']
  calc pD r d σ / ((r:ℝ)^r * (d:ℝ)^r * ∏ j, σ j)
      = (pD r d σ / (∏ j, σ j)) / ((r:ℝ)^r * (d:ℝ)^r) := by field_simp
    _ = (2*(r:ℝ)^r*(32*(d:ℝ))^(r+1)*Real.log (2*(r:ℝ)*d)) / ((r:ℝ)^r * (d:ℝ)^r) := by rw [hDdiv]
    _ = 2*(32*(d:ℝ))^(r+1)*Real.log (2*(r:ℝ)*d) / (d:ℝ)^r := by field_simp
    _ = 2*((2:ℝ)^(5*(r+1))*(d:ℝ)^(r+1))*Real.log (2*(r:ℝ)*d) / (d:ℝ)^r := by
        rw [show (32:ℝ) = (2:ℝ)^5 by norm_num, mul_pow, ← pow_mul]
    _ = 2*(2:ℝ)^(5*(r+1))*((d:ℝ)^(r+1)/(d:ℝ)^r)*Real.log (2*(r:ℝ)*d) := by
        field_simp
    _ = 2*(2:ℝ)^(5*(r+1))*(d:ℝ)*Real.log (2*(r:ℝ)*d) := by rw [hdd]
    _ = (2:ℝ)^(5*r+6)*(d:ℝ)*Real.log (2*(r:ℝ)*d) := by
        rw [← pow_succ', show 5*(r+1)+1 = 5*r+6 by ring]
    _ = Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ)) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_zpow1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Exponent bookkeeping for the `ξ`/`2` factors of the §23 split: since `ξ = pxi r > 0`,
`ξ^{-J} · ξ^{r(J+1)} · 2^J = ξ^r · (2 ξ^{r-1})^J` with `J = r · pI r d`. -/
theorem split_E23_zpow1 {r d : ℕ} (hr : 2 ≤ r) :
    (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^(r * (r * pI r d + 1)) * (2:ℝ)^(r * pI r d)
      = (pxi r)^r * (2 * (pxi r)^(r-1))^(r * pI r d) := by
  -- Natural-number exponent identity `r * (J + 1) = J + (r + (r-1) * J)`, `J = r * pI r d`.
  have h1 : r * (r * pI r d + 1) = (r * pI r d) + (r + (r - 1) * (r * pI r d)) := by
    have hr1 : 1 ≤ r := by omega
    have key : r * (r * pI r d) = (r - 1) * (r * pI r d) + (r * pI r d) := by
      nth_rewrite 1 [← Nat.sub_add_cancel hr1]
      rw [Nat.add_mul, one_mul]
    rw [Nat.mul_add, Nat.mul_one, key]
    omega
  have hx : (pxi r) ≠ 0 := ne_of_gt (pxi_pos hr)
  have hxJ : (pxi r) ^ (r * pI r d) ≠ 0 := pow_ne_zero _ hx
  have hL : (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^(r * (r * pI r d + 1)) * (2:ℝ)^(r * pI r d)
      = (pxi r)^(r + (r-1)*(r*pI r d)) * (2:ℝ)^(r*pI r d) := by
    rw [zpow_neg, zpow_natCast, h1, pow_add]
    rw [show (pxi r ^ (r*pI r d))⁻¹ * (pxi r ^ (r*pI r d) * pxi r ^ (r + (r-1)*(r*pI r d))) * 2^(r*pI r d)
        = ((pxi r^(r*pI r d))⁻¹ * pxi r^(r*pI r d)) * (pxi r^(r+(r-1)*(r*pI r d)) * 2^(r*pI r d)) by ring]
    rw [inv_mul_cancel₀ hxJ, one_mul]
  have hR : (pxi r)^r * (2 * (pxi r)^(r-1))^(r * pI r d)
      = (pxi r)^(r + (r-1)*(r*pI r d)) * (2:ℝ)^(r*pI r d) := by
    rw [mul_pow, ← pow_mul]
    rw [show (pxi r)^r * (2^(r*pI r d) * pxi r^((r-1)*(r*pI r d)))
        = (pxi r)^r * pxi r^((r-1)*(r*pI r d)) * 2^(r*pI r d) by ring]
    rw [← pow_add]
  rw [hL, hR]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_zpow2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Pure power-law identity in an arbitrary field: for `ξ ≠ 0`, `r ≥ 2` and any `N`,
`ξ^{-N} · ξ^{(N+1)(r-1)} · 2^N = ξ^{r-1} · (2ξ^{r-2})^N`.
This is the algebraic content of `split_E23_zpow2`. -/
lemma zpow_split_identity {K : Type*} [Field K] (ξ : K) (hξ : ξ ≠ 0) {r N : ℕ} (hr : 2 ≤ r) :
    ξ^(-(N:ℤ)) * ξ^((N+1)*(r-1)) * (2:K)^N = ξ^(r-1) * (2*ξ^(r-2))^N := by
  have h1 : r - 2 + 1 = r - 1 := by omega
  have hξr2 : ξ⁻¹ * ξ^(r-1) = ξ^(r-2) := by
    rw [← h1, pow_succ, ← mul_assoc, mul_comm (ξ⁻¹) (ξ^(r-2)), mul_assoc,
      inv_mul_cancel₀ hξ, mul_one]
  have hA : ξ^(-(N:ℤ)) = (ξ^N)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hB : ξ^((N+1)*(r-1)) = (ξ^(r-1))^N * ξ^(r-1) := by
    rw [Nat.add_mul, Nat.one_mul, pow_add, pow_mul']
  rw [hA, hB]
  rw [show (ξ^N)⁻¹ * ((ξ^(r-1))^N * ξ^(r-1)) * (2:K)^N
      = ((ξ^N)⁻¹ * (ξ^(r-1))^N) * (ξ^(r-1) * (2:K)^N) by ring]
  rw [show (ξ^N)⁻¹ * (ξ^(r-1))^N = (ξ^(r-2))^N by rw [← inv_pow, ← mul_pow, hξr2]]
  rw [mul_pow]
  ring

theorem split_E23_zpow2 {r d : ℕ} (hr : 2 ≤ r) :
    (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1)) * (2:ℝ)^(r * pI r d)
      = (pxi r)^(r-1) * (2 * (pxi r)^(r-2))^(r * pI r d) := by
  exact zpow_split_identity (pxi r) (ne_of_gt (pxi_pos hr)) (N := r * pI r d) hr

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_log2rd -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem split_E23_log2rd {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : Real.log (2*(r:ℝ)*d) ≤ (r:ℝ)*d*2 := by
  have hx : (0 : ℝ) ≤ 2 * (r : ℝ) * d := by positivity
  calc Real.log (2 * (r : ℝ) * d) ≤ 2 * (r : ℝ) * d := Real.log_le_self hx
    _ = (r : ℝ) * d * 2 := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_numE2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem split_E23_numE2 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (2:ℝ)^(7*r+7) * (r:ℝ)^(2*r+2) < (2:ℝ)^3 * (11:ℝ)^r * (2*(r:ℝ)*d)^(6*r) := by
  have hR2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hD1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  -- Key numeric inequality: 2^(r+4) < 11^r * r^(4r-2)
  have hle : r + 4 ≤ 4*r - 2 := by omega
  have h1 : (2:ℝ)^(r+4) ≤ (2:ℝ)^(4*r-2) := pow_le_pow_right₀ (by norm_num) hle
  have h2 : (2:ℝ)^(4*r-2) ≤ (r:ℝ)^(4*r-2) := pow_le_pow_left₀ (by norm_num) hR2 _
  have h3 : (121:ℝ) ≤ (11:ℝ)^r := by
    calc (121:ℝ) = (11:ℝ)^2 := by norm_num
      _ ≤ (11:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
  have hpowpos : (0:ℝ) < (2:ℝ)^(4*r-2) := by positivity
  have h35 : (2:ℝ)^(r+4) < 121 * (2:ℝ)^(4*r-2) := by nlinarith [h1, hpowpos]
  have hprod : (121:ℝ) * (2:ℝ)^(4*r-2) ≤ (11:ℝ)^r * (r:ℝ)^(4*r-2) :=
    mul_le_mul h3 h2 (by positivity) (by positivity)
  have key : (2:ℝ)^(r+4) < (11:ℝ)^r * (r:ℝ)^(4*r-2) := lt_of_lt_of_le h35 hprod
  -- Multiply the key inequality by the positive factor P = 2^(6r+3) * r^(2r+2)
  have hP : (0:ℝ) < (2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+2) := by positivity
  have hmul : (2:ℝ)^(r+4) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+2))
      < ((11:ℝ)^r * (r:ℝ)^(4*r-2)) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+2)) :=
    mul_lt_mul_of_pos_right key hP
  have hh : (2:ℝ)^(r+4) * (2:ℝ)^(6*r+3) = (2:ℝ)^(7*r+7) := by
    rw [← pow_add]; congr 1; omega
  have e1 : (2:ℝ)^(r+4) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+2))
      = (2:ℝ)^(7*r+7) * (r:ℝ)^(2*r+2) := by
    rw [← hh, mul_assoc]
  have hr6 : (r:ℝ)^(6*r) = (r:ℝ)^(4*r-2) * (r:ℝ)^(2*r+2) := by
    rw [← pow_add]; congr 1; omega
  have h2c : (2:ℝ)^(6*r+3) = (2:ℝ)^3 * (2:ℝ)^(6*r) := by
    rw [← pow_add]; congr 1; omega
  have e2 : ((11:ℝ)^r * (r:ℝ)^(4*r-2)) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+2))
      = (2:ℝ)^3 * (11:ℝ)^r * (2*(r:ℝ))^(6*r) := by
    rw [mul_pow, hr6, h2c]; ring
  rw [e1, e2] at hmul
  -- Bound (2r)^(6r) ≤ (2rd)^(6r) using d ≥ 1
  have hfinal : (2:ℝ)^3 * (11:ℝ)^r * (2*(r:ℝ))^(6*r)
      ≤ (2:ℝ)^3 * (11:ℝ)^r * (2*(r:ℝ)*d)^(6*r) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [hD1, hR2]
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23_numE3 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Auxiliary numeric bound: for `r ≥ 2`, `2^(2r+4) < 11^(r-1) * r^(4r-1)`. -/
lemma two_pow_lt_eleven_pow_mul_self {r : ℕ} (hr : 2 ≤ r) :
    (2:ℝ)^(2*r+4) < (11:ℝ)^(r-1) * (r:ℝ)^(4*r-1) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have h11pos : (0:ℝ) < (11:ℝ)^(r-1) := by positivity
  have hA : (2:ℝ)^(2*r+4) < 128 * (11:ℝ)^(r-1) := by
    have h2 : (2:ℝ)^(2*r+4) = 64 * (4:ℝ)^(r-1) := by
      rw [show 2*r+4 = 2*r + 4 from by omega, pow_add]
      rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
      rw [show (4:ℝ)^r = (4:ℝ)^(r-1) * 4 from by
            rw [← pow_succ, Nat.sub_add_cancel hr1]]
      ring
    rw [h2]
    have h4 : (4:ℝ)^(r-1) ≤ (11:ℝ)^(r-1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (r-1)
    have hle : 64 * (4:ℝ)^(r-1) ≤ 64 * (11:ℝ)^(r-1) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    have hlt : 64 * (11:ℝ)^(r-1) < 128 * (11:ℝ)^(r-1) :=
      mul_lt_mul_of_pos_right (by norm_num) h11pos
    linarith
  have hB : 128 ≤ (r:ℝ)^(4*r-1) := by
    have h1 : (r:ℝ)^7 ≤ (r:ℝ)^(4*r-1) := by
      apply pow_le_pow_right₀ _ _
      · exact le_trans (by norm_num) hr2
      · omega
    have h2 : (2:ℝ)^7 ≤ (r:ℝ)^7 := pow_le_pow_left₀ (by norm_num) hr2 7
    norm_num at h2
    linarith
  calc (2:ℝ)^(2*r+4) < 128 * (11:ℝ)^(r-1) := hA
    _ ≤ (11:ℝ)^(r-1) * (r:ℝ)^(4*r-1) := by
        rw [mul_comm 128]
        exact mul_le_mul_of_nonneg_left hB (le_of_lt h11pos)

theorem split_E23_numE3 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ) < (2:ℝ)^3 * (11:ℝ)^(r-1) * (2*(r:ℝ)*d)^(6*r) := by
  have key : (2:ℝ)^(2*r+4) < (11:ℝ)^(r-1) * (r:ℝ)^(4*r-1) :=
    two_pow_lt_eleven_pow_mul_self hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hd6 : (d:ℝ) ≤ (d:ℝ)^(6*r) := by
    have h : (d:ℝ)^1 ≤ (d:ℝ)^(6*r) := pow_le_pow_right₀ hd1 (by omega)
    simpa using h
  have hP : (0:ℝ) < (2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r) := by positivity
  have step1 : (2:ℝ)^(2*r+4) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r))
      < ((11:ℝ)^(r-1) * (r:ℝ)^(4*r-1)) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r)) :=
    mul_lt_mul_of_pos_right key hP
  have eL : (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ)
      ≤ (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r) :=
    mul_le_mul_of_nonneg_left hd6 (by positivity)
  have eL' : (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r)
      = (2:ℝ)^(2*r+4) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r)) := by
    rw [show 8*r+7 = (2*r+4) + (6*r+3) from by omega, pow_add]
    ring
  have eR' : ((11:ℝ)^(r-1) * (r:ℝ)^(4*r-1)) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r))
      = (2:ℝ)^3 * (11:ℝ)^(r-1) * (2*(r:ℝ)*d)^(6*r) := by
    rw [mul_pow, mul_pow]
    rw [show (r:ℝ)^(6*r) = (r:ℝ)^(4*r-1) * (r:ℝ)^(2*r+1) from by
          rw [← pow_add]; congr 1; omega]
    rw [show (2:ℝ)^(6*r+3) = (2:ℝ)^3 * (2:ℝ)^(6*r) from by
          rw [← pow_add]; congr 1; omega]
    ring
  calc (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ)
      ≤ (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r) := eL
    _ = (2:ℝ)^(2*r+4) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r)) := eL'
    _ < ((11:ℝ)^(r-1) * (r:ℝ)^(4*r-1)) * ((2:ℝ)^(6*r+3) * (r:ℝ)^(2*r+1) * (d:ℝ)^(6*r)) := step1
    _ = (2:ℝ)^3 * (11:ℝ)^(r-1) * (2*(r:ℝ)*d)^(6*r) := eR'

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E23 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The two "big" conjuncts of `split_conditions` (E2/E3 of `multiplicity_prop`). -/

set_option maxHeartbeats 2000000

namespace Work.BW

open _root_.Finset

/-- `0 < (pxi r)^n` for an integer exponent `n`. -/
lemma zpow_pxi_pos {r : ℕ} (hr : 2 ≤ r) (n : ℤ) : (0:ℝ) < (pxi r) ^ n :=
  zpow_pos (pxi_pos hr) n

lemma zpow_pxi_nonneg {r : ℕ} (n : ℤ) : (0:ℝ) ≤ (pxi r) ^ n :=
  zpow_nonneg (pxi_nonneg r) n

lemma pxi_pow_nonneg (r n : ℕ) : (0:ℝ) ≤ (pxi r)^n := pow_nonneg (pxi_nonneg r) n

lemma two_pxi_pred_nonneg {r : ℕ} : (0:ℝ) ≤ 2 * (pxi r)^(r-1) :=
  mul_nonneg (by norm_num) (pxi_pow_nonneg r (r-1))

lemma two_pxi_pred2_nonneg {r : ℕ} : (0:ℝ) ≤ 2 * (pxi r)^(r-2) :=
  mul_nonneg (by norm_num) (pxi_pow_nonneg r (r-2))

/-! ### Exponent bookkeeping -/

lemma exp6r6 (r : ℕ) : 6*r+6 = 5*r+6+r := by ring

lemma exp6r5 {r : ℕ} (hr : 2 ≤ r) : 6*r+5 = 5*r+6+(r-1) := by omega

lemma two_pow_six_r_six (r : ℕ) : (2:ℝ)^(6*r+6) = (2:ℝ)^(5*r+6) * (2:ℝ)^r := by
  rw [exp6r6 r, pow_add]

lemma two_pow_six_r_five {r : ℕ} (hr : 2 ≤ r) :
    (2:ℝ)^(6*r+5) = (2:ℝ)^(5*r+6) * (2:ℝ)^(r-1) := by
  rw [exp6r5 hr, pow_add]

/-- `11 · r · D / (2 r) = 11 D / 2`. -/
lemma eleven_rD_div_two_r {r : ℕ} (hr : 2 ≤ r) (D : ℝ) :
    (11:ℝ)*(r:ℝ)*D/(2*(r:ℝ)) = 11*D/2 := by
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [div_eq_div_iff (by positivity) (by norm_num : (2:ℝ) ≠ 0)]
  ring

/-- `∏_j ⌊D/(r d σ_j)⌋ ≤ D^r / (r^r d^r ∏σ)`. -/
lemma prod_pDj_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) :
    ∏ j : Fin r, (pDj r d σ j : ℝ)
      ≤ (pD r d σ)^r / ((r:ℝ)^r * (d:ℝ)^r * ∏ j, σ j) := by
  have hprod : (∏ j : Fin r, ((r:ℝ)*(d:ℝ)*σ j)) = ((r:ℝ)*(d:ℝ))^r * ∏ j, σ j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∏ j : Fin r, (pDj r d σ j : ℝ)
      ≤ ∏ j : Fin r, (pD r d σ / ((r:ℝ)*(d:ℝ)*σ j)) := by
    have h := prod_le_prod_of_nonneg (s := (Finset.univ : Finset (Fin r)))
        (f := fun j => (pDj r d σ j : ℝ)) (g := fun j => pD r d σ / ((r:ℝ)*(d:ℝ)*σ j))
        (fun j _ => by positivity) (fun j _ => pDj_le hr hd σ hσ j)
    simpa using h
  have h2 : ∏ j : Fin r, (pD r d σ / ((r:ℝ)*(d:ℝ)*σ j))
      = (pD r d σ)^r / ((r:ℝ)^r * (d:ℝ)^r * ∏ j, σ j) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hprod, mul_pow]
  exact le_of_le_of_eq h1 h2

/-- The `E2` exclusion inequality (with the floors in place of `halfSplit`). -/
lemma E2_ineq {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d : ℝ) ≤ σ j) :
    ((r + 1).factorial : ℝ) * ∏ i, calD r d h σ i <
      ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℝ) + 1) *
        ((⌊calT r d σ / (2*(r:ℝ))⌋₊ + r).choose r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : 1 ≤ r := by omega
  have hrpos : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hhpos : (0:ℝ) < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hσpos : ∀ j, 0 < σ j := by
    intro j
    have h1 : (0:ℝ) < 1/(d:ℝ) := by positivity
    linarith [hσ j]
  have hPpos : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσpos j)
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hLpos : 0 < Real.log (2*(r:ℝ)*d) := log_2rd_pos hr hd
  -- the product identity
  have hprod0 : ∏ i : Fin (r+1), calD r d h σ i
      = (h:ℝ) * ((pD0 r d σ : ℝ) + 1)
        * ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d)) := by
    have hsucc : ∏ i : Fin r, calD r d h σ i.succ
        = ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d)) :=
      Finset.prod_congr rfl (fun j _ => calD_succ r d h σ j)
    calc ∏ i : Fin (r+1), calD r d h σ i
        = calD r d h σ 0 * ∏ i : Fin r, calD r d h σ i.succ :=
          Fin.prod_univ_succ (calD r d h σ)
      _ = (h:ℝ) * ((pD0 r d σ : ℝ) + 1) * ∏ i : Fin r, calD r d h σ i.succ := by
          rw [calD_zero]
      _ = (h:ℝ) * ((pD0 r d σ : ℝ) + 1)
            * ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d)) := by rw [hsucc]
  -- `D₀ + 1 ≤ r D / log (2 r d)`
  have hD0b : (pD0 r d σ : ℝ) + 1 ≤ (r:ℝ) * pD r d σ / Real.log (2*(r:ℝ)*d) := by
    have h2L : (0:ℝ) < 2 * Real.log (2*(r:ℝ)*d) := by linarith
    have h1 : (pD0 r d σ : ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2*(r:ℝ)*d)) :=
      Nat.floor_le (by positivity)
    have hone : (1:ℝ) ≤ (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) := by
      have a1 : (1:ℝ) ≤ (r:ℝ)^(r+1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
      have a2 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
      have a3 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      calc (1:ℝ) = 1*1*1 := by norm_num
        _ ≤ (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * (d:ℝ) :=
            mul_le_mul (mul_le_mul a1 a2 (by norm_num) (by positivity)) a3
              (by norm_num) (by positivity)
    have hDl := pD_low hr hd σ hσ
    have h3 : 2*Real.log (2*(r:ℝ)*d) * ((r:ℝ)^(r+1)*(32:ℝ)^(r+1)*(d:ℝ))
        = (r:ℝ)*(2*(r:ℝ)^r*(32:ℝ)^(r+1)*(d:ℝ)*Real.log (2*(r:ℝ)*d)) := by
      rw [show (r:ℝ)^(r+1) = (r:ℝ)^r * (r:ℝ) by rw [pow_succ]]
      ring
    have h4 : (2:ℝ)*Real.log (2*(r:ℝ)*d) ≤ (r:ℝ) * pD r d σ := by
      calc (2:ℝ)*Real.log (2*(r:ℝ)*d) = 2*Real.log (2*(r:ℝ)*d) * 1 := by ring
        _ ≤ 2*Real.log (2*(r:ℝ)*d) * ((r:ℝ)^(r+1)*(32:ℝ)^(r+1)*(d:ℝ)) :=
            mul_le_mul_of_nonneg_left hone (by positivity)
        _ = (r:ℝ)*(2*(r:ℝ)^r*(32:ℝ)^(r+1)*(d:ℝ)*Real.log (2*(r:ℝ)*d)) := h3
        _ ≤ (r:ℝ)*pD r d σ := mul_le_mul_of_nonneg_left hDl (le_of_lt hrpos)
    have h2 : (1:ℝ) ≤ (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d)) := by
      rw [le_div_iff₀ h2L]
      linarith
    have h5 : (pD0 r d σ : ℝ) + 1
        ≤ (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d))
          + (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d)) := by linarith
    have he : (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d))
        + (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d))
        = (r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d) := by
      have h : (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d))
          + (r:ℝ)*pD r d σ/(2*Real.log (2*(r:ℝ)*d))
          = (2*((r:ℝ)*pD r d σ))/(2*Real.log (2*(r:ℝ)*d)) := by ring
      rw [h]
      rw [div_eq_div_iff (by positivity) (ne_of_gt hLpos)]
      ring
    linarith
  -- the `pD`-product bound and the `D`-division identity
  have hprodb := prod_pDj_le hr hd σ hσ
  have hkey := split_E23_Ddiv hr1 hd σ hPpos
  have hDr : (pD r d σ)^r = (pD r d σ)^(r-1) * pD r d σ := by
    rw [← pow_succ (pD r d σ) (r-1), Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hDr' : (pD r d σ)^r = pD r d σ * (pD r d σ)^(r-1) := by rw [hDr, mul_comm]
  have hDr2 : (pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j))
      = (pD r d σ)^(r-1) * (Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ))) := by
    rw [hDr]
    rw [show (pD r d σ)^(r-1) * pD r d σ / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j))
          = (pD r d σ)^(r-1) * (pD r d σ / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j))) by ring]
    rw [hkey]
  -- the product of the `𝒟_j` as a product of quotients
  have hprodform2 : ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d))
      ≤ (pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j)) / (2:ℝ)^(pI r d * r) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    exact div_le_div_of_nonneg_right hprodb (by positivity)
  -- `(r+1)! ∏ 𝒟_i ≤ X₂`
  have hA2 : ((r+1).factorial : ℝ) * ∏ i : Fin (r+1), calD r d h σ i
      ≤ ((r+1).factorial : ℝ) * (h:ℝ) * (r:ℝ) * (2:ℝ)^(5*r+6) * (d:ℝ) * (pD r d σ)^r
        / (2:ℝ)^((pI r d) * r) := by
    rw [hprod0]
    have hstep : (h:ℝ) * ((pD0 r d σ : ℝ) + 1)
          * (∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d)))
        ≤ (h:ℝ) * ((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
          * ((pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j)) / (2:ℝ)^(pI r d * r)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hD0b (le_of_lt hhpos)
      · exact hprodform2
      · positivity
      · positivity
    have hnum : (h:ℝ) * ((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
          * ((pD r d σ)^(r-1) * (Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ))))
        = (h:ℝ) * (r:ℝ) * ((2:ℝ)^(5*r+6)*(d:ℝ)) * (pD r d σ)^r := by
      calc (h:ℝ) * ((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
            * ((pD r d σ)^(r-1) * (Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ))))
          = (h:ℝ) * (((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
              * (Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ)))) * (pD r d σ)^(r-1) := by ring
        _ = (h:ℝ) * (((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d)
              * Real.log (2*(r:ℝ)*d)) * ((2:ℝ)^(5*r+6)*(d:ℝ))) * (pD r d σ)^(r-1) := by ring
        _ = (h:ℝ) * ((r:ℝ)*pD r d σ * ((2:ℝ)^(5*r+6)*(d:ℝ))) * (pD r d σ)^(r-1) := by
              rw [div_mul_cancel₀ ((r:ℝ)*pD r d σ) (ne_of_gt hLpos)]
        _ = (h:ℝ) * (r:ℝ) * ((2:ℝ)^(5*r+6)*(d:ℝ)) * (pD r d σ)^r := by
              rw [show (h:ℝ) * ((r:ℝ)*pD r d σ * ((2:ℝ)^(5*r+6)*(d:ℝ))) * (pD r d σ)^(r-1)
                    = (h:ℝ) * (r:ℝ) * ((2:ℝ)^(5*r+6)*(d:ℝ))
                      * (pD r d σ * (pD r d σ)^(r-1)) by ring,
                  ← hDr']
    calc ((r+1).factorial : ℝ) * ((h:ℝ) * ((pD0 r d σ : ℝ) + 1)
            * (∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d))))
        ≤ ((r+1).factorial : ℝ) * ((h:ℝ) * ((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
            * ((pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j)) / (2:ℝ)^(pI r d * r))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((r+1).factorial : ℝ) * (h:ℝ) * (r:ℝ) * (2:ℝ)^(5*r+6) * (d:ℝ) * (pD r d σ)^r
            / (2:ℝ)^((pI r d) * r) := by
          rw [hDr2]
          rw [show ((r+1).factorial : ℝ) * ((h:ℝ) * ((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
                * ((pD r d σ)^(r-1) * (Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ)))
                    / (2:ℝ)^(pI r d * r)))
              = (((r+1).factorial : ℝ) * ((h:ℝ) * ((r:ℝ)*pD r d σ/Real.log (2*(r:ℝ)*d))
                  * ((pD r d σ)^(r-1) * (Real.log (2*(r:ℝ)*d)
                      * ((2:ℝ)^(5*r+6)*(d:ℝ))))))
                / (2:ℝ)^(pI r d * r) by ring]
          congr 1
          rw [hnum]
          ring
  -- the numerical star condition
  have hstar2 : ((r+1).factorial : ℝ) * (r.factorial : ℝ) * (r:ℝ) * (2:ℝ)^(6*r+6)
      < (2:ℝ)^4 * (11:ℝ)^r *
          ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^(r * (r * pI r d + 1))
            * (2:ℝ)^(r * pI r d)) := by
    have hpow : (2*(r:ℝ)*d)^(6*r) ≤ (2 * (pxi r)^(r-1))^(r * pI r d) := by
      have h115 : (2*(r:ℝ)*d)^6 ≤ (1.15:ℝ)^(pI r d) := split_E23_pow115 hr hd
      have h2ξ : (1.15:ℝ) ≤ 2 * (pxi r)^(r-1) := split_E23_two_pxi_ge hr
      calc (2*(r:ℝ)*d)^(6*r) = ((2*(r:ℝ)*d)^6)^r := by rw [← pow_mul]
        _ ≤ ((1.15:ℝ)^(pI r d))^r := pow_le_pow_left₀ (by positivity) h115 r
        _ = (1.15:ℝ)^(r * pI r d) := by rw [← pow_mul, Nat.mul_comm (pI r d) r]
        _ ≤ (2 * (pxi r)^(r-1))^(r * pI r d) := pow_le_pow_left₀ (by norm_num) h2ξ _
    have hgle : (2*(r:ℝ)*d)^(6*r) ≤ 2 * ((pxi r)^r * (2 * (pxi r)^(r-1))^(r * pI r d)) := by
      have h2ξr : (1:ℝ) ≤ 2*(pxi r)^r := one_le_two_mul_pxi_pow hr
      have hBnn : (0:ℝ) ≤ (2 * (pxi r)^(r-1))^(r * pI r d) :=
        pow_nonneg two_pxi_pred_nonneg _
      calc (2*(r:ℝ)*d)^(6*r) ≤ (2 * (pxi r)^(r-1))^(r * pI r d) := hpow
        _ ≤ (2 * (pxi r)^(r-1))^(r * pI r d) * (2 * (pxi r)^r) :=
            le_mul_of_one_le_right hBnn h2ξr
        _ = 2 * ((pxi r)^r * (2 * (pxi r)^(r-1))^(r * pI r d)) := by ring
    have hfin : (2:ℝ)^3 * (11:ℝ)^r * (2*(r:ℝ)*d)^(6*r)
        ≤ (2:ℝ)^4 * (11:ℝ)^r *
          ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^(r * (r * pI r d + 1))
            * (2:ℝ)^(r * pI r d)) := by
      rw [split_E23_zpow1 hr]
      calc (2:ℝ)^3 * (11:ℝ)^r * (2*(r:ℝ)*d)^(6*r)
          ≤ (2:ℝ)^3 * (11:ℝ)^r
              * (2 * ((pxi r)^r * (2 * (pxi r)^(r-1))^(r * pI r d))) :=
            mul_le_mul_of_nonneg_left hgle (by positivity)
        _ = (2:ℝ)^4 * (11:ℝ)^r
              * ((pxi r)^r * (2 * (pxi r)^(r-1))^(r * pI r d)) := by ring
    have hnum := split_E23_numE2 hr hd
    have hfac := split_E23_facE2 r hr
    linarith [hfac, hnum, hfin]
  -- the comparison
  have hcmp2 : ((r+1).factorial : ℝ) * (h:ℝ) * (r:ℝ) * (2:ℝ)^(5*r+6) * (d:ℝ) * (pD r d σ)^r
        / (2:ℝ)^((pI r d) * r)
      < (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
        * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^r
            / (r.factorial:ℝ)) := by
    have hrf : (0:ℝ) < (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
    have hq : (0:ℝ) < (h:ℝ)*(d:ℝ)*(pD r d σ)^r
        / ((2:ℝ)^(r*pI r d + r) * (r.factorial:ℝ)) := by positivity
    have hlt := mul_lt_mul_of_pos_right hstar2 hq
    have e1 : ((r+1).factorial : ℝ) * (h:ℝ) * (r:ℝ) * (2:ℝ)^(5*r+6) * (d:ℝ)
          * (pD r d σ)^r / (2:ℝ)^((pI r d)*r)
        = (((r+1).factorial : ℝ) * (r.factorial:ℝ) * (r:ℝ) * (2:ℝ)^(6*r+6))
          * ((h:ℝ)*(d:ℝ)*(pD r d σ)^r
              / ((2:ℝ)^(r*pI r d + r) * (r.factorial:ℝ))) := by
      rw [two_pow_six_r_six r,
        show (2:ℝ)^(r*pI r d + r) = (2:ℝ)^(r*pI r d) * (2:ℝ)^r by rw [pow_add],
        show (2:ℝ)^((pI r d)*r) = (2:ℝ)^(r*pI r d) by rw [Nat.mul_comm (pI r d) r]]
      field_simp <;> ring
    have e2 : (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
          * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^r
              / (r.factorial:ℝ))
        = ((2:ℝ)^4 * (11:ℝ)^r *
            ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^(r * (r * pI r d + 1))
              * (2:ℝ)^(r * pI r d)))
          * ((h:ℝ)*(d:ℝ)*(pD r d σ)^r
              / ((2:ℝ)^(r*pI r d + r) * (r.factorial:ℝ))) := by
      rw [mul_pow]
      rw [show ((pxi r)^(r*pI r d + 1))^r = (pxi r)^(r * (r*pI r d + 1)) by
            rw [← pow_mul, Nat.mul_comm (r*pI r d + 1) r],
        show (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))^r = (11:ℝ)^r * (pD r d σ)^r / (2:ℝ)^r by
          rw [eleven_rD_div_two_r hr (pD r d σ), div_pow, mul_pow],
        show (16:ℝ) = (2:ℝ)^4 by norm_num,
        show (2:ℝ)^(r*pI r d + r) = (2:ℝ)^(r*pI r d) * (2:ℝ)^r by rw [pow_add]]
      field_simp <;> ring
    rw [← e1, ← e2] at hlt
    exact hlt
  -- the lower bound `LB₂`
  have hbase_nn : (0:ℝ) ≤ (pxi r)^(r*pI r d + 1)
      * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))) :=
    mul_nonneg (pow_nonneg (pxi_nonneg r) _) (by positivity)
  have hTmain : (pxi r)^(r * pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))
      ≤ calT r d σ / (2*(r:ℝ)) := by
    rw [calT_eq]
    rw [show pxi r * (pxi r)^(r*pI r d) * (pT r d σ : ℝ) / (2*(r:ℝ))
          = ((pxi r)^(r*pI r d + 1) * (pT r d σ : ℝ)) / (2*(r:ℝ)) by
        rw [show pxi r * (pxi r)^(r*pI r d) = (pxi r)^(r*pI r d + 1) by
              rw [mul_comm (pxi r) ((pxi r)^(r*pI r d)), ← pow_succ]]]
    rw [show (pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))
          = ((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)))/(2*(r:ℝ)) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pT_ge hr hd σ hσ) (pow_nonneg (pxi_nonneg r) _))
      (by positivity)
  have hCbound : ((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^r
        / (r.factorial : ℝ)
      ≤ ((⌊calT r d σ/(2*(r:ℝ))⌋₊ + r).choose r : ℝ) := by
    have h1 : (pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))
        ≤ ((⌊calT r d σ/(2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
      le_trans hTmain (le_of_lt (Nat.lt_floor_add_one _))
    calc ((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^r
          / (r.factorial : ℝ)
        ≤ (((⌊calT r d σ/(2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1)^r / (r.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase_nn h1 r) (by positivity)
      _ ≤ ((⌊calT r d σ/(2*(r:ℝ))⌋₊ + r).choose r : ℝ) := by
          simpa using choose_lower (⌊calT r d σ/(2*(r:ℝ))⌋₊) r
  have hLB2 : (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
        * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^r
            / (r.factorial : ℝ))
      ≤ ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℝ) + 1)
        * ((⌊calT r d σ / (2*(r:ℝ))⌋₊ + r).choose r : ℝ) := by
    have hSmain := calS_div_two_r (r := r) (d := d) (h := h) hr0
    have h1 : (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
        ≤ ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1 := by
      rw [← hSmain]
      exact le_of_lt (Nat.lt_floor_add_one _)
    have h4 : (0:ℝ) ≤ ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1 := by positivity
    have hc : (0:ℝ) ≤ ((pxi r)^(r*pI r d + 1)
        * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^r / (r.factorial : ℝ) :=
      div_nonneg (pow_nonneg hbase_nn _) (by positivity)
    exact mul_le_mul h1 hCbound hc h4
  exact lt_of_le_of_lt hA2 (lt_of_lt_of_le hcmp2 hLB2)

/-- The `E3` exclusion inequality (with the floors in place of `halfSplit`). -/
lemma E3_ineq {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d : ℝ) ≤ σ j) :
    ((r + 1).factorial : ℝ) * ∏ i : Fin r, calD r d h σ i.succ <
      ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℝ) + 1) *
        ((⌊calT r d σ / (2*(r:ℝ))⌋₊ + (r - 1)).choose (r - 1) : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : 1 ≤ r := by omega
  have hrpos : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hhpos : (0:ℝ) < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hh1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hσpos : ∀ j, 0 < σ j := by
    intro j
    have h1 : (0:ℝ) < 1/(d:ℝ) := by positivity
    linarith [hσ j]
  have hPpos : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσpos j)
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hLpos : 0 < Real.log (2*(r:ℝ)*d) := log_2rd_pos hr hd
  have hprodb := prod_pDj_le hr hd σ hσ
  have hkey := split_E23_Ddiv hr1 hd σ hPpos
  have hDr : (pD r d σ)^r = (pD r d σ)^(r-1) * pD r d σ := by
    rw [← pow_succ (pD r d σ) (r-1), Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hDr2 : (pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j))
      = (pD r d σ)^(r-1) * (Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(5*r+6)*(d:ℝ))) := by
    rw [hDr]
    rw [show (pD r d σ)^(r-1) * pD r d σ / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j))
          = (pD r d σ)^(r-1) * (pD r d σ / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j))) by ring]
    rw [hkey]
  have hprodform2 : ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d))
      ≤ (pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j)) / (2:ℝ)^(pI r d * r) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    exact div_le_div_of_nonneg_right hprodb (by positivity)
  -- `(r+1)! ∏_{j} 𝒟_{j+1} ≤ X₃`
  have hA3 : ((r+1).factorial : ℝ) * ∏ i : Fin r, calD r d h σ i.succ
      ≤ ((r+1).factorial : ℝ) * (pD r d σ)^(r-1) * (2:ℝ)^(5*r+6)
          * Real.log (2*(r:ℝ)*d) * (d:ℝ) / (2:ℝ)^((pI r d) * r) := by
    rw [show (∏ i : Fin r, calD r d h σ i.succ)
          = ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d)) from
        Finset.prod_congr rfl (fun j _ => calD_succ r d h σ j)]
    calc ((r+1).factorial : ℝ) * ∏ j : Fin r, ((pDj r d σ j : ℝ) / (2:ℝ)^(pI r d))
        ≤ ((r+1).factorial : ℝ)
            * ((pD r d σ)^r / ((r:ℝ)^r*(d:ℝ)^r*(∏ j, σ j)) / (2:ℝ)^(pI r d * r)) :=
          mul_le_mul_of_nonneg_left hprodform2 (by positivity)
      _ = ((r+1).factorial : ℝ) * (pD r d σ)^(r-1) * (2:ℝ)^(5*r+6)
            * Real.log (2*(r:ℝ)*d) * (d:ℝ) / (2:ℝ)^((pI r d) * r) := by
          rw [hDr2]
          ring
  -- the numerical star condition
  have hstar3 : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5)
        * Real.log (2*(r:ℝ)*d)
      < (2:ℝ)^4 * (11:ℝ)^(r-1) *
          ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1))
            * (2:ℝ)^(r * pI r d)) := by
    have hpow3 : (2*(r:ℝ)*d)^(6*r)
        ≤ 2 * ((pxi r)^(r-1) * (2 * (pxi r)^(r-2))^(r * pI r d)) := by
      have hbase : (1.15:ℝ) ≤ 2 * (pxi r)^(r-2) := by
        have h1 : (pxi r)^(r-1) ≤ (pxi r)^(r-2) :=
          pow_le_pow_of_le_one (pxi_nonneg r) (pxi_le_one r) (by omega : r-2 ≤ r-1)
        linarith [split_E23_two_pxi_ge hr, h1]
      have h115 : (2*(r:ℝ)*d)^6 ≤ (1.15:ℝ)^(pI r d) := split_E23_pow115 hr hd
      have h3 : (2*(r:ℝ)*d)^(6*r) ≤ (2*(pxi r)^(r-2))^(r*pI r d) := by
        calc (2*(r:ℝ)*d)^(6*r) = ((2*(r:ℝ)*d)^6)^r := by rw [← pow_mul]
          _ ≤ ((1.15:ℝ)^(pI r d))^r := pow_le_pow_left₀ (by positivity) h115 r
          _ = (1.15:ℝ)^(r*pI r d) := by rw [← pow_mul, Nat.mul_comm (pI r d) r]
          _ ≤ (2*(pxi r)^(r-2))^(r*pI r d) := pow_le_pow_left₀ (by norm_num) hbase _
      have h4 : (1:ℝ) ≤ 2*(pxi r)^(r-1) := one_le_two_mul_pxi_pow_pred hr
      have hBnn : (0:ℝ) ≤ (2*(pxi r)^(r-2))^(r*pI r d) :=
        pow_nonneg two_pxi_pred2_nonneg _
      calc (2*(r:ℝ)*d)^(6*r) ≤ (2*(pxi r)^(r-2))^(r*pI r d) := h3
        _ ≤ (2*(pxi r)^(r-2))^(r*pI r d) * (2*(pxi r)^(r-1)) :=
            le_mul_of_one_le_right hBnn h4
        _ = 2 * ((pxi r)^(r-1) * (2 * (pxi r)^(r-2))^(r * pI r d)) := by ring
    have hL : Real.log (2*(r:ℝ)*d) ≤ 2*(r:ℝ)*d := by
      have := split_E23_log2rd hr hd
      linarith
    have hfac := split_E23_facE3 r d hr
    have hLHS : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5)
          * Real.log (2*(r:ℝ)*d)
        ≤ (2:ℝ)^(8*r+7) * (r:ℝ)^(2*r+1) * (d:ℝ) := by
      have h1 : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5)
            * Real.log (2*(r:ℝ)*d)
          ≤ ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5)
            * (2*(r:ℝ)*d) := mul_le_mul_of_nonneg_left hL (by positivity)
      linarith [h1, hfac]
    have hRHS : (2:ℝ)^3 * (11:ℝ)^(r-1) * (2*(r:ℝ)*d)^(6*r)
        ≤ (2:ℝ)^4 * (11:ℝ)^(r-1) *
          ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1))
            * (2:ℝ)^(r * pI r d)) := by
      rw [split_E23_zpow2 hr]
      have h11 : (0:ℝ) < (11:ℝ)^(r-1) := by positivity
      have h := mul_le_mul_of_nonneg_left hpow3 (le_of_lt h11)
      calc (2:ℝ)^3 * (11:ℝ)^(r-1) * (2*(r:ℝ)*d)^(6*r)
          = (2:ℝ)^3 * ((11:ℝ)^(r-1) * (2*(r:ℝ)*d)^(6*r)) := by ring
        _ ≤ (2:ℝ)^3 * ((11:ℝ)^(r-1)
              * (2 * ((pxi r)^(r-1) * (2 * (pxi r)^(r-2))^(r * pI r d)))) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = (2:ℝ)^4 * (11:ℝ)^(r-1)
              * ((pxi r)^(r-1) * (2 * (pxi r)^(r-2))^(r * pI r d)) := by ring
    have hnum := split_E23_numE3 hr hd
    linarith [hLHS, hnum, hRHS]
  -- the comparison: `X₃ < LB₃`, via the positive multiplier `P = 2^N (r-1)! / (d D^{r-1})`
  have hcmp3 : ((r+1).factorial : ℝ) * (pD r d σ)^(r-1) * (2:ℝ)^(5*r+6)
        * Real.log (2*(r:ℝ)*d) * (d:ℝ) / (2:ℝ)^((pI r d) * r)
      < (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
        * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1)
            / ((r-1).factorial : ℝ)) := by
    have hPpos : (0:ℝ) < (2:ℝ)^(r*pI r d) * ((r-1).factorial : ℝ)
        / ((d:ℝ)*(pD r d σ)^(r-1)) := by positivity
    -- `a < b₀`, where `b₀ = H₃ / 2^{r-1}`
    have hab : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(5*r+6)
          * Real.log (2*(r:ℝ)*d)
        < ((2:ℝ)^4 * (11:ℝ)^(r-1)
            * ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1))
              * (2:ℝ)^(r * pI r d))) / (2:ℝ)^(r-1) := by
      have hK2 : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(6*r+5)
            * Real.log (2*(r:ℝ)*d) / (2:ℝ)^(r-1)
          = ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(5*r+6)
            * Real.log (2*(r:ℝ)*d) := by
        rw [exp6r5 hr, pow_add]
        rw [show ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ)
              * ((2:ℝ)^(5*r+6) * (2:ℝ)^(r-1)) * Real.log (2*(r:ℝ)*d) / (2:ℝ)^(r-1)
            = ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(5*r+6)
              * Real.log (2*(r:ℝ)*d) * ((2:ℝ)^(r-1) / (2:ℝ)^(r-1)) by ring]
        rw [div_self (by positivity : (2:ℝ)^(r-1) ≠ 0), mul_one]
      have h1 := div_lt_div_of_pos_right hstar3 (by positivity : (0:ℝ) < (2:ℝ)^(r-1))
      rw [hK2] at h1
      exact h1
    have hb₀nn : (0:ℝ) ≤ ((2:ℝ)^4 * (11:ℝ)^(r-1)
            * ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1))
              * (2:ℝ)^(r * pI r d))) / (2:ℝ)^(r-1) := by
      have h1 : (0:ℝ) ≤ (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) := zpow_pxi_nonneg _
      have h2 : (0:ℝ) ≤ (pxi r)^((r * pI r d + 1) * (r-1)) := pxi_pow_nonneg r _
      positivity
    have hab' : ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(5*r+6)
          * Real.log (2*(r:ℝ)*d)
        < (((2:ℝ)^4 * (11:ℝ)^(r-1)
            * ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1))
              * (2:ℝ)^(r * pI r d))) / (2:ℝ)^(r-1)) * (h:ℝ) :=
      lt_of_lt_of_le hab (le_mul_of_one_le_right hb₀nn hh1)
    -- the two product identities
    have hAP : (((r+1).factorial : ℝ) * (pD r d σ)^(r-1) * (2:ℝ)^(5*r+6)
          * Real.log (2*(r:ℝ)*d) * (d:ℝ) / (2:ℝ)^((pI r d) * r))
        * ((2:ℝ)^(r*pI r d) * ((r-1).factorial : ℝ) / ((d:ℝ)*(pD r d σ)^(r-1)))
        = ((r+1).factorial : ℝ) * ((r-1).factorial : ℝ) * (2:ℝ)^(5*r+6)
          * Real.log (2*(r:ℝ)*d) := by
      field_simp <;> ring
    have hBP : ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
          * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1)
              / ((r-1).factorial : ℝ)))
        * ((2:ℝ)^(r*pI r d) * ((r-1).factorial : ℝ) / ((d:ℝ)*(pD r d σ)^(r-1)))
        = (((2:ℝ)^4 * (11:ℝ)^(r-1)
            * ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (pxi r)^((r * pI r d + 1) * (r-1))
              * (2:ℝ)^(r * pI r d))) / (2:ℝ)^(r-1)) * (h:ℝ) := by
      rw [mul_pow]
      rw [show ((pxi r)^(r*pI r d + 1))^(r-1) = (pxi r)^((r*pI r d + 1) * (r-1)) by
            rw [pow_mul],
        show (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))^(r-1)
              = (11:ℝ)^(r-1) * (pD r d σ)^(r-1) / (2:ℝ)^(r-1) by
          rw [eleven_rD_div_two_r hr (pD r d σ), div_pow, mul_pow]]
      field_simp <;> ring
    have hlt : (((r+1).factorial : ℝ) * (pD r d σ)^(r-1) * (2:ℝ)^(5*r+6)
          * Real.log (2*(r:ℝ)*d) * (d:ℝ) / (2:ℝ)^((pI r d) * r))
        * ((2:ℝ)^(r*pI r d) * ((r-1).factorial : ℝ) / ((d:ℝ)*(pD r d σ)^(r-1)))
      < ((pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
          * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1)
              / ((r-1).factorial : ℝ)))
        * ((2:ℝ)^(r*pI r d) * ((r-1).factorial : ℝ) / ((d:ℝ)*(pD r d σ)^(r-1))) := by
      rw [hAP, hBP]
      exact hab'
    exact lt_of_mul_lt_mul_right hlt (le_of_lt hPpos)
  -- the lower bound `LB₃`
  have hbase_nn : (0:ℝ) ≤ (pxi r)^(r*pI r d + 1)
      * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))) :=
    mul_nonneg (pow_nonneg (pxi_nonneg r) _) (by positivity)
  have hTmain : (pxi r)^(r * pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))
      ≤ calT r d σ / (2*(r:ℝ)) := by
    rw [calT_eq]
    rw [show pxi r * (pxi r)^(r*pI r d) * (pT r d σ : ℝ) / (2*(r:ℝ))
          = ((pxi r)^(r*pI r d + 1) * (pT r d σ : ℝ)) / (2*(r:ℝ)) by
        rw [show pxi r * (pxi r)^(r*pI r d) = (pxi r)^(r*pI r d + 1) by
              rw [mul_comm (pxi r) ((pxi r)^(r*pI r d)), ← pow_succ]]]
    rw [show (pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))
          = ((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)))/(2*(r:ℝ)) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pT_ge hr hd σ hσ) (pow_nonneg (pxi_nonneg r) _))
      (by positivity)
  have hCbound : ((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1)
        / ((r-1).factorial : ℝ)
      ≤ ((⌊calT r d σ/(2*(r:ℝ))⌋₊ + (r-1)).choose (r-1) : ℝ) := by
    have h1 : (pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ)))
        ≤ ((⌊calT r d σ/(2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
      le_trans hTmain (le_of_lt (Nat.lt_floor_add_one _))
    calc ((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1)
          / ((r-1).factorial : ℝ)
        ≤ (((⌊calT r d σ/(2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1)^(r-1) / ((r-1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase_nn h1 (r-1)) (by positivity)
      _ ≤ ((⌊calT r d σ/(2*(r:ℝ))⌋₊ + (r-1)).choose (r-1) : ℝ) := by
          simpa using choose_lower (⌊calT r d σ/(2*(r:ℝ))⌋₊) (r-1)
  have hLB3 : (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
        * (((pxi r)^(r*pI r d + 1) * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1)
            / ((r-1).factorial : ℝ))
      ≤ ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℝ) + 1)
        * ((⌊calT r d σ / (2*(r:ℝ))⌋₊ + (r-1)).choose (r-1) : ℝ) := by
    have hSmain := calS_div_two_r (r := r) (d := d) (h := h) hr0
    have h1 : (pxi r)^(-(((r * pI r d) : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ))
        ≤ ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1 := by
      rw [← hSmain]
      exact le_of_lt (Nat.lt_floor_add_one _)
    have h4 : (0:ℝ) ≤ ((⌊calS r d h / (2*(r:ℝ))⌋₊ : ℕ) : ℝ) + 1 := by positivity
    have hc : (0:ℝ) ≤ ((pxi r)^(r*pI r d + 1)
        * (11*(r:ℝ)*(pD r d σ)/(2*(r:ℝ))))^(r-1) / ((r-1).factorial : ℝ) :=
      div_nonneg (pow_nonneg hbase_nn _) (by positivity)
    exact mul_le_mul h1 hCbound hc h4
  exact lt_of_le_of_lt hA3 (lt_of_lt_of_le hcmp3 hLB3)

theorem split_E23 {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d : ℝ) ≤ σ j) :
    ((r + 1).factorial : ℝ) * ∏ i, calD r d h σ i <
      ((halfSplit r (calS r d h) r : ℝ) + 1) *
        ((halfSplit r (calT r d σ) r + r).choose r : ℝ) ∧
    ((r + 1).factorial : ℝ) * ∏ i : Fin r, calD r d h σ i.succ <
      ((halfSplit r (calS r d h) (r - 1) : ℝ) + 1) *
        ((halfSplit r (calT r d σ) (r - 1) + (r - 1)).choose (r - 1) : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hr10 : r - 1 ≠ 0 := by omega
  constructor
  · rw [halfSplit_ne_zero hr0 (calS r d h), halfSplit_ne_zero hr0 (calT r d σ)]
    simpa using E2_ineq hr hd hh σ hσ
  · rw [halfSplit_ne_zero hr10 (calS r d h), halfSplit_ne_zero hr10 (calT r d σ)]
    simpa using E3_ineq hr hd hh σ hσ

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E1_case0 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Condition (E1) of the half split at `m = 0`, `e = e₀`:

  `(r+1) · 𝒟₀ < (𝒮/2) · (𝒯/2)`.

Writing `D = pD r d σ`, `I = pI r d`, `ξ = pxi r` and `L = log(2rd)`, the two sides are

  `(r+1) 𝒟₀ = (r+1) h (D₀+1)`,   `(𝒮/2)(𝒯/2) = 8 r d h ξ T`,

and the numerical core is

  `(r+1)(D₀+1) ≤ (r+1)(rD/(2L) + 1) ≤ rD (3(r+1)/8 + 3/2) < 61.6 r² d D ≤ 8 r d ξ T`,

where `D₀ ≤ rD/(2L)` (`pD0_le`), `1 ≤ D` (`pD_ge_one`), `L ≥ 4/3` (`log_2rd_ge`),
`ξ ≥ 0.7` (`pxi_ge`) and `T ≥ 11 r D` (`pT_ge`). -/
theorem split_E1_case0 {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    ((r : ℝ) + 1) * calD r d h σ 0 < (calS r d h / 2) * (calT r d σ / 2) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hr)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hD1 : 1 ≤ pD r d σ := pD_ge_one hr hd σ hσ
  have hLpos : 0 < Real.log (2*r*d) := log_2rd_pos hr hd
  have hLge : (4:ℝ)/3 ≤ Real.log (2*r*d) := log_2rd_ge hr hd
  have hξpos : 0 < pxi r := pxi_pos hr
  have hξge : (0.7:ℝ) ≤ pxi r := pxi_ge hr
  have hTge : 11 * (r:ℝ) * pD r d σ ≤ (pT r d σ : ℝ) := pT_ge hr hd σ hσ
  have hD0le : (pD0 r d σ : ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)) :=
    pD0_le hr hd σ hσ
  -- numerical core, after dividing by `h`
  have hmain : ((r:ℝ)+1) * ((pD0 r d σ : ℝ)+1)
      < 8 * (r:ℝ) * (d:ℝ) * pxi r * (pT r d σ : ℝ) := by
    have hinv : (1:ℝ)/(2*Real.log (2*r*d)) ≤ 3/8 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hLge]
    have hA : (r:ℝ) * pD r d σ / (2*Real.log (2*r*d)) ≤ (r:ℝ)*pD r d σ*(3/8) := by
      rw [div_eq_mul_inv]
      rw [one_div] at hinv
      exact mul_le_mul_of_nonneg_left hinv (le_of_lt (mul_pos hr0 hDpos))
    have hB : ((r:ℝ)+1) ≤ 3/2 * ((r:ℝ)*pD r d σ) := by
      nlinarith [hr2, hD1, hr0, hDpos.le]
    have hC : 61.6 * (r:ℝ)^2 * (d:ℝ) * pD r d σ
        ≤ 8 * (r:ℝ) * (d:ℝ) * pxi r * (pT r d σ : ℝ) := by
      have ha : 8 * (r:ℝ) * (d:ℝ) * 0.7 * (11 * (r:ℝ) * pD r d σ)
          ≤ 8 * (r:ℝ) * (d:ℝ) * 0.7 * (pT r d σ : ℝ) :=
        mul_le_mul_of_nonneg_left hTge (by positivity)
      have hb : 8 * (r:ℝ) * (d:ℝ) * 0.7 * (pT r d σ : ℝ)
          ≤ 8 * (r:ℝ) * (d:ℝ) * pxi r * (pT r d σ : ℝ) := by
        have := mul_le_mul_of_nonneg_right hξge
          (by positivity : (0:ℝ) ≤ 8 * (r:ℝ) * (d:ℝ) * (pT r d σ : ℝ))
        nlinarith [this]
      have h2 : 61.6 * (r:ℝ)^2 * (d:ℝ) * pD r d σ
          = 8 * (r:ℝ) * (d:ℝ) * 0.7 * (11 * (r:ℝ) * pD r d σ) := by ring
      linarith [ha, hb, h2]
    have hD' : 3*((r:ℝ)+1)/8 + 3/2 < 61.6 * (r:ℝ) * (d:ℝ) := by nlinarith [hr2, hd1]
    have hpos : 0 < (r:ℝ) * pD r d σ := mul_pos hr0 hDpos
    have s1 : ((r:ℝ)+1) * ((pD0 r d σ : ℝ)+1)
        ≤ ((r:ℝ)+1) * ((r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have s2 : ((r:ℝ)+1) * ((r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1)
        ≤ ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8 + 3/2) := by
      have h1 : ((r:ℝ)+1) * ((r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1)
          ≤ ((r:ℝ)+1) * ((r:ℝ)*pD r d σ*(3/8) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : ((r:ℝ)+1) * ((r:ℝ)*pD r d σ*(3/8) + 1)
          = ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8) + ((r:ℝ)+1) := by ring
      have h3 : ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8) + ((r:ℝ)+1)
          ≤ ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8) + 3/2*((r:ℝ)*pD r d σ) := by
        linarith [hB]
      have h4 : ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8) + 3/2*((r:ℝ)*pD r d σ)
          = ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8 + 3/2) := by ring
      linarith [h1, h2, h3, h4]
    have s3 : ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8 + 3/2)
        < 8 * (r:ℝ) * (d:ℝ) * pxi r * (pT r d σ : ℝ) := by
      have h1 : ((r:ℝ)*pD r d σ) * (3*((r:ℝ)+1)/8 + 3/2)
          < ((r:ℝ)*pD r d σ) * (61.6 * (r:ℝ) * (d:ℝ)) :=
        mul_lt_mul_of_pos_left hD' hpos
      have h2 : ((r:ℝ)*pD r d σ) * (61.6 * (r:ℝ) * (d:ℝ))
          = 61.6 * (r:ℝ)^2 * (d:ℝ) * pD r d σ := by ring
      linarith [h1, h2, hC]
    linarith [s1, s2, s3]
  rw [calD_zero]
  have hR : (calS r d h / 2) * (calT r d σ / 2)
      = 8 * (r:ℝ) * (d:ℝ) * (h:ℝ) * pxi r * (pT r d σ : ℝ) := by
    rw [calS_div_two r d h, calT_div_two]
    rw [show (pxi r) ^ (-((r * pI r d : ℕ) : ℤ)) = ((pxi r) ^ (r * pI r d))⁻¹ by
          rw [zpow_neg, zpow_natCast]]
    have hξ : (pxi r) ^ (r * pI r d) ≠ 0 := pow_ne_zero _ (ne_of_gt (pxi_pos' r))
    have hpS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
      simp only [pS]; push_cast; ring
    rw [hpS]
    field_simp
    ring
  rw [hR]
  have hfin : (h:ℝ) * (((r:ℝ)+1) * ((pD0 r d σ : ℝ)+1))
      < (h:ℝ) * (8 * (r:ℝ) * (d:ℝ) * pxi r * (pT r d σ : ℝ)) :=
    mul_lt_mul_of_pos_left hmain hh0
  nlinarith [hfin]

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E1_clearing -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- One step of the `E1` clearing computation: the two displayed expressions agree because
`(D/(r·2^I))^m = D^m/(r^m·(2^I)^m)` and `r·D·(1/(2 log(2rd)) + 1/(r·D)) = r·D/(2 log(2rd)) + 1`. -/
theorem split_E1_clearing {r d h m : ℕ} (σ : Fin r → ℝ) (hr : (0:ℝ) < (r:ℝ))
    (hD : (0:ℝ) < pD r d σ) (hL : (0:ℝ) < Real.log (2*r*d)) :
    (((r+1).descFactorial (m+1) : ℕ) : ℝ) * ((h:ℝ) * ((r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1))
        * (pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)))^m
      = ((((r+1).descFactorial (m+1) : ℕ) : ℝ) * ((m+1).factorial : ℝ) * (r:ℝ) / (r:ℝ)^m
          * (1/(2*Real.log (2*r*d)) + 1/((r:ℝ)*pD r d σ)))
        * ((h:ℝ) * (pD r d σ)^(m+1) / (((2:ℝ)^(pI r d))^m * ((m+1).factorial:ℝ))) := by
  have hpow : (pD r d σ / ((r:ℝ)*(2:ℝ)^(pI r d)))^m
      = (pD r d σ)^m / ((r:ℝ)^m * ((2:ℝ)^(pI r d))^m) := by
    rw [div_pow, mul_pow]
  rw [hpow]
  field_simp
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E1_rhsK -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Pure algebraic core: the `E1` right-hand-side rewrite, with the two Kummer
powers `(2^I)^m` and `(ξ^K)^m` distributed and the inverse power pulled out. -/
private lemma bwLocal896_split_E1_rhsK_aux (x a y : ℝ) (d h m I K : ℕ) (hx : x ≠ 0) :
    16*(d:ℝ)*(a*x)^(m+1) * ((2:ℝ)^I)^m * (x^K)^m
        * ((h:ℝ) * y^(m+1) / (((2:ℝ)^I)^m * ((m+1).factorial:ℝ)))
      = 16*(d:ℝ)*(h:ℝ)*(x^K)⁻¹*(a*x^(K+1)*y)^(m+1) / ((m+1).factorial:ℝ) := by
  simp only [mul_pow, ← pow_mul]
  have h2I : (2:ℝ)^(I*m) ≠ 0 := by positivity
  have hf : ((m+1).factorial:ℝ) ≠ 0 := by positivity
  have hxK : x^K ≠ 0 := pow_ne_zero _ hx
  field_simp
  rw [show (K+1)*(m+1) = (m+1) + (K*m + K) by ring, pow_add, pow_add]
  ring

theorem split_E1_rhsK {r d h m : ℕ} (σ : Fin r → ℝ) (hx : (0:ℝ) < pxi r) :
    16*(d:ℝ)*(5.5*(pxi r))^(m+1) * ((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m
        * ((h:ℝ) * (pD r d σ)^(m+1) / (((2:ℝ)^(pI r d))^m * ((m+1).factorial:ℝ)))
      = 16*(d:ℝ)*(h:ℝ)*(pxi r)^(-((r*pI r d:ℕ):ℤ))*(5.5*(pxi r)^(r*pI r d+1)*pD r d σ)^(m+1) / ((m+1).factorial:ℝ) := by
  have hz : (pxi r)^(-((r*pI r d:ℕ):ℤ)) = ((pxi r)^(r*pI r d))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hz]
  exact bwLocal896_split_E1_rhsK_aux (pxi r) 5.5 (pD r d σ) d h m (pI r d) (r*pI r d) (ne_of_gt hx)

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E1_casepos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

namespace Work.BW

/-- The (E1) condition of BW §21 for the range `m ≥ 1`, in the *exact* (non-floored) form:
with `𝒟 = calD`, `𝒮 = calS`, `𝒯 = calT` and `M = pD r d σ / (r · 2^{pI r d})`,

  `(r+1).descFactorial (m+1) · 𝒟₀ · M^{m} < (𝒮/(2r)) · (𝒯/(2r))^{m+1} / (m+1)!`.

This is the inequality that the half-split bound `split_E1` (via `halfSplit` and the binomial
coefficient) is derived from; it is the `m ≥ 1` companion of `split_E1_case0` (which handles
the degenerate `m = 0` range where step `0` of the split gets the larger budget `𝒮/2`). -/
theorem split_E1_casepos {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    ∀ m, 1 ≤ m → m < r →
      (((r + 1).descFactorial (m + 1) : ℕ) : ℝ) * calD r d h σ 0 *
          (pD r d σ / ((r : ℝ) * (2 : ℝ) ^ (pI r d))) ^ m <
        (calS r d h / (2 * (r : ℝ))) * (calT r d σ / (2 * (r : ℝ))) ^ (m + 1) /
          ((m + 1).factorial : ℝ) := by
  intro m hm1 hm
  have hmpos : 0 < m := hm1
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (le_trans (by norm_num : 1≤2) hr)
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : (0:ℝ) < (d:ℝ) := by linarith
  have hh1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hh0 : (0:ℝ) ≤ (h:ℝ) := by linarith
  have hL3 : (4:ℝ)/3 ≤ Real.log (2*r*d) := log_2rd_ge hr hd
  have hL0 : 0 < Real.log (2*r*d) := log_2rd_pos hr hd
  have hLne : Real.log (2*r*d) ≠ 0 := ne_of_gt hL0
  have hxi7 : (0.7:ℝ) ≤ pxi r := pxi_ge hr
  have hxi0 : 0 < pxi r := pxi_pos hr
  have hTh := theta_ge hr hd
  have hTge := pT_ge hr hd σ hσ
  have hDpos : 0 < pD r d σ := pD_pos hr hd σ hσ
  have hDnn : (0:ℝ) ≤ pD r d σ := le_of_lt hDpos
  have hD00 : (pD0 r d σ : ℝ) + 1 ≤ (r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1 := by
    have := pD0_le hr hd σ hσ
    linarith
  have hDlow := pD_low2 hr hd σ hσ
  have hm0' : m ≠ 0 := Nat.pos_iff_ne_zero.mp hmpos
  let Qf : ℕ → ℝ := fun k => ((r+1).descFactorial (k+1) : ℝ) * ((k+1).factorial : ℝ) * (r:ℝ) / (r:ℝ)^k
  let Gf : ℕ → ℝ := fun k => Qf k * 2^k / ((3.85:ℝ)^k * (2*(r:ℝ)*(d:ℝ))^(2*k))
  have hQfpos : ∀ k, k ≤ r → 0 < Qf k := by
    intro k hk
    have h4 : (0:ℝ) < (((r+1).descFactorial (k+1) : ℕ) : ℝ) := by
      exact_mod_cast (descFactorial_pos_le (by omega : k+1 ≤ r+1))
    have h2 : (0:ℝ) < (((k+1).factorial : ℕ) : ℝ) := by exact_mod_cast (k+1).factorial_pos
    have h3 : (0:ℝ) < (r:ℝ)^k := by positivity
    simp only [Qf]
    exact div_pos (mul_pos (mul_pos h4 h2) hr0) h3
  have hGfpos : ∀ k, k ≤ r → 0 < Gf k := by
    intro k hk
    have h1 := hQfpos k hk
    simp only [Gf]
    have h2 : (0:ℝ) < (2:ℝ)^k := by positivity
    have h3 : (0:ℝ) < (3.85:ℝ)^k := by positivity
    have h4 : (0:ℝ) < (2*(r:ℝ)*(d:ℝ))^(2*k) := by positivity
    exact div_pos (mul_pos h1 h2) (mul_pos h3 h4)
  have hGfanti : ∀ k, k < r → Gf (k+1) ≤ Gf k := by
    intro k hk
    have h1 : ((r:ℝ) - k) * ((k:ℝ)+2) * 2 / ((r:ℝ) * 3.85 * (2*(r:ℝ)*(d:ℝ))^2) ≤ 1 :=
      gf_factor_le hr hd hk
    have heq : Gf (k+1) = Gf k * (((r:ℝ) - k) * ((k:ℝ)+2) * 2 / ((r:ℝ) * 3.85 * (2*(r:ℝ)*(d:ℝ))^2)) := by
      simp only [Gf, Qf]
      exact gf_step r d k hk
    rw [heq]
    have h3 := hGfpos k (le_of_lt hk)
    nlinarith [h1, h3]
  have hGfle1 : Gf m ≤ Gf 1 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hmpos
    have key : ∀ t, 1 + t ≤ m → Gf (1+t) ≤ Gf 1 := by
      intro t
      induction t with
      | zero => intro _; exact le_rfl
      | succ j ih =>
          intro hj
          have h1 : Gf (1+(j+1)) ≤ Gf (1+j) := by
            have h2 : Gf ((1+j)+1) ≤ Gf (1+j) := hGfanti (1+j) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
          exact le_trans h1 (ih (by omega))
    rw [hn]
    exact key n (le_of_eq hn.symm)
  have hGf1 : Gf 1 = ((r:ℝ)+1)/(3.85 * (r:ℝ) * (d:ℝ)^2) := by
    simp only [Gf, Qf]
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    field_simp
    ring
  have hQmeq : Qf m = Gf m * ((3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m) := by
    simp only [Gf]
    field_simp
  have hclear : Qf m * (1/(2*Real.log (2*r*d)) + 1/((r:ℝ)*pD r d σ))
      < 16*(d:ℝ)*(5.5*(pxi r))^(m+1) * ((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m := by
    have h1 : 1/((r:ℝ)*pD r d σ) ≤ 1/(2*Real.log (2*r*d)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h2 : (r:ℝ)*(2*(r:ℝ)^2*(d:ℝ)*Real.log (2*r*d)) ≤ (r:ℝ)*pD r d σ :=
        mul_le_mul_of_nonneg_left hDlow (le_of_lt hr0)
      have h3 : (1:ℝ) ≤ (r:ℝ)^3*(d:ℝ) := by
        have h6 : (1:ℝ) ≤ (r:ℝ)^3 := one_le_pow₀ hr1
        have h7 := mul_le_mul h6 hd1 (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ (r:ℝ)^3)
        simpa using h7
      have h4 : 2*Real.log (2*r*d) ≤ (r:ℝ)*(2*(r:ℝ)^2*(d:ℝ)*Real.log (2*r*d)) := by
        nlinarith [h3, hL0, hr0, hd0]
      linarith
    have hQmnn : (0:ℝ) ≤ Qf m := le_of_lt (hQfpos m (le_of_lt hm))
    have hstep1 : Qf m * (1/(2*Real.log (2*r*d)) + 1/((r:ℝ)*pD r d σ)) ≤ Qf m/Real.log (2*r*d) := by
      have h2 : 1/(2*Real.log (2*r*d)) + 1/((r:ℝ)*pD r d σ) ≤ 1/Real.log (2*r*d) := by
        have h3 : 1/Real.log (2*r*d) = 1/(2*Real.log (2*r*d)) + 1/(2*Real.log (2*r*d)) := by ring
        linarith
      have h2' := mul_le_mul_of_nonneg_left h2 hQmnn
      simpa [one_div, div_eq_mul_inv] using h2'
    have hstep2 : Qf m/Real.log (2*r*d)
        ≤ Gf 1 * ((3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m)/Real.log (2*r*d) := by
      rw [hQmeq]
      apply div_le_div_of_nonneg_right _ (le_of_lt hL0)
      exact mul_le_mul_of_nonneg_right hGfle1 (by positivity)
    have hG1lt : Gf 1 < 16*(d:ℝ)*3.85*Real.log (2*r*d) := by
      rw [hGf1]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (r:ℝ)+1 ≤ 2*(r:ℝ) := by linarith
      have h6 : (1:ℝ) ≤ (d:ℝ)^3*Real.log (2*r*d) := by
        have h4 : (1:ℝ) ≤ (d:ℝ)^3 := one_le_pow₀ hd1
        have h5 : (1:ℝ) ≤ Real.log (2*r*d) := by linarith [hL3]
        have h9 := mul_le_mul h4 h5 (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ (d:ℝ)^3)
        simpa using h9
      have h7 : (2:ℝ)*(r:ℝ) ≤ (237.16*((d:ℝ)^3*Real.log (2*r*d)))*(r:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [h6]) (le_of_lt hr0)
      have heq : (16*(d:ℝ)*3.85*Real.log (2*r*d)) * (3.85*(r:ℝ)*(d:ℝ)^2)
          = (237.16*((d:ℝ)^3*Real.log (2*r*d)))*(r:ℝ) := by ring
      rw [heq]
      linarith [h1, h7]
    have hstep3 : Gf 1 * ((3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m)/Real.log (2*r*d)
        < 16*(d:ℝ)*3.85*((3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m) := by
      set X : ℝ := (3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m with hXdef
      have hX : (0:ℝ) < X := by rw [hXdef]; positivity
      have h2 : Gf 1 / Real.log (2*r*d) < 16*(d:ℝ)*3.85 := by
        rw [div_lt_iff₀ hL0]
        nlinarith [hG1lt]
      calc Gf 1 * X / Real.log (2*r*d) = (Gf 1 / Real.log (2*r*d)) * X := by ring
        _ < (16*(d:ℝ)*3.85) * X := mul_lt_mul_of_pos_right h2 hX
    have hstep4 : 16*(d:ℝ)*3.85*((3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m)
        ≤ 16*(d:ℝ)*(5.5*(pxi r))^(m+1) * ((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m := by
      have h2 : (((2*(r:ℝ)*(d:ℝ))^2)/2)^m = (2*(r:ℝ)*(d:ℝ))^(2*m)/2^m := by
        rw [div_pow, ← pow_mul]
      have h1 : (((2*(r:ℝ)*(d:ℝ))^2)/2)^m ≤ ((2:ℝ)^(pI r d) * (pxi r)^(r*pI r d))^m :=
        pow_le_pow_left₀ (by positivity) hTh m
      have h1' : (2*(r:ℝ)*(d:ℝ))^(2*m)/2^m ≤ ((2:ℝ)^(pI r d) * (pxi r)^(r*pI r d))^m := by
        rw [← h2]; exact h1
      have h3 : (3.85:ℝ)^(m+1) ≤ (5.5*(pxi r))^(m+1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [hxi7]) _
      have h4 : (3.85:ℝ)^(m+1) * ((2*(r:ℝ)*(d:ℝ))^(2*m)/2^m)
          ≤ (5.5*(pxi r))^(m+1) * (((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m) := by
        have h5 := mul_le_mul h3 h1' (by positivity) (by positivity)
        have h6 : ((2:ℝ)^(pI r d) * (pxi r)^(r*pI r d))^m
            = ((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m := mul_pow _ _ _
        rw [h6] at h5
        exact h5
      calc 16*(d:ℝ)*3.85*((3.85:ℝ)^m * (2*(r:ℝ)*(d:ℝ))^(2*m) / 2^m)
          = 16*(d:ℝ)*((3.85:ℝ)^(m+1) * ((2*(r:ℝ)*(d:ℝ))^(2*m)/2^m)) := by
            rw [pow_succ]; ring
        _ ≤ 16*(d:ℝ)*((5.5*(pxi r))^(m+1) * (((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 16*(d:ℝ)*(5.5*(pxi r))^(m+1) * ((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m := by ring
    linarith [hstep1, hstep2, hstep3, hstep4]
  -- The positive factor `K` carrying `h·D^{m+1}` (with the `2^{Im}` and `(m+1)!` in the denominator).
  have hKpos : (0:ℝ) < (h:ℝ) * (pD r d σ)^(m+1) / (((2:ℝ)^(pI r d))^m * ((m+1).factorial:ℝ)) := by
    have h1 : (0:ℝ) < (h:ℝ) := by linarith [hh1]
    have h2 : (0:ℝ) < (pD r d σ)^(m+1) := pow_pos hDpos _
    have h3 : (0:ℝ) < ((2:ℝ)^(pI r d))^m := pow_pos (by norm_num) _
    have h4 : (0:ℝ) < ((m+1).factorial : ℝ) := by exact_mod_cast (m+1).factorial_pos
    exact div_pos (mul_pos h1 h2) (mul_pos h3 h4)
  -- The `Q`-bound of the previous steps, with `Q` unfolded (the shape in which it is multiplied).
  have hclear' : (((r+1).descFactorial (m+1) : ℕ) : ℝ) * ((m+1).factorial : ℝ) * (r:ℝ) / (r:ℝ)^m
        * (1/(2*Real.log (2*r*d)) + 1/((r:ℝ)*pD r d σ))
      < 16*(d:ℝ)*(5.5*(pxi r))^(m+1) * ((2:ℝ)^(pI r d))^m * ((pxi r)^(r*pI r d))^m := by
    simpa only [Qf] using hclear
  have hAB : (((r+1).descFactorial (m+1) : ℕ) : ℝ) * ((h:ℝ) * ((r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1))
        * (pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)))^m
      < 16*(d:ℝ)*(h:ℝ)*(pxi r)^(-((r*pI r d:ℕ):ℤ))*(5.5*(pxi r)^(r*pI r d+1)*pD r d σ)^(m+1) / ((m+1).factorial:ℝ) := by
    rw [split_E1_clearing σ hr0 hDpos hL0, ← split_E1_rhsK σ hxi0]
    exact mul_lt_mul_of_pos_right hclear' hKpos
  have hA : ((r+1).descFactorial (m+1) : ℝ) * ((h:ℝ) * ((pD0 r d σ : ℝ) + 1))
        * (pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)))^m
      ≤ ((r+1).descFactorial (m+1) : ℝ)
        * ((h:ℝ) * ((r:ℝ)*pD r d σ/(2*Real.log (2*r*d)) + 1))
        * (pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)))^m := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD00 hh0) (Nat.cast_nonneg _)
  have h2le : 5.5*(pxi r)^(r*pI r d+1)*pD r d σ ≤ calT r d σ/(2*(r:ℝ)) := by
    rw [calT_div_two_r]
    have hx1 : (pxi r)^(r*pI r d+1) = (pxi r)^(r*pI r d) * (pxi r) := by rw [pow_succ]
    have h3 : (11:ℝ)*(r:ℝ)*pD r d σ ≤ (pT r d σ : ℝ) := hTge
    have h4 : 5.5*pD r d σ ≤ (pT r d σ : ℝ)/(2*(r:ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h3]
    have h5 : (0:ℝ) ≤ (pxi r) * (pxi r)^(r*pI r d) := by positivity
    calc 5.5*(pxi r)^(r*pI r d+1)*pD r d σ
        = 5.5*((pxi r)^(r*pI r d)*(pxi r))*pD r d σ := by rw [hx1]
      _ = ((pxi r)*(pxi r)^(r*pI r d)) * (5.5*pD r d σ) := by ring
      _ ≤ ((pxi r)*(pxi r)^(r*pI r d)) * ((pT r d σ:ℝ)/(2*(r:ℝ))) :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = (pxi r)*(pxi r)^(r*pI r d)*(pT r d σ:ℝ)/(2*(r:ℝ)) := by ring
  have hrne : r ≠ 0 := by omega
  have h3eq : calS r d h/(2*(r:ℝ)) = 16*(d:ℝ)*(h:ℝ)*(pxi r)^(-((r*pI r d:ℕ):ℤ)) := by
    rw [calS_div_two_r (r := r) (d := d) (h := h) hrne]
    ring
  have hcore : ((r+1).descFactorial (m+1) : ℝ) * ((h:ℝ) * ((pD0 r d σ : ℝ) + 1))
        * (pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)))^m
      < (calS r d h/(2*(r:ℝ))) * (calT r d σ/(2*(r:ℝ)))^(m+1) / ((m+1).factorial : ℝ) := by
    have hB : 16*(d:ℝ)*(h:ℝ)*(pxi r)^(-((r*pI r d:ℕ):ℤ))
          * (5.5*(pxi r)^(r*pI r d+1)*pD r d σ)^(m+1)/((m+1).factorial:ℝ)
        ≤ (calS r d h/(2*(r:ℝ))) * (calT r d σ/(2*(r:ℝ)))^(m+1)/((m+1).factorial:ℝ) := by
      rw [h3eq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2le (m+1)) (by positivity)
    linarith [hA, hAB, hB]
  rw [calD_zero]
  exact hcore

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_E1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 1600000

namespace Work.BW

theorem split_E1 {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    ∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, calD r d h σ i ^ e i <
        ((halfSplit r (calS r d h) m : ℝ) + 1) *
          ((halfSplit r (calT r d σ) m + m + 1).choose (m + 1) : ℝ) := by
  intro m hm e he hsum
  have hr0 : (0:ℝ) < (r:ℝ) := by
    have h : (0:ℕ) < r := by omega
    exact_mod_cast h
  set M : ℝ := pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)) with hM
  have hM0 : 0 ≤ M := by rw [hM]; exact div_nonneg (le_of_lt (pD_pos hr hd σ hσ)) (by positivity)
  have hMle : M ≤ calD r d h σ 0 := by rw [hM]; exact M_le_calD_zero hr hd h hh σ hσ
  have hc0 : (0:ℝ) ≤ calD r d h σ 0 := calD_nonneg r d h σ 0
  have hcj0 : ∀ j : Fin r, (0:ℝ) ≤ calD r d h σ j.succ := fun j => calD_nonneg r d h σ j.succ
  have hcj : ∀ j : Fin r, calD r d h σ j.succ ≤ M := by
    intro j; rw [hM]; exact calD_succ_le_M hr hd h σ hσ j
  have hprodb : ∏ i, calD r d h σ i ^ e i ≤ calD r d h σ 0 * M ^ m :=
    prod_pow_one_le he hsum hM0 hMle hc0 hcj0 hcj
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hprod0 : ∏ i, calD r d h σ i ^ e i ≤ calD r d h σ 0 := by
      simpa using hprodb
    have h1 : ((r:ℝ)+1) * ∏ i, calD r d h σ i ^ e i ≤ ((r:ℝ)+1) * calD r d h σ 0 :=
      mul_le_mul_of_nonneg_left hprod0 (by positivity)
    have h2 : calS r d h / 2 ≤ ((halfSplit r (calS r d h) 0 : ℝ)) + 1 := by
      rw [halfSplit_zero]; exact le_of_lt (Nat.lt_floor_add_one _)
    have h3 : calT r d σ / 2 ≤ ((halfSplit r (calT r d σ) 0 : ℝ)) + 1 := by
      rw [halfSplit_zero]; exact le_of_lt (Nat.lt_floor_add_one _)
    have h4 : (calS r d h / 2) * (calT r d σ / 2) ≤
        (((halfSplit r (calS r d h) 0 : ℝ)) + 1) * (((halfSplit r (calT r d σ) 0 : ℝ)) + 1) :=
      mul_le_mul h2 h3 (div_nonneg (calT_nonneg r d σ) (by norm_num)) (by positivity)
    have h5 : ((r:ℝ)+1) * calD r d h σ 0 < (calS r d h / 2) * (calT r d σ / 2) :=
      split_E1_case0 hr hd hh σ hσ
    have hdf : (((r+1).descFactorial (0+1) : ℕ) : ℝ) = (r:ℝ)+1 := by
      rw [Nat.descFactorial_one]; push_cast; ring
    have hch0 : (((halfSplit r (calT r d σ) 0 + 0 + 1).choose (0+1) : ℕ) : ℝ) =
        ((halfSplit r (calT r d σ) 0 : ℝ)) + 1 := by
      rw [Nat.choose_one_right]; push_cast; ring
    rw [hdf, hch0]
    linarith
  · have hm0' : m ≠ 0 := by omega
    have hm1 : 1 ≤ m := by omega
    have hLHS : ((r+1).descFactorial (m+1) : ℝ) * ∏ i, calD r d h σ i ^ e i
        ≤ ((r+1).descFactorial (m+1) : ℝ) * calD r d h σ 0 * M ^ m := by
      calc ((r+1).descFactorial (m+1) : ℝ) * ∏ i, calD r d h σ i ^ e i
          ≤ ((r+1).descFactorial (m+1) : ℝ) * (calD r d h σ 0 * M ^ m) :=
            mul_le_mul_of_nonneg_left hprodb (by positivity)
        _ = ((r+1).descFactorial (m+1) : ℝ) * calD r d h σ 0 * M ^ m := by ring
    have hcore' : ((r+1).descFactorial (m+1) : ℝ) * calD r d h σ 0 * M ^ m
        < (calS r d h / (2*(r:ℝ))) * (calT r d σ / (2*(r:ℝ)))^(m+1) /
            ((m+1).factorial : ℝ) := by
      rw [hM]; exact split_E1_casepos hr hd hh σ hσ m hm1 hm
    have hSq : calS r d h / (2*(r:ℝ)) ≤ ((halfSplit r (calS r d h) m : ℝ)) + 1 := by
      rw [halfSplit_ne_zero hm0' (calS r d h)]
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hTq : calT r d σ / (2*(r:ℝ)) ≤ ((halfSplit r (calT r d σ) m : ℝ)) + 1 := by
      rw [halfSplit_ne_zero hm0' (calT r d σ)]
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hfac : (0:ℝ) < ((m+1).factorial : ℝ) := by positivity
    have hch : (((halfSplit r (calT r d σ) m : ℝ)) + 1)^(m+1) ≤
        ((halfSplit r (calT r d σ) m + m + 1).choose (m+1) : ℝ) * ((m+1).factorial : ℝ) := by
      have h := choose_lower (halfSplit r (calT r d σ) m) (m+1)
      rw [div_le_iff₀ hfac] at h
      have harg : halfSplit r (calT r d σ) m + (m+1) = halfSplit r (calT r d σ) m + m + 1 := by omega
      rw [harg] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hRHS : (calS r d h / (2*(r:ℝ))) * (calT r d σ / (2*(r:ℝ)))^(m+1) / ((m+1).factorial : ℝ)
        ≤ ((halfSplit r (calS r d h) m : ℝ) + 1) *
          ((halfSplit r (calT r d σ) m + m + 1).choose (m+1) : ℝ) := by
      have h1 : (calS r d h / (2*(r:ℝ))) * (calT r d σ / (2*(r:ℝ)))^(m+1) / ((m+1).factorial:ℝ)
          ≤ (((halfSplit r (calS r d h) m : ℝ)) + 1) * ((((halfSplit r (calT r d σ) m : ℝ)) + 1)^(m+1)) / ((m+1).factorial:ℝ) := by
        apply div_le_div_of_nonneg_right _ hfac.le
        exact mul_le_mul hSq (pow_le_pow_left₀ (div_nonneg (calT_nonneg r d σ) (by positivity)) hTq (m+1))
          (pow_nonneg (div_nonneg (calT_nonneg r d σ) (by positivity)) _) (by positivity)
      have h2 : (((halfSplit r (calS r d h) m : ℝ)) + 1) * ((((halfSplit r (calT r d σ) m : ℝ)) + 1)^(m+1)) / ((m+1).factorial:ℝ)
          ≤ ((halfSplit r (calS r d h) m : ℝ) + 1) * ((halfSplit r (calT r d σ) m + m + 1).choose (m+1) : ℝ) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hfac]
        exact hch
      linarith
    linarith [hLHS, hcore', hRHS]

end Work.BW


end

/- SOURCE: Submission.Work.BW.split_conditions -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000

namespace Work.BW

/-- The half split is antitone and fits the budgets. -/
theorem split_anti {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d : ℝ) ≤ σ j) :
    (∀ m, m < r → halfSplit r (calS r d h) (m + 1) ≤ halfSplit r (calS r d h) m) ∧
    (∀ m, m < r → halfSplit r (calT r d σ) (m + 1) ≤ halfSplit r (calT r d σ) m) ∧
    ((∑ m ∈ Finset.range (r + 1), halfSplit r (calS r d h) m : ℕ) : ℝ) ≤ calS r d h ∧
    ((∑ m ∈ Finset.range (r + 1), halfSplit r (calT r d σ) m : ℕ) : ℝ) ≤ calT r d σ :=
  ⟨fun m _ => halfSplit_anti (calS_nonneg r d h) m,
   fun m _ => halfSplit_anti (calT_nonneg r d σ) m,
   halfSplit_sum_le (calS_nonneg r d h),
   halfSplit_sum_le (calT_nonneg r d σ)⟩

/-- BW §21 numerics, part 1 (replaces BW's equal split `𝒮ᵢ = 𝒮/(r+1)`, which violates (5) at
`m = 0` for `r ≥ 7198`). With the half split of `𝒮 = 2ξ^{-rI}S` and `𝒯 = ξ^{rI+1}T` and
`𝒟₀ = h(D₀+1)`, `𝒟ⱼ = 2^{-I}Dⱼ`: the sequences are antitone, fit the budgets, and satisfy the
exclusion conditions (E0)–(E3) of `multiplicity_prop`. Tightest: (E1) at `m = 0`, `e = e₀`,
margin about `e^{4.8}` at `r = 2, d = 1`. -/
theorem split_conditions {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (∀ m, m < r → halfSplit r (calS r d h) (m + 1) ≤ halfSplit r (calS r d h) m) ∧
    (∀ m, m < r → halfSplit r (calT r d σ) (m + 1) ≤ halfSplit r (calT r d σ) m) ∧
    ((∑ m ∈ Finset.range (r + 1), halfSplit r (calS r d h) m : ℕ) : ℝ) ≤ calS r d h ∧
    ((∑ m ∈ Finset.range (r + 1), halfSplit r (calT r d σ) m : ℕ) : ℝ) ≤ calT r d σ ∧
    (∀ j : Fin r, ((r : ℝ) + 1) * calD r d h σ j.succ < (halfSplit r (calT r d σ) 0 : ℝ) + 1) ∧
    (∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, calD r d h σ i ^ e i <
        ((halfSplit r (calS r d h) m : ℝ) + 1) *
          ((halfSplit r (calT r d σ) m + m + 1).choose (m + 1) : ℝ)) ∧
    ((r + 1).factorial : ℝ) * ∏ i, calD r d h σ i <
      ((halfSplit r (calS r d h) r : ℝ) + 1) *
        ((halfSplit r (calT r d σ) r + r).choose r : ℝ) ∧
    ((r + 1).factorial : ℝ) * ∏ i : Fin r, calD r d h σ i.succ <
      ((halfSplit r (calS r d h) (r - 1) : ℝ) + 1) *
        ((halfSplit r (calT r d σ) (r - 1) + (r - 1)).choose (r - 1) : ℝ) := by
  obtain ⟨e1, e2, e3, e4⟩ := split_anti hr hd hh σ hσ
  obtain ⟨e7, e8⟩ := split_E23 hr hd hh σ hσ
  exact ⟨e1, e2, e3, e4, split_E0 hr hd hh σ hσ, split_E1 hr hd hh σ hσ, e7, e8⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.KummerCond_comp -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Rewrite `∏_j (∏_a η_a^{M_ja})^{e_j}` as a single product over `a` with collected exponents. -/
private lemma bwLocal900_prod_zpow_row_comp_local {K : Type*} [Field K] {r ρ : ℕ} (η : Fin r → K)
    (hη : ∀ a, η a ≠ 0) (M : Fin ρ → Fin r → ℤ) (e : Fin ρ → Fin 2) :
    (∏ j, (∏ a, η a ^ (M j a)) ^ (e j : ℕ)) = ∏ a, η a ^ (∑ j, M j a * (e j : ℤ)) := by
  have h1 : ∀ j, (∏ a, η a ^ (M j a)) ^ (e j : ℕ)
      = ∏ a, η a ^ (M j a * ((e j : ℕ) : ℤ)) := by
    intro j
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro a _
    rw [← zpow_natCast, ← zpow_mul]
  have key : ∀ (a : Fin r) (n : Fin ρ → ℤ),
      (∏ j, η a ^ (n j)) = η a ^ (∑ j, n j) := by
    intro a n
    have h : ∀ s : Finset (Fin ρ), s.prod (fun j => η a ^ (n j)) = η a ^ (s.sum n) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ (hη a)]
    simpa using h Finset.univ
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro a _
  exact key a (fun j => M j a * (e j : ℤ))

/-- Mod-`2` injectivity of `c ↦ Mᵀ c` for a primitive system `M`: if every entry of `Mᵀ c` is even
then every entry of `c` is even. -/
private lemma bwLocal900_rowSpan_two_dvd_local {ρ r : ℕ} (M : Fin ρ → Fin r → ℤ) (hM : PrimSys M)
    (c : Fin ρ → ℤ) (hdiv : ∀ a, (2 : ℤ) ∣ ∑ j, M j a * c j) : ∀ j, (2 : ℤ) ∣ c j := by
  set v : Fin r → ℤ := fun a => ∑ j, M j a * c j with hv
  have hdv : ∀ a, (2 : ℤ) ∣ v a := by intro a; rw [hv]; exact hdiv a
  set y : Fin r → ℤ := fun a => v a / 2 with hy
  have hv_eq : v = ∑ j, c j • M j := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hv]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hv_mem : v ∈ Submodule.span ℤ (Set.range M) := by
    rw [hv_eq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
  have hy2 : (2 : ℤ) • y = v := by
    have h : ∀ a, 2 * (v a / 2) = v a := by
      intro a; rw [mul_comm]; exact Int.ediv_mul_cancel (hdv a)
    funext a
    simpa [Pi.smul_apply, smul_eq_mul, hy] using h a
  have hy_mem : y ∈ Submodule.span ℤ (Set.range M) := by
    apply hM.2 _ 2 (by norm_num)
    rw [hy2]; exact hv_mem
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy_mem
  have hA : ∑ j, c j • M j = (2 : ℤ) • y := by rw [← hv_eq]; exact hy2.symm
  have hB : (2 : ℤ) • y = ∑ j, (2 * f j) • M j := by
    rw [← hf, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
  have hsum_eq : ∑ j, c j • M j = ∑ j, (2 * f j) • M j := hA.trans hB
  have hz : ∑ j, (c j - 2 * f j) • M j = 0 := by
    calc ∑ j, (c j - 2 * f j) • M j
        = ∑ j, (c j • M j - (2 * f j) • M j) := Finset.sum_congr rfl (fun j _ => sub_smul _ _ _)
      _ = ∑ j, c j • M j - ∑ j, (2 * f j) • M j :=
            Finset.sum_sub_distrib (f := fun j => c j • M j) (g := fun j => (2 * f j) • M j)
      _ = 0 := by rw [hsum_eq, sub_self]
  have hzi : ∀ i, (∑ j, (c j - 2 * f j) * M j i : ℤ) = 0 := by
    intro i
    have := congrFun hz i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hzrat : ∑ j, ((c j : ℚ) - 2 * (f j : ℚ)) • (fun i => (M j i : ℚ)) = 0 := by
    funext i
    have hc : ((∑ j, (c j - 2 * f j) * M j i : ℤ) : ℚ) = 0 := by rw [hzi i]; norm_num
    push_cast at hc
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
  have hcoeff := (Fintype.linearIndependent_iff.mp hM.1) (fun j => (c j : ℚ) - 2 * (f j : ℚ)) hzrat
  intro j
  have hj : (c j : ℚ) = 2 * (f j : ℚ) := by have := hcoeff j; linarith
  exact ⟨f j, by exact_mod_cast hj⟩

/-- `KummerCond η` (no nontrivial product `∏ ηᵢ^{eᵢ}`, `eᵢ ∈ {0,1}`, is a square) is inherited by
`η'_j = ∏_a η_a^{M_ja}` when the rows of `M` form a primitive system (`PrimSys M`).

*Proof:* if `∏_j (η'_j)^{e'_j}` is a square with `e' ∈ {0,1}^ρ` nonzero, then with
`m_a = ∑_j e'_j M_ja = 2q_a + r_a` (`r_a ∈ {0,1}`) the quotient of `∏_a η_a^{m_a}` by the square
`(∏_a η_a^{q_a})²` is `∏_{r_a = 1} η_a`, again a square, so `KummerCond η` gives `r = 0`; hence
every `m_a` is even, i.e. `Mᵀe' ∈ 2ℤ^r`; as `Mᵀe' = ∑_j e'_j M_j` also lies in the `ℤ`-span of the
rows, saturation gives `Mᵀe'/2 ∈ span_ℤ(M)`; comparing with `Mᵀe' = ∑_j e'_j M_j` and using
`ℚ`-independence of the rows forces `e'_j = 2f_j`, so `e' = 0`, a contradiction. -/
theorem KummerCond_comp {K : Type*} [Field K] {r ρ : ℕ} {η : Fin r → K} (hη : ∀ a, η a ≠ 0)
    (h : KummerCond η) (M : Fin ρ → Fin r → ℤ) (hM : PrimSys M) :
    KummerCond (fun j => ∏ a, η a ^ (M j a)) := by
  intro e he hsq
  rw [bwLocal900_prod_zpow_row_comp_local η hη M e] at hsq
  have hdiv : ∀ a, (2 : ℤ) ∣ ∑ j, M j a * (e j : ℤ) :=
    kummer_prod_zpow_even η hη h (fun a => ∑ j, M j a * (e j : ℤ)) hsq
  have heven : ∀ j, (2 : ℤ) ∣ (e j : ℤ) :=
    bwLocal900_rowSpan_two_dvd_local M hM (fun j => (e j : ℤ)) hdiv
  apply he
  funext j
  have h2 : (e j : ℤ) = 0 := by
    have hlt : (e j : ℕ) < 2 := (e j).isLt
    have := heven j
    omega
  have h2n : (e j : ℕ) = 0 := by omega
  exact Fin.ext h2n

end Work.BW

end

/- SOURCE: Submission.Work.BW.gramDet_rat_ne_zero -/
section

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace Work.BW

/-- The Gram matrix of a `ℚ`-linearly independent family of rational vectors is nonsingular. -/
lemma gramDet_rat_ne_zero {n r : ℕ} (f : Fin r → Fin n → ℚ) (hf : LinearIndependent ℚ f) :
    (Matrix.of (fun a a' : Fin r => ∑ i, f a i * f a' i)).det ≠ 0 := by
  -- View `f` as a matrix `A` whose rows are the vectors `f a`.
  -- The Gram matrix is `A * Aᵀ = A * Aᴴ` (the star on `ℚ` is trivial).
  -- `A.vecMul x = ∑ a, x a • f a`, so linear independence of `f`
  -- says exactly that `A.vecMul` is injective.  Then `A * Aᴴ` is positive definite,
  -- hence has positive (in particular nonzero) determinant.
  have hvec : ∀ x : Fin r → ℚ, (Matrix.of f).vecMul x = ∑ a, x a • f a := by
    intro x
    rw [Matrix.vecMul_eq_sum]
    rfl
  have hInj : Function.Injective (Matrix.of f).vecMul := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination] at hf
    intro x y hxy
    apply hf
    simpa only [Fintype.linearCombination_apply, hvec] using hxy
  have hpos : ((Matrix.of f) * (Matrix.of f)ᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self _ hInj
  have hG : (Matrix.of f) * (Matrix.of f)ᴴ
      = Matrix.of (fun a a' : Fin r => ∑ i, f a i * f a' i) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [← hG]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero

end Work.BW

end

/- SOURCE: Submission.Work.BW.gramDet_natAbs_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a real vector, the sum of squares of its entries is at most the square of the sum of the
absolute values of its entries. -/
lemma sum_sq_le_sq_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
  simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |x i|) (fun i _ => abs_nonneg (x i))

/-- Hadamard bound for the Gram determinant of an integer matrix: the absolute value of the
determinant of `A = L · Lᵀ` is at most `r! · ∏_a (∑_i |L_a i|)²`. -/
lemma gramDet_natAbs_le {n r : ℕ} (L : Fin r → Fin n → ℤ) :
    (((Matrix.of (fun a a' : Fin r => ∑ i, L a i * L a' i)).det).natAbs : ℝ) ≤
      (r.factorial : ℝ) * ∏ a, (∑ i, |(L a i : ℝ)|) ^ 2 := by
  classical
  -- The real matrix of the rows of `L`, and the integer Gram matrix `M`.
  set B : Matrix (Fin r) (Fin n) ℝ := Matrix.of (fun a i => (L a i : ℝ)) with hB
  set M : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun a a' => ∑ i, L a i * L a' i) with hM
  -- Casting `M` to `ℝ` gives the Gram matrix `B * Bᵀ` of the rows of `B`.
  have hmap : M.map (fun x => (x : ℝ)) = B * B.transpose := by
    ext a a'
    simp [hM, hB, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Int.cast_sum]
  have hdet : (M.det : ℝ) = (B * B.transpose).det := by
    rw [Int.cast_det, hmap]
  -- `B * Bᵀ` is positive semidefinite, hence has nonnegative determinant.
  have hpsd : (B * B.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have hnn : 0 ≤ (B * B.transpose).det := hpsd.det_nonneg
  -- Transport the goal to the determinant of the real Gram matrix.
  rw [Nat.cast_natAbs, Int.cast_abs, hdet, abs_of_nonneg hnn]
  calc (B * B.transpose).det
      ≤ ∏ a, ∑ i, (B a i) ^ 2 := gramHadamard B
    _ ≤ ∏ a, (∑ i, |B a i|) ^ 2 := by
        apply Finset.prod_le_prod
        · intro a _; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
        · intro a _; exact sum_sq_le_sq_sum_abs _
    _ ≤ (r.factorial : ℝ) * ∏ a, (∑ i, |B a i|) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by
          have : (1 : ℕ) ≤ r.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r)
          exact_mod_cast this
        have h2 : 0 ≤ ∏ a, (∑ i, |B a i|) ^ 2 :=
          Finset.prod_nonneg (fun a _ => sq_nonneg _)
        calc ∏ a, (∑ i, |B a i|) ^ 2 = 1 * ∏ a, (∑ i, |B a i|) ^ 2 := by rw [one_mul]
          _ ≤ (r.factorial : ℝ) * ∏ a, (∑ i, |B a i|) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 h2
    _ = (r.factorial : ℝ) * ∏ a, (∑ i, |(L a i : ℝ)|) ^ 2 := by simp [hB]

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_denom_multiple -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix

namespace Work.BW

/-- If `b ≠ 0` lies in the `ℚ`-span of the `ℚ`-independent rows of `L : Fin r → Fin n → ℤ`, then
some integer multiple of `b` is an integral combination of the rows: there are `N ≠ 0`, `B ≠ 0`
with `∑_a B_a L_a j = N b_j` for all `j`, and `|N| ≤ r! · ∏_a (∑_i |L_a i|)²`.

*Proof:* `A := L * Lᵀ` is an invertible integer Gram matrix (rows independent), `N := A.det`,
`B := A.cramer (L *ᵥ b)` (or `adjugate`), so `A *ᵥ B = N • (L *ᵥ b)`; with `β` satisfying
`Lᵀβ = b` one has `A *ᵥ β = L *ᵥ b`, hence `B = N β` and `Lᵀ B = N b`. `B ≠ 0` since `β ≠ 0`
(`b ≠ 0`). Hadamard for the positive semidefinite `A` (or Leibniz on a nonzero minor) bounds
`|det A| ≤ ∏_a A_aa = ∏_a ∑_i (L_a i)² ≤ ∏_a (∑_i |L_a i|)² ≤ r! ∏_a (∑_i |L_a i|)²`. -/
theorem exists_denom_multiple {n r : ℕ} (hr : 1 ≤ r) (L : Fin r → Fin n → ℤ) (b : Fin n → ℤ)
    (hb0 : b ≠ 0) (hind : LinearIndependent ℚ (fun a i => (L a i : ℚ)))
    (hb : (fun i => (b i : ℚ)) ∈ Submodule.span ℚ (Set.range fun a i => (L a i : ℚ))) :
    ∃ (N : ℤ) (B : Fin r → ℤ), N ≠ 0 ∧ B ≠ 0 ∧
      (∀ j, ∑ a, B a * L a j = N * b j) ∧
      (N.natAbs : ℝ) ≤ (r.factorial : ℝ) * ∏ a, ((∑ i, |(L a i : ℝ)|)) ^ 2 := by
  have _ : 1 ≤ r := hr
  classical
  -- The family of rows, as vectors over `ℚ`, and the coordinates of `b` in their span.
  set f : Fin r → Fin n → ℚ := fun a i => (L a i : ℚ) with hf
  have hfind : LinearIndependent ℚ f := hind
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := f)
    (x := fun i => (b i : ℚ))).mp hb
  have hcapp : ∀ i, ∑ a, c a * (L a i : ℚ) = (b i : ℚ) := by
    intro i
    have h := congrFun hc i
    simpa [hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hcne : c ≠ 0 := by
    intro hc0
    apply hb0
    funext i
    have h := hcapp i
    rw [hc0] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    exact_mod_cast h.symm
  -- The integral Gram matrix, its determinant, and the Cramer solution.
  set A : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun a a' => ∑ i, L a i * L a' i) with hA
  set N : ℤ := A.det with hN
  set y : Fin r → ℤ := fun a => ∑ i, L a i * b i with hy
  set B : Fin r → ℤ := A.adjugate *ᵥ y with hB
  -- `A` is nonsingular because the rows are independent over `ℚ`.
  have hmapdet : A.map (Int.castRingHom ℚ)
      = Matrix.of (fun a a' : Fin r => ∑ i, f a i * f a' i) := by
    ext a a'
    simp [hA, hf, Matrix.map_apply]
  have hAqdet : (A.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [hmapdet]
    exact gramDet_rat_ne_zero f hfind
  have hNne : N ≠ 0 := by
    intro h
    have hAdet : A.det = 0 := by rw [← hN]; exact h
    refine hAqdet ?_
    have hmap := RingHom.map_det (Int.castRingHom ℚ) A
    rw [hAdet] at hmap
    simpa using hmap.symm
  -- Cramer's rule over `ℤ`: `A *ᵥ B = N • (L *ᵥ b)`.
  have hAB : A *ᵥ B = N • y := by
    rw [hB, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_cramer, hN]
  have hsum_cast : ∀ k,
      ∑ a, (A.map (Int.castRingHom ℚ)) k a * (B a : ℚ) = (N : ℚ) * (y k : ℚ) := by
    intro k
    have hk := congrFun hAB k
    have hz : ∑ a, A k a * B a = N * y k := by
      simpa [Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul] using hk
    have h2 : ∑ a, ((A k a : ℤ) : ℚ) * (B a : ℚ) = (N : ℚ) * (y k : ℚ) := by
      have h3 := congrArg (fun z : ℤ => (z : ℚ)) hz
      push_cast at h3
      exact h3
    convert h2 using 2 with a
    rw [Matrix.map_apply]
    rfl
  -- `A *ᵥ c = y` over `ℚ` (that is, `Lᵀ c = b`).
  have hAqc : ∀ k, ∑ a, (A.map (Int.castRingHom ℚ)) k a * c a = (y k : ℚ) := by
    intro k
    have h1 : ∀ a, (A.map (Int.castRingHom ℚ)) k a = ∑ i, (L k i : ℚ) * (L a i : ℚ) := by
      intro a
      simp [hA, Matrix.map_apply]
    simp only [h1]
    calc ∑ a, (∑ i, (L k i : ℚ) * (L a i : ℚ)) * c a
        = ∑ a, ∑ i, (L k i : ℚ) * ((L a i : ℚ) * c a) := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i, ∑ a, (L k i : ℚ) * ((L a i : ℚ) * c a) := Finset.sum_comm
      _ = ∑ i, (L k i : ℚ) * ∑ a, (L a i : ℚ) * c a := by
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      _ = ∑ i, (L k i : ℚ) * (b i : ℚ) := by
            apply Finset.sum_congr rfl; intro i _
            congr 1
            rw [← hcapp i]
            apply Finset.sum_congr rfl; intro a _; ring
      _ = ((∑ i, L k i * b i : ℤ) : ℚ) := by push_cast; rfl
      _ = (y k : ℚ) := by rw [hy]
  -- Nonsingularity of `A` over `ℚ` gives `B = N · c`.
  have hBc : ∀ a, (B a : ℚ) = (N : ℚ) * c a := by
    have hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hAqdet
    intro a
    have heq : (A.map (Int.castRingHom ℚ)) *ᵥ (fun a => (B a : ℚ))
        = (A.map (Int.castRingHom ℚ)) *ᵥ (fun a => (N : ℚ) * c a) := by
      funext k
      calc (A.map (Int.castRingHom ℚ) *ᵥ (fun a => (B a : ℚ))) k
          = ∑ a, (A.map (Int.castRingHom ℚ)) k a * (B a : ℚ) := rfl
        _ = (N : ℚ) * (y k : ℚ) := hsum_cast k
        _ = (N : ℚ) * ∑ a, (A.map (Int.castRingHom ℚ)) k a * c a := by rw [hAqc k]
        _ = ∑ a, (N : ℚ) * ((A.map (Int.castRingHom ℚ)) k a * c a) := by
              rw [Finset.mul_sum]
        _ = ∑ a, (A.map (Int.castRingHom ℚ)) k a * ((N : ℚ) * c a) := by
              apply Finset.sum_congr rfl; intro a _; ring
        _ = (A.map (Int.castRingHom ℚ) *ᵥ (fun a => (N : ℚ) * c a)) k := rfl
    exact congrFun (hinj heq) a
  have hBne : B ≠ 0 := by
    intro hB0'
    apply hcne
    funext a
    have h := hBc a
    rw [hB0'] at h
    simp only [Pi.zero_apply, Int.cast_zero] at h
    have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hNne
    exact (mul_eq_zero.mp h.symm).resolve_left hNq
  -- The integrality statement, `Lᵀ B = N b`.
  have hfinal : ∀ j, ∑ a, B a * L a j = N * b j := by
    intro j
    have hQ : ((∑ a, B a * L a j : ℤ) : ℚ) = ((N * b j : ℤ) : ℚ) := by
      push_cast
      calc ∑ a, (B a : ℚ) * (L a j : ℚ)
          = ∑ a, ((N : ℚ) * c a) * (L a j : ℚ) := by
              apply Finset.sum_congr rfl; intro a _; rw [hBc a]
        _ = (N : ℚ) * ∑ a, c a * (L a j : ℚ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        _ = (N : ℚ) * (b j : ℚ) := by rw [hcapp j]
    exact_mod_cast hQ
  -- The Hadamard bound for `|det A| = |N|`.
  have hbound : (N.natAbs : ℝ) ≤ (r.factorial : ℝ) * ∏ a, (∑ i, |(L a i : ℝ)|) ^ 2 := by
    have := gramDet_natAbs_le L
    simpa [hN, hA] using this
  exact ⟨N, B, hNne, hBne, hfinal, hbound⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.Xbw_ge_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ### `X(n,d) ≥ 1`

`X(n,d) = log C(n,d) − n log d − log(n+d)` where
`C(n,d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)`.

Expanding `log C(n,d)` (all factors positive for `n,d ≥ 1` and splitting
`(n+2) log(32d) = (n+2) log 32 + (n+2) log d`) the term `n log d` cancels and

`X(n,d) = log 18 + log((n+1)!) + (n+1) log n + (n+2) log 32 + 2 log d
          + log log(2nd) − log(n+d)`.

Every term except the last is nonnegative, `(n+1) log n ≥ log n + log 2` for `n ≥ 2`, and
`log(n+d) ≤ log(2nd) = log 2 + log n + log d`; hence `X(n,d) ≥ log 18 ≥ 1`
(the true minimum is `≈ 19.85` at `(n,d) = (2,1)`, so the bound is very slack). -/

/-- Expansion of `X(n,d)` into a sum of logarithms. -/
private lemma bwLocal904_Xbw_eq (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Xbw n d = Real.log 18 + Real.log ((n + 1).factorial : ℝ) + ((n : ℝ) + 1) * Real.log (n : ℝ)
      + ((n : ℝ) + 2) * Real.log 32 + 2 * Real.log (d : ℝ)
      + Real.log (Real.log (2 * (n : ℝ) * (d : ℝ))) - Real.log ((n : ℝ) + (d : ℝ)) := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hn0 : (0:ℝ) < (n:ℝ) := lt_of_lt_of_le one_pos hn1
  have hd0 : (0:ℝ) < (d:ℝ) := lt_of_lt_of_le one_pos hd1
  have hL0 : (0:ℝ) < Real.log (2 * (n:ℝ) * (d:ℝ)) := by
    apply Real.log_pos; nlinarith
  rw [Xbw, BakerWustholz.C,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_mul (by norm_num : (32:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0)]
  push_cast
  ring

/-- `X(n,d) = log C(n,d) − n log d − log(n+d) ≥ 1` for `n ≥ 2`, `d ≥ 1`, where
`C(n,d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)`.

*Proof:* `log C(n,d) = log 18 + log((n+1)!) + (n+1) log n + (n+2) log(32d) + log log(2nd)` and
`(n+2) log(32d) − n log d = 2 log(32d) + n log 32`, so it suffices to bound
`log(n+d) ≤ (n+1) log n + 2 log(32d) + n log 32 + log 18 + log log(2nd) − 1`; use
`log(n+d) ≤ log(2 max(n,d))` and `max ≤ n + d ≤ nd + 2`, or split off `d ≥ 3` versus `d ∈ {1,2}`.
The bound has enormous slack (the minimum is `≈ 19.85` at `(n,d) = (2,1)`). -/
theorem Xbw_ge_one (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) : 1 ≤ Xbw n d := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hd0 : (0:ℝ) < (d:ℝ) := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hn2
  have hf : 0 ≤ Real.log ((n+1).factorial : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (n+1))
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hlogd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
  have hL : 0 ≤ Real.log (Real.log (2*(n:ℝ)*(d:ℝ))) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    nlinarith
  have hnd : Real.log ((n:ℝ)+(d:ℝ)) ≤ Real.log 2 + Real.log (n:ℝ) + Real.log (d:ℝ) := by
    have h1 : (0:ℝ) < (n:ℝ) + (d:ℝ) := by linarith
    have h2 : (n:ℝ) + (d:ℝ) ≤ 2 * (n:ℝ) * (d:ℝ) := by nlinarith
    calc Real.log ((n:ℝ)+(d:ℝ)) ≤ Real.log (2 * (n:ℝ) * (d:ℝ)) := Real.log_le_log h1 h2
      _ = Real.log 2 + Real.log (n:ℝ) + Real.log (d:ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]
  have h18 : (1:ℝ) ≤ Real.log 18 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_three; linarith
  rw [bwLocal904_Xbw_eq n d hn1 hd]
  nlinarith [h18, hf, hlogn, hlog2pos, hn2, h32, hlogd, hL, hnd]

end Work.BW

end

/- SOURCE: Submission.Work.BW.C1_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric lower bound used for step C1 of the Baker–Wüstholz argument.

For `r ≥ 2`, `d ≥ 1`, `h ≥ 1`:
`18874368 · r³ · h · d² ≤ 144 · 2ʳ · 32^(r+1) · r^(r+1) · h · d² · log(2rd)`.

The proof uses the three generous lower bounds
`2ʳ · 32^(r+1) ≥ 2^17 = 131072` (for `r ≥ 2`), `r^(r+1) ≥ r³` (for `r ≥ 1`),
and `log (2rd) ≥ 1` (for `r ≥ 2`, `d ≥ 1`, since `2rd ≥ 4 > 3 > e`). -/
theorem C1_lower {d h r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    18874368 * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2
      ≤ 144 * (2:ℝ)^r * (32:ℝ)^(r+1) * (r:ℝ)^(r+1) * (h:ℝ) * (d:ℝ)^2
          * Real.log (2*(r:ℝ)*(d:ℝ)) := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hh1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hrnn : (0:ℝ) ≤ (r:ℝ) := by linarith
  -- log(2rd) ≥ 1  since  2rd ≥ 4 > 3 > exp 1
  have hlog : (1:ℝ) ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 2*(r:ℝ)*(d:ℝ))]
    have h4 : (3:ℝ) ≤ 2*(r:ℝ)*(d:ℝ) := by nlinarith [hr2, hd1]
    linarith [Real.exp_one_lt_three]
  -- 2^r · 32^(r+1) ≥ 2^17 = 131072
  have hpow : (131072:ℝ) ≤ (2:ℝ)^r * (32:ℝ)^(r+1) := by
    have h32 : (32:ℝ)^(r+1) = (2:ℝ)^(5*(r+1)) := by
      rw [show (32:ℝ) = (2:ℝ)^5 by norm_num, ← pow_mul]
    rw [h32, ← pow_add]
    have h17 : (2:ℝ)^17 = 131072 := by norm_num
    rw [← h17]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 17 ≤ r + 5*(r+1))
  -- r³ ≤ r^(r+1)
  have hrpow : (r:ℝ)^3 ≤ (r:ℝ)^(r+1) :=
    pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (r:ℝ)) (by omega : 3 ≤ r+1)
  -- core inequality, without the common factor h·d²
  have key : (144:ℝ) * 131072 * (r:ℝ)^3
      ≤ 144 * ((2:ℝ)^r * (32:ℝ)^(r+1)) * ((r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ))) := by
    have hA' : (144:ℝ) * 131072 ≤ 144 * ((2:ℝ)^r * (32:ℝ)^(r+1)) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hrD : (r:ℝ)^3 ≤ (r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ)) := by
      have h2 : (r:ℝ)^(r+1) * 1 ≤ (r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      calc (r:ℝ)^3 ≤ (r:ℝ)^(r+1) := hrpow
        _ = (r:ℝ)^(r+1) * 1 := (mul_one _).symm
        _ ≤ _ := h2
    exact mul_le_mul hA' hrD (by positivity) (by positivity)
  have hcore : (18874368:ℝ) * (r:ℝ)^3
      ≤ 144 * (2:ℝ)^r * (32:ℝ)^(r+1) * (r:ℝ)^(r+1) * Real.log (2*(r:ℝ)*(d:ℝ)) := by
    nlinarith [key]
  have hmult := mul_le_mul_of_nonneg_right hcore (by positivity : (0:ℝ) ≤ (h:ℝ) * (d:ℝ)^2)
  nlinarith [hmult]

end Work.BW

end

/- SOURCE: Submission.Work.BW.TL_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem TL_bound {d h r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h) :
    (r:ℝ) * Real.log (r:ℝ) + 2*(r:ℝ)*((h:ℝ)+1) + 2*(r:ℝ)*Real.log (d:ℝ)
      + Real.log 2 + 50*Real.log (2*(r:ℝ)*(d:ℝ)) + Real.log (16*(r:ℝ)*(d:ℝ)*(h:ℝ))
      ≤ 124 * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 := by
  set R : ℝ := (r : ℝ) with hRdef
  set D : ℝ := (d : ℝ) with hDdef
  set H : ℝ := (h : ℝ) with hHdef
  have hR2 : (2:ℝ) ≤ R := by rw [hRdef]; exact_mod_cast hr
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hH1 : (1:ℝ) ≤ H := by rw [hHdef]; exact_mod_cast hh
  have hRpos : 0 < R := by linarith
  have hDpos : 0 < D := by linarith
  have hHpos : 0 < H := by linarith
  have hR0 : (0:ℝ) ≤ R := le_of_lt hRpos
  have hR1 : (1:ℝ) ≤ R := by linarith
  have hR2sq : (4:ℝ) ≤ R^2 := by nlinarith
  have hD2sq : (1:ℝ) ≤ D^2 := by nlinarith
  have hRH' : (1:ℝ) ≤ R*H := by
    simpa using mul_le_mul hR1 hH1 (by norm_num) hR0
  have hRHD : (1:ℝ) ≤ R*H*D^2 := by
    simpa using mul_le_mul hRH' hD2sq (by norm_num) (by positivity : (0:ℝ) ≤ R*H)
  have hR2D2 : (4:ℝ) ≤ R^2*D^2 := by
    have h := mul_le_mul hR2sq hD2sq (by norm_num) (by positivity : (0:ℝ) ≤ R^2)
    simpa using h
  have hR2H : (4:ℝ) ≤ R^2*H := by
    have h := mul_le_mul hR2sq hH1 (by norm_num) (by positivity : (0:ℝ) ≤ R^2)
    simpa using h
  have hR2D : (4:ℝ) ≤ R^2*D := by
    have h := mul_le_mul hR2sq hD1 (by norm_num) (by positivity : (0:ℝ) ≤ R^2)
    simpa using h
  have hK : (4:ℝ) ≤ R^2*H*D := by
    have h := mul_le_mul hR2H hD1 (by norm_num) (by positivity : (0:ℝ) ≤ R^2*H)
    simpa using h
  have A1 : R^2 ≤ R^3*H*D^2 := by
    have h := mul_le_mul_of_nonneg_left hRHD (sq_nonneg R)
    nlinarith [h]
  have A2 : 4*R*H ≤ R^3*H*D^2 := by
    have h := mul_le_mul_of_nonneg_left hR2D2 (by positivity : (0:ℝ) ≤ R*H)
    nlinarith [h]
  have A3 : 2*R*D ≤ R^3*H*D^2 := by
    have h := mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ R^2*H*D) (by positivity : (0:ℝ) ≤ R*D)
    nlinarith [h]
  have A4 : (1:ℝ) ≤ R^3*H*D^2 := by linarith [A1, hR2sq]
  have A5 : 100*R*D ≤ 25*(R^3*H*D^2) := by
    have h := mul_le_mul_of_nonneg_right hK (by positivity : (0:ℝ) ≤ R*D)
    nlinarith [h]
  have A6 : 16*R*D*H ≤ 4*(R^3*H*D^2) := by
    have h := mul_le_mul_of_nonneg_right hR2D (by positivity : (0:ℝ) ≤ R*D*H)
    nlinarith [h]
  have hSum : R^2 + 4*R*H + 102*R*D + 16*R*D*H + 1 ≤ 124 * R^3 * H * D^2 := by
    nlinarith [A1, A2, A3, A4, A5, A6]
  have hlogR : Real.log R ≤ R := Real.log_le_self hR0
  have L1 : R * Real.log R ≤ R^2 := by
    have h := mul_le_mul_of_nonneg_left hlogR hR0
    nlinarith [h]
  have L2 : 2*R*(H+1) ≤ 4*R*H := by
    have hHle : H + 1 ≤ 2*H := by linarith
    have h := mul_le_mul_of_nonneg_left hHle (by positivity : (0:ℝ) ≤ 2*R)
    nlinarith [h]
  have hlogD : Real.log D ≤ D := Real.log_le_self (le_of_lt hDpos)
  have L3 : 2*R*Real.log D ≤ 2*R*D := by
    have h := mul_le_mul_of_nonneg_left hlogD (by positivity : (0:ℝ) ≤ 2*R)
    nlinarith [h]
  have L4 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have L5 : 50*Real.log (2*R*D) ≤ 100*R*D := by
    have hx : (0:ℝ) < 2*R*D := by positivity
    have h := Real.log_le_self (le_of_lt hx)
    nlinarith [h]
  have L6 : Real.log (16*R*D*H) ≤ 16*R*D*H :=
    Real.log_le_self (by positivity : (0:ℝ) ≤ 16*R*D*H)
  linarith [L1, L2, L3, L4, L5, L6, hSum]

end Work.BW

end

/- SOURCE: Submission.Work.BW.final_combine -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem final_combine {r : ℕ} {dr C P vL : ℝ} (hdr : 1 ≤ dr) (hC : 2 ≤ C)
    (hP : dr⁻¹ ≤ P) (hL : 0 ≤ vL) :
    C + 2*P ≤ vL + 2*dr*C*P := by
  have hdrpos : 0 < dr := lt_of_lt_of_le zero_lt_one hdr
  have h1 : 1 ≤ dr * P := by
    have h := mul_le_mul_of_nonneg_left hP (le_of_lt hdrpos)
    rwa [mul_inv_cancel₀ (ne_of_gt hdrpos)] at h
  have hCn : 0 ≤ C := by linarith
  have hPn : 0 ≤ P := by
    have : 0 < dr⁻¹ := inv_pos.mpr hdrpos
    linarith
  have h2 : C ≤ dr * C * P := by
    have h := mul_le_mul_of_nonneg_left h1 hCn
    nlinarith [h]
  have h3 : 2 * P ≤ dr * C * P := by
    have hdrC : 2 ≤ dr * C := by nlinarith
    have h := mul_le_mul_of_nonneg_right hdrC hPn
    nlinarith [h]
  linarith [hL]

end Work.BW

end

/- SOURCE: Submission.Work.BW.h10_log_bound -/
section

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The numerical coefficient `C = 144·2^r·32^{r+1}·r^{r+1}·h·d²·log(2rd)` that appears in the
`hΛ` estimate of BW §21: `9·2^r·S·D = 2·d^r·C·∏σ`. -/
noncomputable def h10C1 (r d h : ℕ) : ℝ :=
  144 * (2:ℝ)^r * (32:ℝ)^(r+1) * (r:ℝ)^(r+1) * (h:ℝ) * (d:ℝ)^2 * Real.log (2*(r:ℝ)*(d:ℝ))

/-- `pxi r = 1 - 0.536/r` is positive for `r ≥ 2`. -/
lemma h10_pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  unfold pxi
  have : (0.536:ℝ)/(r:ℝ) ≤ 0.464 := by rw [div_le_iff₀ hrpos]; nlinarith
  linarith

/-- `r · log(1/pxi r) ≤ 1` for `r ≥ 2`: the Kummer-descent loss `ξ^{-rI}` costs at most a
factor `e^I`. -/
lemma h10_pxi_log_le_one {r : ℕ} (hr : 2 ≤ r) : (r:ℝ) * (-Real.log (pxi r)) ≤ 1 := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hxpos : (0:ℝ) < pxi r := h10_pxi_pos hr
  have hlog : -Real.log (pxi r) = Real.log ((pxi r)⁻¹) := by rw [Real.log_inv]
  rw [hlog]
  have hinv : Real.log ((pxi r)⁻¹) ≤ (pxi r)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hinv (le_of_lt hrpos)) ?_
  have key : (r:ℝ) * ((pxi r)⁻¹ - 1) = 0.536 / pxi r := by
    have h1 : (pxi r)⁻¹ - 1 = (1 - pxi r) * (pxi r)⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ (ne_of_gt hxpos)]
    have h2 : (r:ℝ) * (1 - pxi r) = 0.536 := by
      unfold pxi; field_simp; ring
    rw [h1, ← mul_assoc, h2, div_eq_mul_inv]
  rw [key, div_le_one hxpos]
  unfold pxi
  have : (0.536:ℝ)/(r:ℝ) ≤ 0.464 := by rw [div_le_iff₀ hrpos]; nlinarith
  linarith

/-- `log(r!) ≤ r log r`. -/
lemma h10_log_factorial_le (r : ℕ) : Real.log (r.factorial : ℝ) ≤ (r:ℝ) * Real.log r := by
  have hle : ((r.factorial : ℕ) : ℝ) ≤ ((r^r : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le_pow r
  have hle' : (r.factorial : ℝ) ≤ (r:ℝ)^r := by simpa using hle
  have hpos : (0:ℝ) < (r.factorial : ℝ) := by
    have : 0 < r.factorial := Nat.factorial_pos r
    exact_mod_cast this
  calc Real.log (r.factorial : ℝ) ≤ Real.log ((r:ℝ)^r) := Real.log_le_log hpos hle'
    _ = (r:ℝ) * Real.log r := Real.log_pow r r

/-- `∏σ ≥ d^{-r}` when every `σ j ≥ 1/d` and `d ≥ 1`. -/
lemma h10_prod_inv_pow_le {r d : ℕ} (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : ((d:ℝ)^r)⁻¹ ≤ ∏ j, σ j := by
  have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin r => 1/(d:ℝ)) (g := σ)
    (by intro j _; positivity) (by intro j _; exact hσ j)
  have hc : (∏ _j : Fin r, (1/(d:ℝ))) = ((d:ℝ)^r)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
  rwa [hc] at h

/-- Numeric core of the `hΛ` check of BW §21. With `S = pS r d h = 16 r d h`,
`D = pD r d σ = 2 r^r (32d)^{r+1} log(2rd) ∏σ`, `ξ = pxi r = 1 − 0.536/r`, `I = pI r d`:
`log N + log(2 ξ^{-rI} S) < log π + v log 2 + 9·2^r S D`
whenever `r ≥ 2`, `d ≥ 1`, `h ≥ 1`, `v log 2 ≤ h + 1`, `σ_j ≥ 1/d`, `N > 0` and
`N ≤ r! (2^v d)^{2r} (∏σ)²`.
This is exactly the rearrangement of `N·2^{-v}·exp(−9·2^r S D) < π/(2ξ^{-rI}S)`, which combined
with BW's hypothesis (10) `log ‖Λ‖ ≤ −9·2^r S D` gives `N·2^{-v}‖Λ‖ < π/𝒮` for `𝒮 = 2ξ^{-rI}S`.
*Proof:* `log N ≤ log r! + 2r(log 2^v + log d) + 2 log(∏σ)`, `log r! ≤ r log r`,
`log(2ξ^{-rI}S) = log 2 + rI log(1/ξ) + log S` with `r log(1/ξ) ≤ 1` hence `rI log(1/ξ) ≤ I`,
`v log 2 ≤ h+1`, `log(∏σ) ≤ max(0, ∏σ)`, `σ_j ≥ 1/d` hence `∏σ ≥ d^{-r}`, and
`9·2^r S D ≥ 288·2^r r^{r+1} 32^{r+1} d² h log(2rd)·max(1, ∏σ)`; each term is then dominated
(`r log r ≤ r²`, `2r(v log2 + log d) ≤ 4rh + 2r log d`, `log(16rdh) ≤ 16rdh`, and the remaining
constants are `≤ 10^8`, below `288·4·8·32768·log 4 ≈ 4.2·10^8`). -/
theorem h10_log_bound {d h r v : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hv : (v : ℝ) * Real.log 2 ≤ (h : ℝ) + 1) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) (N : ℝ) (hN : 0 < N)
    (hNb : N ≤ (r.factorial : ℝ) * ((2 : ℝ) ^ v * (d : ℝ)) ^ (2 * r) * (∏ j, σ j) ^ 2) :
    Real.log N + Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ)) <
      Real.log Real.pi + (v : ℝ) * Real.log 2 + 9 * 2 ^ r * (pS r d h : ℝ) * pD r d σ := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hhpos : (0:ℝ) < (h:ℝ) := by exact_mod_cast hh
  have hPpos : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => lt_of_lt_of_le (by positivity) (hσ j))
  have hPne : (∏ j, σ j) ≠ 0 := ne_of_gt hPpos
  have hxpos : 0 < pxi r := h10_pxi_pos hr
  have hxne : pxi r ≠ 0 := ne_of_gt hxpos
  have hxlog : (r:ℝ) * (-Real.log (pxi r)) ≤ 1 := h10_pxi_log_le_one hr
  have hSpos : (0:ℝ) < (pS r d h : ℝ) := by rw [pS]; push_cast; positivity
  have hSpush : (pS r d h : ℝ) = 16*(r:ℝ)*(d:ℝ)*(h:ℝ) := by rw [pS]; push_cast; ring
  -- Step 1: bound `log N` using the explicit upper bound for `N`.
  have hlogM : Real.log ((r.factorial : ℝ) * ((2:ℝ)^v * (d:ℝ))^(2*r) * (∏ j, σ j)^2)
      = Real.log (r.factorial : ℝ) + 2*(r:ℝ)*((v:ℝ)*Real.log 2 + Real.log (d:ℝ))
        + 2*Real.log (∏ j, σ j) := by
    rw [Real.log_mul, Real.log_mul, Real.log_pow, Real.log_pow, Real.log_mul, Real.log_pow]
    · push_cast; ring
    all_goals positivity
  have hNle : Real.log N ≤ Real.log (r.factorial : ℝ)
        + 2*(r:ℝ)*((v:ℝ)*Real.log 2 + Real.log (d:ℝ)) + 2*Real.log (∏ j, σ j) :=
    le_trans (Real.log_le_log hN hNb) hlogM.le
  -- Step 2: bound `log(2 ξ^{-rI} S) ≤ log 2 + I + log S ≤ log 2 + 50 log(2rd) + log S`.
  have hlogX : Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ))
      ≤ Real.log 2 + 50 * Real.log (2*(r:ℝ)*(d:ℝ)) + Real.log (pS r d h : ℝ) := by
    have hxpowne : pxi r ^ (-((r * pI r d : ℕ) : ℤ)) ≠ 0 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_ne_zero (pow_ne_zero _ hxne)
    have h1a : Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ))
        = Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ))) + Real.log (pS r d h : ℝ) :=
      Real.log_mul (by positivity) (ne_of_gt hSpos)
    have h1b : Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)))
        = Real.log 2 + Real.log (pxi r ^ (-((r * pI r d : ℕ) : ℤ))) :=
      Real.log_mul (by norm_num) hxpowne
    have h2 : Real.log (pxi r ^ (-((r * pI r d : ℕ) : ℤ))) ≤ (pI r d : ℝ) := by
      have hz : Real.log (pxi r ^ (-((r * pI r d : ℕ) : ℤ)))
          = (pI r d : ℝ) * ((r:ℝ) * (-Real.log (pxi r))) := by
        rw [Real.log_zpow]; push_cast; ring
      rw [hz]
      calc (pI r d : ℝ) * ((r:ℝ) * (-Real.log (pxi r))) ≤ (pI r d : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hxlog (by positivity)
        _ = (pI r d : ℝ) := by ring
    have h3 : (pI r d : ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(d:ℝ)) := by
      have hnn : (0:ℝ) ≤ 50 * Real.log (2*(r:ℝ)*(d:ℝ)) := by
        have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
        have h1 : (1:ℝ) ≤ 2*(r:ℝ)*(d:ℝ) := by nlinarith [hr2, hd1]
        nlinarith [Real.log_nonneg h1]
      have := Nat.floor_le hnn
      simpa [pI] using this
    calc Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ))
        = Real.log 2 + Real.log (pxi r ^ (-((r * pI r d : ℕ) : ℤ))) + Real.log (pS r d h : ℝ) :=
          h1a.trans (by rw [h1b])
      _ ≤ Real.log 2 + (pI r d : ℝ) + Real.log (pS r d h : ℝ) := by linarith
      _ ≤ Real.log 2 + 50 * Real.log (2*(r:ℝ)*(d:ℝ)) + Real.log (pS r d h : ℝ) := by linarith
  -- Step 3: assemble a single upper bound for the left-hand side.
  have hfact : Real.log (r.factorial : ℝ) ≤ (r:ℝ) * Real.log (r:ℝ) := h10_log_factorial_le r
  have hstep2 : 2*(r:ℝ)*((v:ℝ)*Real.log 2 + Real.log (d:ℝ))
      ≤ 2*(r:ℝ)*((h:ℝ)+1) + 2*(r:ℝ)*Real.log (d:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2*(r:ℝ))
    nlinarith [h]
  have hstepP : 2*Real.log (∏ j, σ j) ≤ 2*(∏ j, σ j) := by
    have := Real.log_le_self (le_of_lt hPpos); linarith
  have hstepS : Real.log (pS r d h : ℝ) ≤ Real.log (16*(r:ℝ)*(d:ℝ)*(h:ℝ)) := by rw [hSpush]
  have hLHS : Real.log N + Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ))
      ≤ (r:ℝ) * Real.log (r:ℝ) + 2*(r:ℝ)*((h:ℝ)+1) + 2*(r:ℝ)*Real.log (d:ℝ)
        + Real.log 2 + 50*Real.log (2*(r:ℝ)*(d:ℝ)) + Real.log (16*(r:ℝ)*(d:ℝ)*(h:ℝ))
        + 2*(∏ j, σ j) := by
    linarith [hNle, hlogX, hfact, hstep2, hstepP, hstepS]
  -- Step 4: the numeric core: `TL < log π + C1`.
  have hTL : (r:ℝ) * Real.log (r:ℝ) + 2*(r:ℝ)*((h:ℝ)+1) + 2*(r:ℝ)*Real.log (d:ℝ)
      + Real.log 2 + 50*Real.log (2*(r:ℝ)*(d:ℝ)) + Real.log (16*(r:ℝ)*(d:ℝ)*(h:ℝ))
      ≤ 124 * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 := TL_bound hr hd hh
  have hC1low : 18874368 * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 ≤ h10C1 r d h := C1_lower hr hd hh
  have hnum : (r:ℝ) * Real.log (r:ℝ) + 2*(r:ℝ)*((h:ℝ)+1) + 2*(r:ℝ)*Real.log (d:ℝ)
      + Real.log 2 + 50*Real.log (2*(r:ℝ)*(d:ℝ)) + Real.log (16*(r:ℝ)*(d:ℝ)*(h:ℝ))
      < Real.log Real.pi + h10C1 r d h := by
    have h2 : (124:ℝ) * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2
        ≤ 18874368 * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 := by
      have hp : (0:ℝ) ≤ (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 := by positivity
      nlinarith [hp]
    have h3 : (0:ℝ) < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
    linarith
  have hLHSnum : Real.log N + Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ))
      < Real.log Real.pi + h10C1 r d h + 2*(∏ j, σ j) := by linarith [hLHS, hnum]
  -- Step 5: combine `C1 + 2∏σ ≤ v log 2 + 2 d^r C1 ∏σ` with `9·2^r S D = 2 d^r C1 ∏σ`.
  have hdr1 : (1:ℝ) ≤ (d:ℝ)^r := one_le_pow₀ (by exact_mod_cast hd)
  have hPy : ((d:ℝ)^r)⁻¹ ≤ ∏ j, σ j := h10_prod_inv_pow_le hd σ hσ
  have hvL : (0:ℝ) ≤ (v:ℝ) * Real.log 2 := by positivity
  have hC1ge2 : 2 ≤ h10C1 r d h := by
    have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hh1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have ha' : (1:ℝ) ≤ (r:ℝ)^3 := by
      have h : (2:ℝ)^3 ≤ (r:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hr2 3
      norm_num at h; linarith
    have hc : (1:ℝ) ≤ (d:ℝ)^2 := one_le_pow₀ hd1
    have hprod : (1:ℝ) ≤ (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 := by
      have h2 : (1:ℝ) ≤ (r:ℝ)^3 * (h:ℝ) := by
        have := mul_le_mul ha' hh1 (by norm_num) (by positivity); simpa using this
      have := mul_le_mul h2 hc (by norm_num) (by positivity); simpa using this
    have h1 : (2:ℝ) ≤ 18874368 * (r:ℝ)^3 * (h:ℝ) * (d:ℝ)^2 := by nlinarith [hprod]
    linarith [C1_lower hr hd hh]
  have hfc : h10C1 r d h + 2*(∏ j, σ j)
      ≤ (v:ℝ)*Real.log 2 + 2*(d:ℝ)^r * h10C1 r d h * (∏ j, σ j) :=
    final_combine (r := r) hdr1 hC1ge2 hPy hvL
  have hkey : 9 * (2:ℝ)^r * (pS r d h : ℝ) * pD r d σ
      = 2 * (d:ℝ)^r * h10C1 r d h * (∏ j, σ j) := by
    rw [pD, hSpush, h10C1]
    rw [mul_pow, pow_succ]
    ring
  rw [hkey]
  linarith [hLHSnum, hfc]

end Work.BW

end

/- SOURCE: Submission.Work.BW.hmod_prod_zpow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

set_option linter.unusedVariables false

/-- The natural absolute value of an integer, coerced to `ℝ`, is its real absolute value. -/
lemma natAbs_cast_eq_abs (z : ℤ) : ((z.natAbs : ℝ)) = |(z : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  norm_num

/-- `hmod` is subadditive over a product of powers: if `hmod (η_a) (ℓ_a) ≤ σ_a` for all `a` and
`M ≠ 0`, then `hmod (∏_a η_a^{M_a}) (∑_a M_a ℓ_a) ≤ ∑_a |M_a| σ_a`.

*Proof:* `hmod β ℓ = max (h(β)/d) (max (‖ℓ‖/d) (1/d))` with `d = Module.finrank ℚ K`. Bound the
height term via `logHeight_prod_zpow_le` (`h(∏ η_a^{M_a}) ≤ ∑ |M_a| h(η_a)`, and
`h(η_a)/d ≤ hmod (η_a) (ℓ_a) ≤ σ_a`), the log term by the triangle inequality (and
`‖ℓ_a‖/d ≤ σ_a`), and the constant `1/d` by `σ_a ≥ hmod (η_a) (ℓ_a) ≥ 1/d` together with
`|M_a| ≥ 1` for some `a` (from `M ≠ 0`). -/
theorem hmod_prod_zpow_le {K : Type*} [Field K] [NumberField K] {r : ℕ} (η : Fin r → K)
    (hη : ∀ a, η a ≠ 0) (ℓ : Fin r → ℂ) (σ : Fin r → ℝ) (M : Fin r → ℤ) (hM : M ≠ 0)
    (hσ : ∀ a, hmod (η a) (ℓ a) ≤ σ a) :
    hmod (∏ a, η a ^ M a) (∑ a, (M a : ℂ) * ℓ a) ≤ ∑ a, |(M a : ℝ)| * σ a := by
  -- some coefficient is nonzero
  obtain ⟨k, hk⟩ : ∃ a, M a ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hM (funext h)
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hDnn : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  -- componentwise consequences of `hmod (η a) (ℓ a) ≤ σ a`
  have hheight : ∀ a, Height.logHeight₁ (η a) / D ≤ σ a :=
    fun a => le_trans (le_max_left _ _) (hσ a)
  have hlog : ∀ a, ‖ℓ a‖ / D ≤ σ a :=
    fun a => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hσ a)
  have hconst : ∀ a, 1 / D ≤ σ a :=
    fun a => le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hσ a)
  have hσnn : ∀ a, 0 ≤ σ a := fun a => le_trans (one_div_nonneg.mpr hDnn) (hconst a)
  rw [hmod, max_le_iff]
  refine ⟨?_, ?_⟩
  · -- height term
    calc Height.logHeight₁ (∏ a, η a ^ M a) / D
        ≤ (∑ a, ((M a).natAbs : ℝ) * Height.logHeight₁ (η a)) / D :=
          div_le_div_of_nonneg_right (logHeight_prod_zpow_le η M) hDnn
      _ = ∑ a, ((M a).natAbs : ℝ) * (Height.logHeight₁ (η a) / D) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a, ((M a).natAbs : ℝ) * σ a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hheight a) (Nat.cast_nonneg _)
      _ = ∑ a, |(M a : ℝ)| * σ a :=
          Finset.sum_congr rfl fun a _ => by rw [natAbs_cast_eq_abs]
  · rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · -- logarithmic term
      calc ‖∑ a, (M a : ℂ) * ℓ a‖ / D
          ≤ (∑ a, ‖(M a : ℂ) * ℓ a‖) / D :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hDnn
        _ = (∑ a, |(M a : ℝ)| * ‖ℓ a‖) / D := by
            congr 1
            exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Complex.norm_intCast]
        _ = ∑ a, |(M a : ℝ)| * (‖ℓ a‖ / D) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a, |(M a : ℝ)| * σ a :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hlog a) (abs_nonneg _)
    · -- constant term
      have hone : 1 ≤ |(M k : ℝ)| := by
        have h1 : 1 ≤ (M k).natAbs := by have := Int.natAbs_pos.mpr hk; omega
        calc (1 : ℝ) ≤ ((M k).natAbs : ℝ) := by exact_mod_cast h1
          _ = |(M k : ℝ)| := natAbs_cast_eq_abs _
      have hsingle : |(M k : ℝ)| * σ k ≤ ∑ a, |(M a : ℝ)| * σ a :=
        Finset.single_le_sum (f := fun a => |(M a : ℝ)| * σ a)
          (fun a _ => mul_nonneg (abs_nonneg _) (hσnn a)) (Finset.mem_univ k)
      calc 1 / D ≤ σ k := hconst k
        _ ≤ |(M k : ℝ)| * σ k := le_mul_of_one_le_left (hσnn k) hone
        _ ≤ ∑ a, |(M a : ℝ)| * σ a := hsingle

end Work.BW

end

/- SOURCE: Submission.Work.BW.exp_lamP_prod -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Linearity of `lamP` in the coefficient matrix: replacing `L` by a `ℤ`-combination `Q` of
its rows multiplies the linear form by the corresponding coefficients. -/
theorem lamP_sum {K : Type*} [Field K] {n r ρ : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (A : Fin ρ → Fin r → ℤ) (Q : Fin ρ → Fin n → ℤ)
    (hQ : ∀ j i, Q j i = ∑ a, A j a * L a i) (j : Fin ρ) :
    lamP φ α v Q j = ∑ a, (A j a : ℂ) * lamP φ α v L a := by
  have hQc : ∀ i, (Q j i : ℂ) = ∑ a, (A j a : ℂ) * (L a i : ℂ) := by
    intro i
    rw [hQ j i, Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  have h1 : ∑ i, (Q j i : ℂ) * Complex.log (φ (α i)) =
      ∑ a, (A j a : ℂ) * ∑ i, (L a i : ℂ) * Complex.log (φ (α i)) := by
    calc ∑ i, (Q j i : ℂ) * Complex.log (φ (α i))
        = ∑ i, (∑ a, (A j a : ℂ) * (L a i : ℂ)) * Complex.log (φ (α i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hQc i]
      _ = ∑ i, ∑ a, (A j a : ℂ) * (L a i : ℂ) * Complex.log (φ (α i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ a, ∑ i, (A j a : ℂ) * (L a i : ℂ) * Complex.log (φ (α i)) := by
          rw [Finset.sum_comm]
      _ = ∑ a, (A j a : ℂ) * ∑ i, (L a i : ℂ) * Complex.log (φ (α i)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  simp only [lamP]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- If `exp (lamP φ α v L a) = φ (α' a)` for all `a` and `Q_j i = ∑_a A_ja L_a i`, then
`exp (lamP φ α v Q j) = φ (∏_a (α'_a)^{A_ja})` and that product is nonzero.

*Proof:* `lamP φ α v Q j = ∑_a (A_ja : ℂ) * lamP φ α v L a` (linearity in the matrix, via
`Finset.sum_comm` and `Int.cast_sum`/`Int.cast_mul`), then `Complex.exp_sum`,
`Complex.exp_int_mul`, `map_prod`, `map_zpow₀` (as in
`Submission.Work.BW.phi_prod_zpow_exp`), and `Finset.prod_ne_zero_iff`/`zpow_ne_zero`. -/
theorem exp_lamP_prod {K : Type*} [Field K] {n r ρ : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (A : Fin ρ → Fin r → ℤ) (Q : Fin ρ → Fin n → ℤ)
    (α' : Fin r → K) (hQ : ∀ j i, Q j i = ∑ a, A j a * L a i)
    (hα' : ∀ a, α' a ≠ 0) (h : ∀ a, Complex.exp (lamP φ α v L a) = φ (α' a)) :
    ∀ j, Complex.exp (lamP φ α v Q j) = φ (∏ a, α' a ^ (A j a)) ∧
      (∏ a, α' a ^ (A j a)) ≠ 0 := by
  intro j
  have hlin := lamP_sum φ α v L A Q hQ j
  constructor
  · rw [hlin]
    exact (phi_prod_zpow_exp φ α' hα' (fun a => lamP φ α v L a) h (A j)).symm
  · exact Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hα' a)

end Work.BW

end

/- SOURCE: Submission.Work.BW.lamP_linearIndependent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `ℚ`-linear map attached to the family of logs `log (φ (α_i))`:
`w ↦ ∑ᵢ wᵢ · log (φ (αᵢ))`. Its kernel is trivial exactly when the logs are
`ℚ`-linearly independent. This is the map through which `lamP` factors:
`lamP φ α v L a = (2^v)⁻¹ · lamComb φ α (fun i => L a i)`. -/
noncomputable def lamComb {K : Type*} [Field K] {n : ℕ} (φ : K →+* ℂ) (α : Fin n → K) :
    (Fin n → ℚ) →ₗ[ℚ] ℂ where
  toFun w := ∑ i, (w i : ℂ) * Complex.log (φ (α i))
  map_add' x y := by
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, Rat.smul_def, Finset.mul_sum, Rat.cast_mul, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

/-- If the logs `log (φ (α_i))` are `ℚ`-linearly independent and the rows of `L` are
`ℚ`-linearly independent, then the family `a ↦ lamP φ α v L a` is `ℚ`-linearly independent.

*Proof:* `0 = ∑_a c_a lamP φ α v L a` gives
`0 = ((2:ℂ)^v)⁻¹ ∑_i (∑_a c_a L_a i) log (φ (α_i))`, so `∑_a c_a L_a i = 0` for every `i` by
independence of the logs, hence `c = 0` by independence of the rows. -/
theorem lamP_linearIndependent {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (v : ℕ) (L : Fin r → Fin n → ℤ)
    (hlog : LinearIndependent ℚ (fun i => Complex.log (φ (α i))))
    (hL : LinearIndependent ℚ (fun a i => (L a i : ℚ))) :
    LinearIndependent ℚ (fun a => lamP φ α v L a) := by
  -- `lamP` factors as `(2^v)⁻¹ • (lamComb ∘ rows)`; a composition of injective `ℚ`-linear
  -- maps preserves linear independence.
  rw [Fintype.linearIndependent_iff] at hlog
  have hs : ((2 : ℂ) ^ v)⁻¹ ≠ 0 := by simp
  have hker : LinearMap.ker (lamComb φ α) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    funext i
    exact hlog w (by simpa [lamComb, Rat.smul_def] using hw) i
  have h1 : LinearIndependent ℚ (fun a : Fin r => lamComb φ α (fun i => (L a i : ℚ))) :=
    hL.map' (lamComb φ α) hker
  have h2 : LinearIndependent ℚ (fun a : Fin r =>
      (LinearMap.mulLeft ℚ ((2 : ℂ) ^ v)⁻¹) (lamComb φ α (fun i => (L a i : ℚ)))) :=
    h1.map' (LinearMap.mulLeft ℚ ((2 : ℂ) ^ v)⁻¹) (by
      rw [LinearMap.ker_eq_bot']
      intro z hz
      rw [LinearMap.mulLeft_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_left hs)
  have hV : ∀ a, lamP φ α v L a = ((2 : ℂ) ^ v)⁻¹ * lamComb φ α (fun i => (L a i : ℚ)) := by
    intro a
    simp [lamP, lamComb, Rat.cast_intCast]
  simpa only [LinearMap.mulLeft_apply, hV] using h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.kappa_rank_drop -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `kappa n d ρ v c = (64 n d)^{r-ρ} · kappa n d r v c` for `ρ ≤ r ≤ n`.

*Proof:* `kappa n d r v c = (64nd)^{n-r} · K` with `K = (n!/2^{n-1}) · min(c/2^v) 1` independent of
`r`; `n - ρ = (n - r) + (r - ρ)` under `ρ ≤ r ≤ n`, then `pow_add`. -/
theorem kappa_rank_drop {n d r ρ v : ℕ} (c : ℝ) (hρr : ρ ≤ r) (hrn : r ≤ n) :
    kappa n d ρ v c = (64 * n * d : ℝ) ^ (r - ρ) * kappa n d r v c := by
  have hK : n - ρ = (n - r) + (r - ρ) := by omega
  unfold kappa
  rw [hK, pow_add]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.norm_mul_lt_of_log -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Combinatorial core: if `log N + log c < b + X` and `log Lam ≤ −X` with `N, c, Lam > 0`,
then `N · c · Lam < exp b`. Obtained by exponentiating: `N·c < exp(b+X) = exp b · exp X` and
`Lam ≤ exp(−X)`. -/
lemma log_transfer {N c Lam b X : ℝ} (hN : 0 < N) (hc : 0 < c) (hLam : 0 < Lam)
    (h1 : Real.log N + Real.log c < b + X) (h2 : Real.log Lam ≤ -X) :
    N * c * Lam < Real.exp b := by
  have hA : 0 < N * c := mul_pos hN hc
  have hexpb : 0 < Real.exp b := Real.exp_pos b
  have hX : 0 < Real.exp X := Real.exp_pos X
  have h3 : Real.log (N * c) < Real.log (Real.exp (b + X)) := by
    rw [Real.log_exp, Real.log_mul (ne_of_gt hN) (ne_of_gt hc)]
    exact h1
  have h4 : N * c < Real.exp b * Real.exp X := by
    have h := (Real.log_lt_log_iff hA (Real.exp_pos (b + X))).mp h3
    rwa [Real.exp_add] at h
  have h5 : Lam ≤ Real.exp (-X) := by
    have h := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log hLam] at h
  have h6 : N * c * Lam < Real.exp b * Real.exp X * Real.exp (-X) :=
    mul_lt_mul h4 h5 hLam (le_of_lt (mul_pos hexpb hX))
  have hE : Real.exp b * Real.exp X * Real.exp (-X) = Real.exp b := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [hE] at h6

/-- If `log N + log(2 ξ^{-rI} S) < log π + v log 2 + 9·2^r S D` and `log λ ≤ −9·2^r S D`, then
`N · 2^{−v} · λ < π/𝒮` where `𝒮 = calS r d h = 2 ξ^{-rI} S`, `S = pS r d h`, `D = pD r d σ`,
`ξ = pxi r`, `I = pI r d`. This is the exp/log transfer of BW §21 (the output of `h10_log_bound`
plus hypothesis (10) gives the `hΛ` input of `multiplicity_prop`).
*Proof:* `λ ≤ exp(−X)` with `X = 9·2^r S D`; `log(N·2^{−v}·exp(−X)) = log N − v log2 − X <
log π − log 𝒮 = log(π/𝒮)` using the hypothesis (`Real.log_mul`, `Real.log_inv`,
`Real.log_pow`, `Real.log_exp`), then `Real.exp_lt_exp` (all quantities positive: `ξ > 0` for
`r ≥ 2`, `S > 0`, `N > 0`, `λ > 0`). -/
theorem norm_mul_lt_of_log {d h r v : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (σ : Fin r → ℝ) (N Lam : ℝ) (hN : 0 < N) (hLam : 0 < Lam)
    (hlog : Real.log N + Real.log (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ)) <
        Real.log Real.pi + (v : ℝ) * Real.log 2 + 9 * 2 ^ r * (pS r d h : ℝ) * pD r d σ)
    (h10 : Real.log Lam ≤ -(9 * 2 ^ r * (pS r d h : ℝ) * pD r d σ)) :
    N * ((2 : ℝ) ^ v)⁻¹ * Lam < Real.pi / calS r d h := by
  -- unfold `calS` so that the hypothesis and the goal refer to the same expression
  change N * ((2 : ℝ) ^ v)⁻¹ * Lam <
    Real.pi / (2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ))
  set e : ℝ := 2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ) with he
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  have hh0 : 0 < h := by omega
  have hSpos : (0 : ℝ) < (pS r d h : ℝ) := by
    rw [pS]; positivity
  have hxi : 0 < pxi r := by
    rw [pxi]
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hle : (0.536 : ℝ) / r ≤ 0.536 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr2
    have h2 : (0.536 : ℝ) / 2 < 1 := by norm_num
    linarith
  have hcpos : 0 < e := by rw [he]; positivity
  have key := log_transfer hN hcpos hLam hlog h10
  have hexpb : Real.exp (Real.log Real.pi + (v : ℝ) * Real.log 2) = Real.pi * (2 : ℝ) ^ v := by
    rw [Real.exp_add, Real.exp_log Real.pi_pos]
    congr 1
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hexpb] at key
  have h2vpos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  rw [lt_div_iff₀ hcpos]
  have h := mul_lt_mul_of_pos_right key (inv_pos.mpr h2vpos)
  have hrhs : (Real.pi * (2 : ℝ) ^ v) * ((2 : ℝ) ^ v)⁻¹ = Real.pi := by
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt h2vpos), mul_one]
  rw [hrhs] at h
  rwa [show (N * e * Lam) * ((2 : ℝ) ^ v)⁻¹ = N * ((2 : ℝ) ^ v)⁻¹ * Lam * e by ring] at h

end Work.BW

end

/- SOURCE: Submission.Work.BW.group_reduction -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `group_reduction`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

open Complex

/-- Column form of an integral relation `∑_a B_a L_a = N b`, for any ring. -/
private lemma bwLocal914_col_sum_eq {n r : ℕ} {R : Type*} [Ring R] (B : Fin r → ℤ)
    (L : Fin r → Fin n → ℤ) (b : Fin n → ℤ) (N : ℤ)
    (h : ∀ j, ∑ a, B a * L a j = N * b j) (j : Fin n) :
    (∑ i, (B i : R) * (L i j : R)) = (N : R) * (b j : R) := by
  have hcast : ((N * b j : ℤ) : R) = (N : R) * (b j : R) := by push_cast; ring
  rw [← hcast, ← h j, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul]

/-- Linearity of `lamP` in the matrix. -/
lemma lamP_lin {K : Type*} [Field K] {n r ρ : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (v : ℕ) (L : Fin r → Fin n → ℤ) (A : Fin ρ → Fin r → ℤ) (j : Fin ρ) :
    lamP φ α v (fun (j' : Fin ρ) (i : Fin n) => ∑ a, A j' a * L a i) j
      = ∑ a, (A j a : ℂ) * lamP φ α v L a := by
  have key : ∀ i : Fin n,
      ((∑ a, A j a * L a i : ℤ) : ℂ) = ∑ a, (A j a : ℂ) * (L a i : ℂ) := by
    intro i
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun a _ => Int.cast_mul _ _
  simp only [lamP, key]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- BW §21 (same interface as dispatched `PolyOut`/`analytic_core`). Feed `P` into
`multiplicity_prop` with `𝒟 = calD`, `𝒮 = calS`, `𝒯 = calT`, the **half split**
`Sq = halfSplit r 𝒮`, `Tq = halfSplit r 𝒯` (not BW's equal split `𝒮/(r+1)`, which breaks (5) at
`m = 0` for `r ≥ 7198`), weights `a = σ`, `ℓ = lamP`, `c_m = derVec b k L (ι m)`, and `B` an
integral multiple of the rational `B` with `b = ∑ Bᵢ Lᵢ` (the denominator is `≤ r!∏(2^v d σ_j)`,
absorbed by (10)). Conditions from `split_conditions`, (30) from `rank_drop_numerics`; build
`L' = 𝓛 ∘ L`, `α''`, `σ' = ℛ` as in BW p. 59–60. -/
theorem group_reduction {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (c : ℝ) (hst : Standing φ α b k c)
    (hr : 2 ≤ r) (v : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (ι : Fin (r - 1) → Fin n) (hι : IotaOK b k L ι)
    (h10 : Real.log ‖lam φ α b‖ ≤
        -(9 * 2 ^ r * (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) *
          pD r (Module.finrank ℚ K) σ))
    (P : MvPolynomial (Fin (r + 1)) ℂ) (hP : PolyOut φ α b k v L ι σ P) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ < r ∧ ∃ (L' : Fin ρ → Fin n → ℤ) (α'' : Fin ρ → K) (σ' : Fin ρ → ℝ),
      BH φ α b v c ρ L' α'' σ' := by
  classical
  obtain ⟨hn2, hαne, hlogind, hgcd, hbk, hhmax, hXbw, hc1, hc2⟩ := hst
  obtain ⟨hLind, hbspan, hα'exp, hKum, hσpos, hσhmod, hσrow, hσprod⟩ := hBH
  obtain ⟨hPne, hPdeg0, hPdegj, hPvan⟩ := hP
  set dd : ℕ := Module.finrank ℚ K with hdd
  set hh : ℕ := ph (hL b dd) v with hhh
  have hd1 : 1 ≤ dd := by rw [hdd]; exact Module.finrank_pos
  have hdR : (0 : ℝ) < (dd : ℝ) := by exact_mod_cast hd1
  have hbk0 : b ≠ 0 := fun hb => hbk (by simp [hb])
  have hrn : r ≤ n := by
    have h := hLind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  -- `h ≥ 1`, `v log 2 ≤ h + 1`
  have hhL : (1 : ℝ) ≤ hL b dd := le_trans (Xbw_ge_one n dd hn2 hd1) hXbw
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hvlog : (0 : ℝ) ≤ (v : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg v) hlog2
  have hh1 : 1 ≤ hh := by
    rw [hhh, ph]
    apply Nat.le_floor
    push_cast
    linarith
  have hv1 : (v : ℝ) * Real.log 2 ≤ (hh : ℝ) + 1 := by
    rw [hhh, ph]
    have hlt := Nat.lt_floor_add_one (hL b dd + (v : ℝ) * Real.log 2)
    have hnn : (0 : ℝ) ≤ hL b dd := le_trans (le_of_lt (one_div_pos.mpr hdR)) (le_max_right _ _)
    push_cast at hlt ⊢
    linarith
  -- `σ` bounds
  have hσinv : ∀ j : Fin r, 1 / (dd : ℝ) ≤ σ j := by
    intro j
    have h := hσhmod j
    simp only [hmod] at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h
  have hmh : ∀ i : Fin n, 1 / (dd : ℝ) ≤ BakerWustholz.modifiedHeight φ (α i) := by
    intro i
    simp only [BakerWustholz.modifiedHeight]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hrowsum : ∀ a : Fin r, (∑ i, |(L a i : ℝ)|) ≤ (dd : ℝ) * (2 : ℝ) ^ v * σ a := by
    intro a
    have h1 : (∑ i, |(L a i : ℝ)|) ≤
        (dd : ℝ) * ∑ i, |(L a i : ℝ)| * BakerWustholz.modifiedHeight φ (α i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hmul : |(L a i : ℝ)| * (1 / (dd : ℝ)) ≤
          |(L a i : ℝ)| * BakerWustholz.modifiedHeight φ (α i) :=
        mul_le_mul_of_nonneg_left (hmh i) (abs_nonneg _)
      have h2 : |(L a i : ℝ)| / (dd : ℝ) ≤
          |(L a i : ℝ)| * BakerWustholz.modifiedHeight φ (α i) := by
        simpa [div_eq_mul_inv] using hmul
      have h3 := (div_le_iff₀ hdR).mp h2
      linarith
    calc (∑ i, |(L a i : ℝ)|) ≤ (dd : ℝ) * ∑ i, |(L a i : ℝ)| * BakerWustholz.modifiedHeight φ (α i) := h1
      _ ≤ (dd : ℝ) * ((2 : ℝ) ^ v * σ a) := by
            apply mul_le_mul_of_nonneg_left (hσrow a) (le_of_lt hdR)
      _ = (dd : ℝ) * (2 : ℝ) ^ v * σ a := by ring
  -- `lamP` rows are `ℚ`-independent
  have hlLind : LinearIndependent ℚ (fun i : Fin r => lamP φ α v L i) :=
    lamP_linearIndependent φ α v L hlogind hLind
  -- `𝒟`, `hdeg`, `h𝒟0`
  have hdeg : ∀ j : Fin (r + 1), (P.degreeOf j : ℝ) ≤ calD r dd hh σ j := by
    intro j
    induction j using Fin.cases with
    | zero => simpa [calD, Fin.cons_zero] using hPdeg0
    | succ i => simpa [calD, Fin.cons_succ] using hPdegj i
  have hD0 : 1 ≤ calD r dd hh σ 0 := by
    simp only [calD, Fin.cons_zero]
    have h2 : (1 : ℝ) ≤ (pD0 r dd σ : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (pD0 r dd σ : ℝ) := Nat.cast_nonneg _
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (hh : ℝ) * ((pD0 r dd σ : ℝ) + 1) := by
            exact mul_le_mul (by exact_mod_cast hh1) h2 (by norm_num) (by positivity)
  -- the half split satisfies the exclusion conditions
  obtain ⟨hSa, hTa, hSsum, hTsum, hE0, hE1, hE2, hE3⟩ :=
    split_conditions (r := r) (d := dd) (h := hh) hr hd1 hh1 σ hσinv
  -- the vanishing hypothesis
  have hvan : ∀ s : ℕ, (s : ℝ) ≤ calS r dd hh → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ calT r dd σ →
      MvPolynomial.eval (ptS (fun i => lamP φ α v L i) s)
        (applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) t0 t P) = 0 := by
    intro s hs t0 t ht
    exact hPvan s hs t0 t ht
  -- the integral relation `∑ B_a L_a = N b`
  obtain ⟨N, B, hNne, hBne, hBrel, hNbound⟩ :=
    exists_denom_multiple (by omega : 1 ≤ r) L b hbk0 hLind hbspan
  -- `B` is annihilated by the `∂*` operators
  have hcB : ∀ m : Fin (r - 1), ∑ i, ((derVec b k L (ι m) i : ℚ) * (B i : ℚ)) = 0 := by
    intro m
    have hcol : ∀ j : Fin n, (∑ i, (B i : ℚ) * (L i j : ℚ)) = (N : ℚ) * (b j : ℚ) :=
      fun j => bwLocal914_col_sum_eq B L b N hBrel j
    have hswap : ∀ j : Fin n, (∑ i, (L i j : ℚ) * (B i : ℚ)) =
        (N : ℚ) * (b j : ℚ) := by
      intro j
      rw [show (∑ i, (L i j : ℚ) * (B i : ℚ)) = (∑ i, (B i : ℚ) * (L i j : ℚ)) from
        Finset.sum_congr rfl (fun i _ => by ring)]
      exact hcol j
    have e1 : (∑ i, (b k : ℚ) * (L i (ι m) : ℚ) * (B i : ℚ)) =
        (b k : ℚ) * ((N : ℚ) * (b (ι m) : ℚ)) := by
      trans (b k : ℚ) * ∑ i, (L i (ι m) : ℚ) * (B i : ℚ)
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · rw [hswap (ι m)]
    have e2 : (∑ i, (b (ι m) : ℚ) * (L i k : ℚ) * (B i : ℚ)) =
        (b (ι m) : ℚ) * ((N : ℚ) * (b k : ℚ)) := by
      trans (b (ι m) : ℚ) * ∑ i, (L i k : ℚ) * (B i : ℚ)
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · rw [hswap k]
    simp only [derVec]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, e1, e2]
    ring
  -- the linear form of `B` is `2^{-v} N Λ`
  have hsum_lamP : ∑ i, (B i : ℂ) * lamP φ α v L i =
      (((2 : ℂ) ^ v)⁻¹ * (N : ℂ)) * lam φ α b := by
    simp only [lamP, lam]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    trans (((2 : ℂ) ^ v)⁻¹ * Complex.log (φ (α j))) * ∑ i, (L i j : ℂ) * (B i : ℂ)
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [show (∑ i, (L i j : ℂ) * (B i : ℂ)) = (∑ i, (B i : ℂ) * (L i j : ℂ)) from
        Finset.sum_congr rfl (fun i _ => by ring),
        bwLocal914_col_sum_eq B L b N hBrel j]
      ring
  have hnorm : ‖(((2 : ℂ) ^ v)⁻¹ * (N : ℂ)) * lam φ α b‖ =
      (N.natAbs : ℝ) * ((2 : ℝ) ^ v)⁻¹ * ‖lam φ α b‖ := by
    have h1 : |(N : ℝ)| = (N.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have h2 : ‖((2 : ℂ) ^ v)⁻¹‖ = ((2 : ℝ) ^ v)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_ofNat]
    have h3 : ‖(N : ℂ)‖ = (N.natAbs : ℝ) := by
      rw [Complex.norm_intCast, h1]
    rw [norm_mul, norm_mul, h2, h3]
    ring
  have hcalSpos : (0 : ℝ) < calS r dd hh := by
    have hxi : (0 : ℝ) < pxi r := by
      have : (0.536 : ℝ) / r < 1 := by
        rw [div_lt_one (by exact_mod_cast (by omega : 0 < r))]
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        linarith
      simp only [pxi]; linarith
    have hSpos : (0 : ℝ) < (pS r dd hh : ℝ) := by
      have : 0 < pS r dd hh := by
        simp only [pS]; positivity
      exact_mod_cast this
    have hz : (0 : ℝ) < pxi r ^ (-((r * pI r dd : ℕ) : ℤ)) := zpow_pos hxi _
    simp only [calS]; positivity
  have hNabs_pos : (0 : ℝ) < (N.natAbs : ℝ) := by
    exact_mod_cast (Int.natAbs_pos.mpr hNne)
  have hNb : (N.natAbs : ℝ) ≤
      (r.factorial : ℝ) * ((2 : ℝ) ^ v * (dd : ℝ)) ^ (2 * r) * (∏ j, σ j) ^ 2 := by
    have hℓ : ∏ a : Fin r, ((∑ i, |(L a i : ℝ)|)) ^ 2 ≤
        ∏ a : Fin r, ((dd : ℝ) * (2 : ℝ) ^ v * σ a) ^ 2 := by
      apply Finset.prod_le_prod
      · intro a _
        positivity
      · intro a _
        exact pow_le_pow_left₀ (by positivity) (hrowsum a) 2
    have h2 : ∏ a : Fin r, ((dd : ℝ) * (2 : ℝ) ^ v * σ a) ^ 2 =
        ((dd : ℝ) * (2 : ℝ) ^ v) ^ (2 * r) * (∏ a, σ a) ^ 2 := by
      have e1 : ∀ a : Fin r, ((dd : ℝ) * (2 : ℝ) ^ v * σ a) ^ 2 =
          ((dd : ℝ) * (2 : ℝ) ^ v) ^ 2 * (σ a) ^ 2 := fun a => by ring
      simp only [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow]
      ring
    calc (N.natAbs : ℝ) ≤ (r.factorial : ℝ) * ∏ a, ((∑ i, |(L a i : ℝ)|)) ^ 2 := hNbound
      _ ≤ (r.factorial : ℝ) * ∏ a, ((dd : ℝ) * (2 : ℝ) ^ v * σ a) ^ 2 :=
            mul_le_mul_of_nonneg_left hℓ (by positivity)
      _ = (r.factorial : ℝ) * ((2 : ℝ) ^ v * (dd : ℝ)) ^ (2 * r) * (∏ j, σ j) ^ 2 := by
            rw [h2]; ring
  have hlogb := h10_log_bound (d := dd) (h := hh) (r := r) (v := v)
    hr hd1 hh1 hv1 σ hσinv (N.natAbs : ℝ) hNabs_pos hNb
  have hlamB : ‖∑ i, (B i : ℂ) * lamP φ α v L i‖ < Real.pi / calS r dd hh := by
    rw [hsum_lamP, hnorm]
    rcases eq_or_ne (lam φ α b) 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]
      exact div_pos Real.pi_pos hcalSpos
    · exact norm_mul_lt_of_log hr hd1 hh1 σ (N.natAbs : ℝ) ‖lam φ α b‖ hNabs_pos
        (norm_pos_iff.mpr h0) hlogb h10
  -- BW §10 (P86* route)
  have hmp := multiplicity_prop (r := r) hr P hPne (calD r dd hh σ) hdeg hD0
      (calS r dd hh) (calT r dd σ) (halfSplit r (calS r dd hh)) (halfSplit r (calT r dd σ))
      hSa hTa hSsum hTsum hE0 hE1 hE2 hE3
      B hBne (fun m i => (derVec b k L (ι m) i : ℚ)) hι.2 hcB
      (fun i => lamP φ α v L i) hlLind hlamB hvan
  obtain ⟨ρ, hρ1, hρr, hmp'⟩ := hmp
  obtain ⟨M, hMPrim, hMB, J, hJcard, hcase⟩ := hmp' σ hσpos
  have hρr' : ρ ≤ r := le_of_lt hρr
  -- rank-drop bound for the new height product
  have hRle : ∏ j, ∑ i, σ i * |(M j i : ℝ)| ≤ (64 * r * dd : ℝ) ^ (r - ρ) * ∏ j, σ j := by
    have hrd := rank_drop_numerics hr hd1 hh1 σ hσinv ρ hρ1 hρr J hJcard
    rcases hcase with hA | hB
    · set F : ℝ := ((halfSplit r (calS r dd hh) (ρ - 1) : ℝ) + 1) *
          ((halfSplit r (calT r dd σ) (ρ - 1) + (ρ - 1)).choose (ρ - 1) : ℝ) with hF
      have hFpos : (0 : ℝ) < F := by
        rw [hF]
        exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega))
      have hA' : (∏ j, ∑ i, σ i * |(M j i : ℝ)|) * F ≤
          constA r ρ * ∏ i ∈ J, (σ i * calD r dd hh σ i.succ) := by
        rw [hF]; simpa only [mul_assoc] using hA
      have hrdA : constA r ρ * ∏ i ∈ J, (σ i * calD r dd hh σ i.succ) ≤
          (64 * r * dd : ℝ) ^ (r - ρ) * (∏ j, σ j) * F := by
        rw [hF]; simpa only [mul_assoc] using hrd.1
      exact le_of_mul_le_mul_right (le_trans hA' hrdA) hFpos
    · set F : ℝ := ((halfSplit r (calS r dd hh) ρ : ℝ) + 1) *
          ((halfSplit r (calT r dd σ) ρ + ρ).choose ρ : ℝ) with hF
      have hFpos : (0 : ℝ) < F := by
        rw [hF]
        exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega))
      have hA' : (∏ j, ∑ i, σ i * |(M j i : ℝ)|) * F ≤
          constB r ρ * calD r dd hh σ 0 * ∏ i ∈ J, (σ i * calD r dd hh σ i.succ) := by
        rw [hF]; simpa only [mul_assoc] using hB
      have hrdA : constB r ρ * calD r dd hh σ 0 * ∏ i ∈ J, (σ i * calD r dd hh σ i.succ) ≤
          (64 * r * dd : ℝ) ^ (r - ρ) * (∏ j, σ j) * F := by
        rw [hF]; simpa only [mul_assoc] using hrd.2
      exact le_of_mul_le_mul_right (le_trans hA' hrdA) hFpos
  -- the reduced basic hypothesis
  set L' : Fin ρ → Fin n → ℤ := fun j i => ∑ a, M j a * L a i with hL'
  set α'' : Fin ρ → K := fun j => ∏ a, (α' a) ^ (M j a) with hα''
  set σ' : Fin ρ → ℝ := fun j => ∑ a, |(M j a : ℝ)| * σ a with hσ''
  refine ⟨ρ, hρ1, hρr, L', α'', σ', ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) the new rows are `ℚ`-independent
    have hMl : LinearIndependent ℚ (fun j a => (M j a : ℚ)) := hMPrim.1
    have key : (fun j i => ((L' j i : ℤ) : ℚ)) = fun j i => ∑ a, (M j a : ℚ) * (L a i : ℚ) := by
      funext j i
      simp only [hL', Int.cast_sum]
      exact Finset.sum_congr rfl (fun a _ => Int.cast_mul _ _)
    rw [key]
    let Φ : (Fin r → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun x i => ∑ a, x a * (L a i : ℚ)
        map_add' := by
          intro x y
          ext i
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro q x
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
          apply Finset.sum_congr rfl
          intro a _
          ring }
    have hker : Φ.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      rw [Fintype.linearIndependent_iff] at hLind
      funext a
      exact hLind (fun a => x a) (by ext i; simpa [Φ, smul_eq_mul] using congrFun hx i) a
    exact hMl.map' Φ hker
  · -- (2) `b` lies in the `ℚ`-span of the new rows
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hMB
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => β j / (N : ℚ), ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ j, (β j / (N : ℚ)) * ((L' j i : ℤ) : ℚ)) =
        (N : ℚ)⁻¹ * ∑ j, β j * ((L' j i : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv]
      ring
    have h2 : (∑ j, β j * ((L' j i : ℤ) : ℚ)) = (∑ a, (B a : ℚ) * (L a i : ℚ)) := by
      simp only [hL', Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [show (∑ j, β j * ((M j a : ℚ) * (L a i : ℚ))) =
          (∑ j, (β j * (M j a : ℚ)) * (L a i : ℚ)) from
        Finset.sum_congr rfl (fun j _ => by ring)]
      rw [← Finset.sum_mul]
      congr 1
      have := congrFun hβ a
      simpa [smul_eq_mul] using this
    have h3 : (∑ a, (B a : ℚ) * (L a i : ℚ)) = (N : ℚ) * (b i : ℚ) :=
      bwLocal914_col_sum_eq B L b N hBrel i
    rw [h1, h2, h3]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hNne : ((N : ℚ)) ≠ 0), one_mul]
  · -- (3) the new generators and their logarithms
    intro j
    have h := exp_lamP_prod φ α v L M L' α' (fun j i => by rw [hL']) (fun a => (hα'exp a).1)
      (fun a => (hα'exp a).2) j
    rw [hα'']
    exact ⟨h.2, h.1⟩
  · -- (4) Kummer condition
    exact KummerCond_comp (fun a => (hα'exp a).1) hKum M hMPrim
  · -- (5) positivity of the new heights
    intro j
    have hrowne : (fun a => M j a) ≠ 0 :=
      fun h => hMPrim.1.ne_zero j (funext fun a => by simp [h])
    obtain ⟨a0, ha0⟩ : ∃ a, M j a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hrowne (funext fun a => by simp [h a])
    rw [hσ'']
    have h1 : (1 : ℝ) ≤ |(M j a0 : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |M j a0| := Int.one_le_abs ha0
      exact_mod_cast h2
    have h3 : (0 : ℝ) < |(M j a0 : ℝ)| * σ a0 := mul_pos (by linarith) (hσpos a0)
    refine lt_of_lt_of_le h3 (Finset.single_le_sum (f := fun a => |(M j a : ℝ)| * σ a) ?_
      (Finset.mem_univ a0))
    intro a _
    exact mul_nonneg (abs_nonneg _) (le_of_lt (hσpos a))
  · -- (6) the `hmod` bound
    intro j
    have hrowne : (fun a => M j a) ≠ 0 :=
      fun h => hMPrim.1.ne_zero j (funext fun a => by simp [h])
    have h := hmod_prod_zpow_le (r := r) α' (fun a => (hα'exp a).1)
      (fun a => lamP φ α v L a) σ (fun a => M j a) hrowne hσhmod
    have hlin : lamP φ α v L' j = ∑ a, (M j a : ℂ) * lamP φ α v L a := by
      rw [hL']
      exact lamP_lin φ α v L M j
    rw [hlin, hα'', hσ'']
    exact h
  · -- (7) weighted row sums
    intro j
    have h1 : ∀ i, |(L' j i : ℝ)| ≤ ∑ a, |(M j a : ℝ)| * |(L a i : ℝ)| := by
      intro i
      have hcast : ((L' j i : ℤ) : ℝ) = ∑ a, (M j a : ℝ) * (L a i : ℝ) := by
        rw [hL', Int.cast_sum]
        exact Finset.sum_congr rfl (fun a _ => Int.cast_mul _ _)
      rw [hcast]
      calc |∑ a, (M j a : ℝ) * (L a i : ℝ)| ≤ ∑ a, |(M j a : ℝ) * (L a i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, |(M j a : ℝ)| * |(L a i : ℝ)| := by
            apply Finset.sum_congr rfl
            intro a _
            rw [abs_mul]
    have hmhpos : ∀ i, (0 : ℝ) < BakerWustholz.modifiedHeight φ (α i) :=
      fun i => lt_of_lt_of_le (one_div_pos.mpr hdR) (hmh i)
    rw [hσ'']
    calc ∑ i, |(L' j i : ℝ)| * BakerWustholz.modifiedHeight φ (α i)
        ≤ ∑ i, (∑ a, |(M j a : ℝ)| * |(L a i : ℝ)|) *
            BakerWustholz.modifiedHeight φ (α i) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (h1 i) (le_of_lt (hmhpos i))
      _ = ∑ a, |(M j a : ℝ)| *
            (∑ i, |(L a i : ℝ)| * BakerWustholz.modifiedHeight φ (α i)) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ ∑ a, |(M j a : ℝ)| * ((2 : ℝ) ^ v * σ a) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hσrow a) (abs_nonneg _))
      _ = (2 : ℝ) ^ v * ∑ a, |(M j a : ℝ)| * σ a := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
  · -- (8) the `kappa` bound
    have h2 : (64 * r * dd : ℝ) ^ (r - ρ) ≤ (64 * n * dd : ℝ) ^ (r - ρ) := by
      apply pow_le_pow_left₀ (by positivity)
      have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      nlinarith [hdR]
    calc ∏ j, σ' j = ∏ j, ∑ a, |(M j a : ℝ)| * σ a := by rw [hσ'']
      _ = ∏ j, ∑ a, σ a * |(M j a : ℝ)| := by
            apply Finset.prod_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro a _
            ring
      _ ≤ (64 * r * dd : ℝ) ^ (r - ρ) * ∏ j, σ j := hRle
      _ ≤ (64 * n * dd : ℝ) ^ (r - ρ) * ∏ j, σ j :=
            mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg (fun j _ => le_of_lt (hσpos j)))
      _ ≤ (64 * n * dd : ℝ) ^ (r - ρ) *
            (kappa n dd r v c * ∏ i, BakerWustholz.modifiedHeight φ (α i)) :=
            mul_le_mul_of_nonneg_left hσprod (by positivity)
      _ = kappa n dd ρ v c * ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
            rw [kappa_rank_drop (c := c) (hρr := hρr') (hrn := hrn)]
            ring

end Work.BW

/-! ## Status of this node (for the project lead)

The proof of `group_reduction` above is complete: it has no `sorry` of its own, it uses only
sibling nodes of this workspace, and it builds (`lake build Submission.Work.BW.group_reduction`).
At the time of writing `#print axioms Work.BW.group_reduction` reports
`[propext, sorryAx, Classical.choice, Quot.sound]`, where the single `sorryAx` is inherited from
other nodes that are still unfinished. The dependency chain, with the current state of each link:

* `Submission.Work.BW.split_conditions` (0.0-0.3k lines of real arithmetic, PROVED, axiom-clean);
* `Submission.Work.BW.rank_drop_numerics` (the §21 (30) check, PROVED, axiom-clean);
* `multiplicity_prop` -- PROVED except for its final assembly, which is still `:= by sorry`
  (`multiplicity_prop.lean:825`); its two ingredients `zero_estimate_stepwise` and
  `prim_basis_from_minors` are both PROVED and axiom-clean;
* `zero_estimate_stepwise` -- PROVED (axiom-clean except through `stab_step`);
* `stab_step` -- PROVED (its own file is `sorry`-free); it inherits its `sorryAx` from
  `refined_bezout` / `sum_minimalPrimes_le`, i.e. from `Submission/Work/BW/RB/A4.lean:258`
  (`Srel_spanned_le`, the dimension-refined generic chain of Philippon 3.3), which is the single
  remaining mathematical gap on this path; `wuestholz_length` and `coset_length` are now clean.

Nothing in *this* file needs changing. As soon as `Srel_spanned_le` and `multiplicity_prop` are
`sorry`-free and their oleans rebuilt, this node becomes axiom-clean and `declare_proven` applies.
-/

end

/- SOURCE: Submission.Work.BW.bw_numeric_fallback -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Elementary two-sided estimate for `log 2`, used to dominate the `2n` term. -/
private lemma bwLocal915_log_two_bounds : (2:ℝ)/3 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have h := Real.log_two_gt_d9
    have h' : (2:ℝ)/3 ≤ 0.6931471803 := by norm_num
    linarith
  · have h := Real.log_two_lt_d9
    have h' : (0.6931471808:ℝ) ≤ 1 := by norm_num
    linarith

/-- The Baker–Wüstholz constant is large enough to absorb the elementary
"fallback" bound `d^n (2n + d log 2)`. -/
theorem bw_numeric_fallback {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (d : ℝ) ^ n * (2 * (n : ℝ) + (d : ℝ) * Real.log 2) ≤
      BakerWustholz.C n d * Real.log 2 := by
  set L : ℝ := Real.log 2 with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]; exact Real.log_pos (by norm_num)
  obtain ⟨hL23, hL1⟩ := bwLocal915_log_two_bounds
  have hL23' : (2:ℝ)/3 ≤ L := by rw [hLdef]; exact hL23
  have hL1' : L ≤ 1 := by rw [hLdef]; exact hL1
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hdn : (0:ℝ) ≤ (d:ℝ) := by linarith
  -- Step 1: pull the `d` inside and pass from `d^n` to `d^(n+1)`.
  have h1 : 2 * (n:ℝ) + (d:ℝ) * L ≤ (d:ℝ) * (2 * (n:ℝ) + L) := by
    have h2n : (0:ℝ) ≤ 2 * (n:ℝ) := by positivity
    have hx : 2 * (n:ℝ) ≤ (d:ℝ) * (2 * (n:ℝ)) := by nlinarith [hd1, h2n]
    nlinarith [hx]
  have step1 : (d:ℝ)^n * (2*(n:ℝ) + (d:ℝ)*L) ≤ (d:ℝ)^(n+1) * (2*(n:ℝ)+L) := by
    have hdn0 : (0:ℝ) ≤ (d:ℝ)^n := by positivity
    calc (d:ℝ)^n * (2*(n:ℝ) + (d:ℝ)*L)
        ≤ (d:ℝ)^n * ((d:ℝ) * (2*(n:ℝ)+L)) := mul_le_mul_of_nonneg_left h1 hdn0
      _ = (d:ℝ)^(n+1) * (2*(n:ℝ)+L) := by rw [← mul_assoc, ← pow_succ]
  -- Step 2: `d^(n+1) ≤ (32 d)^(n+2)`.
  have step2a : (d:ℝ)^(n+1) ≤ (32*(d:ℝ))^(n+2) := by
    have ha : (d:ℝ)^(n+1) ≤ (32*(d:ℝ))^(n+1) :=
      pow_le_pow_left₀ hdn (by linarith) (n+1)
    have hb : (32*(d:ℝ))^(n+1) ≤ (32*(d:ℝ))^(n+2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have step2 : (d:ℝ)^(n+1) * (2*(n:ℝ)+L) ≤ (32*(d:ℝ))^(n+2) * (2*(n:ℝ)+L) :=
    mul_le_mul_of_nonneg_right step2a (by positivity)
  -- Step 3: `2n + log 2 ≤ 18 (n+1)! n^(n+1) (log 2)^2`.
  have hF : (2:ℝ) ≤ ((n+1).factorial : ℝ) := by
    have h2n : 2 ≤ (n+1).factorial := by
      calc 2 ≤ n+1 := by omega
        _ ≤ (n+1).factorial := Nat.self_le_factorial (n+1)
    exact_mod_cast h2n
  have hP : (n:ℝ) ≤ (n:ℝ)^(n+1) := by
    calc (n:ℝ) = (n:ℝ)^1 := (pow_one _).symm
      _ ≤ (n:ℝ)^(n+1) := pow_le_pow_right₀ hn1 (by omega)
  have hLsq : (4:ℝ)/9 ≤ L^2 := by nlinarith [sq_nonneg (L - 2/3), hL23']
  have hprod : (2:ℝ) * (n:ℝ) * (4/9) ≤ ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * L^2 := by
    have hFP : (2:ℝ) * (n:ℝ) ≤ ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) :=
      mul_le_mul hF hP (by positivity) (by positivity)
    exact mul_le_mul hFP hLsq (by norm_num) (by positivity)
  have h18 : (16:ℝ) * (n:ℝ) ≤ 18 * (((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * L^2) := by
    have hh := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 18)
    nlinarith [hh]
  have step3 : 2*(n:ℝ) + L ≤ 18 * ((n+1).factorial : ℝ) * (n:ℝ)^(n+1) * L^2 := by
    nlinarith [h18, hL1', hn1]
  -- Step 4: absorb `(log 2)^2` into `log (2 n d) * log 2`.
  have hlog : L ≤ Real.log (2 * (n:ℝ) * (d:ℝ)) := by
    rw [hLdef]
    apply Real.log_le_log (by norm_num)
    have : (2:ℝ) ≤ 2*(n:ℝ)*(d:ℝ) := by nlinarith [hn1, hd1]
    linarith
  have hA : (0:ℝ) ≤ (32*(d:ℝ))^(n+2) * (18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1)) := by positivity
  have hkey : L^2 ≤ Real.log (2*(n:ℝ)*(d:ℝ)) * L := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hlog hLpos.le
  have step4 : (32*(d:ℝ))^(n+2) * (18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1)*L^2) ≤
      BakerWustholz.C n d * L := by
    rw [BakerWustholz.C]
    calc (32*(d:ℝ))^(n+2) * (18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1)*L^2)
        = ((32*(d:ℝ))^(n+2) * (18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1))) * L^2 := by ring
      _ ≤ ((32*(d:ℝ))^(n+2) * (18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1))) *
            (Real.log (2*(n:ℝ)*(d:ℝ)) * L) :=
            mul_le_mul_of_nonneg_left hkey hA
      _ = 18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1)*(32*(d:ℝ))^(n+2)*
            Real.log (2*(n:ℝ)*(d:ℝ))*L := by ring
  calc (d:ℝ)^n * (2*(n:ℝ) + (d:ℝ)*L)
      ≤ (d:ℝ)^(n+1) * (2*(n:ℝ)+L) := step1
    _ ≤ (32*(d:ℝ))^(n+2) * (2*(n:ℝ)+L) := step2
    _ ≤ (32*(d:ℝ))^(n+2) * (18*((n+1).factorial:ℝ)*(n:ℝ)^(n+1)*L^2) :=
          mul_le_mul_of_nonneg_left step3 (by positivity)
    _ ≤ BakerWustholz.C n d * L := step4

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_sub_log_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Elementary analytic input for Baker–Wüstholz: for `0 < x ≤ y` and `0 < A`,
`c * (y - x) ≤ A * (log y - log x)` whenever `c * y ≤ A`.
The key inequality is `(y - x) / y ≤ log y - log x`, obtained from
`log t ≤ t - 1` applied to `t = x / y`. -/
theorem log_sub_log_lower {x y c A : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hA : 0 < A)
    (hc : c * y ≤ A) : c * (y - x) ≤ A * (Real.log y - Real.log x) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  -- Key estimate: `(y - x) / y ≤ log y - log x`.
  have hlog : (y - x) / y ≤ Real.log y - Real.log x := by
    have h1 : Real.log (x / y) ≤ x / y - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h1
    have h3 : (y - x) / y = 1 - x / y := by field_simp
    rw [h3]
    linarith
  have hc' : c ≤ A / y := (le_div_iff₀ hy).mpr hc
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hA0 : 0 ≤ A := le_of_lt hA
  calc c * (y - x) ≤ (A / y) * (y - x) := mul_le_mul_of_nonneg_right hc' hyx
    _ = A * ((y - x) / y) := by ring
    _ ≤ A * (Real.log y - Real.log x) := mul_le_mul_of_nonneg_left hlog hA0

end Work.BW

end

/- SOURCE: Submission.Work.BW.fallback_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The Baker–Wüstholz constant `C(n,d) = 18·(n+1)!·n^{n+1}·(32d)^{n+2}·log(2nd)` is
positive as soon as `n, d ≥ 1` (all factors are positive and `log(2nd) > 0`). -/
private lemma bwLocal917_C_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) : 0 < BakerWustholz.C n d := by
  have hlog : 0 < Real.log (2 * (n : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have h1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < ((n : ℝ)) ^ (n + 1) := by
    apply pow_pos; exact_mod_cast hn
  have h3 : (0 : ℝ) < 32 * (d : ℝ) := by
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have h4 : (0 : ℝ) < (32 * (d : ℝ)) ^ (n + 2) := pow_pos h3 _
  unfold BakerWustholz.C
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h4) hlog

theorem fallback_arith {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {β M P : ℝ} (hβ1 : 1 ≤ β) (hβX : Real.log β ≤ Work.BW.Xbw n d)
    (hM1 : Real.log β ≤ M) (hM2 : Real.log 2 ≤ M)
    (hPpos : 0 < P) (hPlow : (1 : ℝ) / (d : ℝ) ^ n ≤ P) :
    n * β * (d : ℝ) ^ n * P + (d : ℝ) * Real.log 2 ≤ BakerWustholz.C n d * M * P := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hA : 0 < BakerWustholz.C n d := bwLocal917_C_pos hn hd
  have hq : 0 < (d : ℝ) ^ n := pow_pos (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ)) _
  have hdl2 : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hlog2pos)
  have hnum := bw_numeric_fallback hn hd
  -- Exponentiating the hypothesis `log β ≤ Xbw n d` bounds `β` by `C(n,d) / (d^n (n+d))`.
  have hbound : β ≤ BakerWustholz.C n d / ((d : ℝ) ^ n * ((n : ℝ) + (d : ℝ))) := by
    have hArg : Real.log β ≤
        Real.log (BakerWustholz.C n d / ((d : ℝ) ^ n * ((n : ℝ) + (d : ℝ)))) := by
      rw [Work.BW.Xbw] at hβX
      rw [Real.log_div (ne_of_gt hA) (by positivity),
          Real.log_mul (ne_of_gt hq) (by positivity),
          Real.log_pow]
      linarith
    calc β = Real.exp (Real.log β) := (Real.exp_log hβpos).symm
      _ ≤ Real.exp (Real.log (BakerWustholz.C n d / ((d : ℝ) ^ n * ((n : ℝ) + (d : ℝ))))) :=
            Real.exp_le_exp.mpr hArg
      _ = BakerWustholz.C n d / ((d : ℝ) ^ n * ((n : ℝ) + (d : ℝ))) :=
            Real.exp_log (by positivity)
  -- The core estimate, independent of `P`.
  have hmain : (d : ℝ) ^ n * ((n : ℝ) * β + (d : ℝ) * Real.log 2) ≤
      BakerWustholz.C n d * M := by
    rcases lt_or_ge β 2 with hβlt | hβge
    · -- Small `β`: use up the slack in the constant.
      have h1 : (n : ℝ) * β ≤ 2 * (n : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [hβlt.le, this]
      calc (d : ℝ) ^ n * ((n : ℝ) * β + (d : ℝ) * Real.log 2)
          ≤ (d : ℝ) ^ n * (2 * (n : ℝ) + (d : ℝ) * Real.log 2) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hq); linarith
        _ ≤ BakerWustholz.C n d * Real.log 2 := hnum
        _ ≤ BakerWustholz.C n d * M := mul_le_mul_of_nonneg_left hM2 (le_of_lt hA)
    · -- Large `β`: the logarithm of `β` itself pays for the linear term.
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hβqn : β ≤ BakerWustholz.C n d / ((d : ℝ) ^ n * (n : ℝ)) := by
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hnd : (n : ℝ) ≤ (n : ℝ) + (d : ℝ) := by linarith
        have hden : (d : ℝ) ^ n * (n : ℝ) ≤ (d : ℝ) ^ n * ((n : ℝ) + (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hnd (le_of_lt hq)
        have hle : BakerWustholz.C n d / ((d : ℝ) ^ n * ((n : ℝ) + (d : ℝ))) ≤
            BakerWustholz.C n d / ((d : ℝ) ^ n * (n : ℝ)) :=
          div_le_div₀ (le_of_lt hA) le_rfl (mul_pos hq hnpos) hden
        linarith [hbound, hle]
      have hcy : ((d : ℝ) ^ n * (n : ℝ)) * β ≤ BakerWustholz.C n d := by
        rw [le_div_iff₀ (mul_pos hq hnpos)] at hβqn
        linarith [hβqn]
      have hstep := log_sub_log_lower (x := 2) (y := β) (c := (d : ℝ) ^ n * (n : ℝ))
        (A := BakerWustholz.C n d) (by norm_num) hβge hA hcy
      have hnum2 : 2 * ((d : ℝ) ^ n * (n : ℝ)) + (d : ℝ) ^ n * ((d : ℝ) * Real.log 2) ≤
          BakerWustholz.C n d * Real.log 2 := by
        linarith [hnum]
      nlinarith [hstep, hnum2, hM1, hA, le_of_lt hlog2pos]
  -- Multiply the core estimate by `P ≥ 1/d^n`.
  have hPq : 1 ≤ (d : ℝ) ^ n * P := by
    calc (1 : ℝ) = (1 / (d : ℝ) ^ n) * (d : ℝ) ^ n := (div_mul_cancel₀ 1 (ne_of_gt hq)).symm
      _ = (d : ℝ) ^ n * (1 / (d : ℝ) ^ n) := by ring
      _ ≤ (d : ℝ) ^ n * P := mul_le_mul_of_nonneg_left hPlow (le_of_lt hq)
  calc (n : ℝ) * β * (d : ℝ) ^ n * P + (d : ℝ) * Real.log 2
      = (d : ℝ) ^ n * P * ((n : ℝ) * β) + (d : ℝ) * Real.log 2 := by ring
    _ ≤ (d : ℝ) ^ n * P * ((n : ℝ) * β) + ((d : ℝ) ^ n * P) * ((d : ℝ) * Real.log 2) := by
        have := mul_le_mul_of_nonneg_right hPq hdl2
        linarith
    _ = (d : ℝ) ^ n * P * ((n : ℝ) * β + (d : ℝ) * Real.log 2) := by ring
    _ = ((d : ℝ) ^ n * ((n : ℝ) * β + (d : ℝ) * Real.log 2)) * P := by ring
    _ ≤ (BakerWustholz.C n d * M) * P := mul_le_mul_of_nonneg_right hmain (le_of_lt hPpos)
    _ = BakerWustholz.C n d * M * P := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.bw_smallH_case -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The small-`H` case of the Baker–Wüstholz bound

If the coefficient vector `b` satisfies `h'(L) = hL b d < Xbw n d` (the "small `H`" regime,
where BW's linear-forms-in-logarithms machinery is not needed), the challenge bound follows
directly from the Liouville estimate `liouville_logForm`, which gives

  `log ‖Λ‖ ≥ -∑ |bᵢ| h(αᵢ) - d log 2`,

together with the elementary arithmetic estimate `fallback_arith`, which absorbs
`n · β · dⁿ · ∏ h'(αᵢ) + d log 2` into `C(n,d) · max(log B, 1/d) · ∏ h'(αᵢ)` using
`log β ≤ Xbw n d` (i.e. `β ≤ C(n,d) / (dⁿ (n+d))`).
-/

namespace Work.BW

open Complex

/-- The modified height is always at least `1/d`. -/
private lemma bwLocal918_one_div_finrank_le_modifiedHeight {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (β : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ β := by
  simp only [BakerWustholz.modifiedHeight]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem bw_smallH_case {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) (hn : 1 ≤ n)
    (hH : hL b (Module.finrank ℚ K) < Xbw n (Module.finrank ℚ K))
    (hΛ : lam φ α b ≠ 0) {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B) :
    Real.log ‖lam φ α b‖ ≥
      -(BakerWustholz.C n (Module.finrank ℚ K) * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
  classical
  set d : ℕ := Module.finrank ℚ K with hd
  have hd1 : 1 ≤ d := by
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hφα : ∀ i, φ (α i) ≠ 0 := fun i h => hα i (φ.injective (by rw [h, map_zero]))
  -- the maximal coefficient
  set β : ℕ := Finset.univ.sup (fun i : Fin n => (b i).natAbs) with hβ
  have hβb : ∀ i, (b i).natAbs ≤ β := fun i => by
    rw [hβ]
    exact Finset.le_sup (f := fun i : Fin n => (b i).natAbs) (Finset.mem_univ i)
  have hβB : β ≤ B := by
    rw [hβ]; exact Finset.sup_le fun i _ => hbB i
  have hlogB : Real.log 2 ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hlogβB : Real.log (β : ℝ) ≤ Real.log (B : ℝ) := by
    rcases Nat.eq_zero_or_pos β with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hB))
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hβB)
  have hlogβ : Real.log (β : ℝ) ≤ hL b d := by
    simp only [hL, hβ]
    exact le_max_left _ _
  have hβ1 : 1 ≤ β := by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, b i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hΛ (by simp [lam, h])
    exact le_trans (Int.natAbs_pos.mpr hi) (hβb i)
  -- Liouville: `log ‖Λ‖ ≥ -∑ |bᵢ| h(αᵢ) - d log 2`
  have hliou := liouville_logForm φ α hα (fun i => Complex.log (φ (α i)))
    (fun i => Complex.exp_log (hφα i)) b (by simpa [lam] using hΛ)
  have hPpos : 0 < ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i) :=
    Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (one_div_pos.mpr hdpos) (bwLocal918_one_div_finrank_le_modifiedHeight φ _)
  have hPlow : (1 : ℝ) / (d : ℝ) ^ n ≤ ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i) := by
    have h1 : ∏ i : Fin n, (1 / (d : ℝ)) ≤ ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i) :=
      Finset.prod_le_prod (fun i _ => le_of_lt (one_div_pos.mpr hdpos))
        (fun i _ => bwLocal918_one_div_finrank_le_modifiedHeight φ _)
    simpa [one_div, inv_pow] using h1
  -- `∑ |bᵢ| h(αᵢ) ≤ β ∑ h(αᵢ) ≤ β d ∑ h'(αᵢ) ≤ n β dⁿ ∏ h'(αᵢ)`
  have hsum1 : (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
      ≤ (β : ℝ) * ∑ i : Fin n, Height.logHeight₁ (α i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hβb i) (Height.zero_le_logHeight₁ _)
  have hsum2 : (∑ i : Fin n, Height.logHeight₁ (α i))
      ≤ (d : ℝ) * ∑ i : Fin n, BakerWustholz.modifiedHeight φ (α i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : Height.logHeight₁ (α i) / (d : ℝ) ≤ BakerWustholz.modifiedHeight φ (α i) :=
      le_max_left _ _
    have h2 : Height.logHeight₁ (α i) = (d : ℝ) * (Height.logHeight₁ (α i) / (d : ℝ)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h (le_of_lt hdpos)
  have hper : ∀ i : Fin n, BakerWustholz.modifiedHeight φ (α i)
      ≤ (d : ℝ) ^ (n - 1) * ∏ j : Fin n, BakerWustholz.modifiedHeight φ (α j) := by
    intro i
    have hmul : BakerWustholz.modifiedHeight φ (α i)
        * (∏ j ∈ Finset.univ.erase i, BakerWustholz.modifiedHeight φ (α j))
        = ∏ j : Fin n, BakerWustholz.modifiedHeight φ (α j) :=
      Finset.mul_prod_erase Finset.univ (fun j => BakerWustholz.modifiedHeight φ (α j))
        (Finset.mem_univ i)
    have hle : (1 / (d : ℝ)) ^ (n - 1)
        ≤ ∏ j ∈ Finset.univ.erase i, BakerWustholz.modifiedHeight φ (α j) := by
      have h1 : ∏ j ∈ Finset.univ.erase i, (1 / (d : ℝ))
          ≤ ∏ j ∈ Finset.univ.erase i, BakerWustholz.modifiedHeight φ (α j) :=
        Finset.prod_le_prod (fun j _ => le_of_lt (one_div_pos.mpr hdpos))
          (fun j _ => bwLocal918_one_div_finrank_le_modifiedHeight φ _)
      have h2 : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rwa [Finset.prod_const, h2] at h1
    have hpos : 0 ≤ BakerWustholz.modifiedHeight φ (α i) :=
      le_trans (le_of_lt (one_div_pos.mpr hdpos)) (bwLocal918_one_div_finrank_le_modifiedHeight φ _)
    have h3 : BakerWustholz.modifiedHeight φ (α i) * ((1 / (d : ℝ)) ^ (n - 1))
        ≤ BakerWustholz.modifiedHeight φ (α i)
          * ∏ j ∈ Finset.univ.erase i, BakerWustholz.modifiedHeight φ (α j) :=
      mul_le_mul_of_nonneg_left hle hpos
    rw [hmul] at h3
    have h4 : BakerWustholz.modifiedHeight φ (α i)
        = (d : ℝ) ^ (n - 1)
          * (BakerWustholz.modifiedHeight φ (α i) * (1 / (d : ℝ)) ^ (n - 1)) := by
      have hpow : (d : ℝ) ^ (n - 1) * (1 / (d : ℝ)) ^ (n - 1) = 1 := by
        rw [← mul_pow, mul_one_div, div_self (ne_of_gt hdpos), one_pow]
      rw [show (d : ℝ) ^ (n - 1)
            * (BakerWustholz.modifiedHeight φ (α i) * (1 / (d : ℝ)) ^ (n - 1))
          = BakerWustholz.modifiedHeight φ (α i)
            * ((d : ℝ) ^ (n - 1) * (1 / (d : ℝ)) ^ (n - 1)) from by ring, hpow, mul_one]
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsum3 : (∑ i : Fin n, BakerWustholz.modifiedHeight φ (α i))
      ≤ (n : ℝ) * (d : ℝ) ^ (n - 1) * ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i) := by
    calc (∑ i : Fin n, BakerWustholz.modifiedHeight φ (α i))
        ≤ ∑ _i : Fin n, (d : ℝ) ^ (n - 1)
            * ∏ j : Fin n, BakerWustholz.modifiedHeight φ (α j) :=
          Finset.sum_le_sum fun i _ => hper i
      _ = (n : ℝ) * (d : ℝ) ^ (n - 1) * ∏ j : Fin n, BakerWustholz.modifiedHeight φ (α j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum : (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
      ≤ (n : ℝ) * (β : ℝ) * (d : ℝ) ^ n * ∏ i : Fin n,
          BakerWustholz.modifiedHeight φ (α i) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := le_of_lt hdpos
    have hβ0 : (0 : ℝ) ≤ (β : ℝ) := by positivity
    calc (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
        ≤ (β : ℝ) * ∑ i : Fin n, Height.logHeight₁ (α i) := hsum1
      _ ≤ (β : ℝ) * ((d : ℝ) * ∑ i : Fin n, BakerWustholz.modifiedHeight φ (α i)) :=
          mul_le_mul_of_nonneg_left hsum2 hβ0
      _ ≤ (β : ℝ) * ((d : ℝ) * ((n : ℝ) * (d : ℝ) ^ (n - 1)
            * ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i))) := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          exact mul_le_mul_of_nonneg_left hsum3 hd0
      _ = (n : ℝ) * (β : ℝ) * (d : ℝ) ^ n
            * ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i) := by
          have hdn : (d : ℝ) ^ (n - 1) * (d : ℝ) = (d : ℝ) ^ n := by
            rw [← pow_succ, Nat.sub_add_cancel hn]
          rw [← hdn]
          ring
  -- the arithmetic estimate
  have hβR1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ1
  have hβX : Real.log (β : ℝ) ≤ Xbw n d := le_of_lt (lt_of_le_of_lt hlogβ hH)
  have hM1 : Real.log (β : ℝ) ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) :=
    le_trans hlogβB (le_max_left _ _)
  have hM2 : Real.log 2 ≤ max (Real.log (B : ℝ)) (1 / (d : ℝ)) :=
    le_trans hlogB (le_max_left _ _)
  have harith := fallback_arith hn hd1 hβR1 hβX hM1 hM2 hPpos hPlow
  have hliou' : Real.log ‖lam φ α b‖
      ≥ -(∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
        - (d : ℝ) * Real.log 2 := by
    simpa only [lam] using hliou
  have hgoal : Real.log ‖lam φ α b‖
      ≥ -(BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
          * ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i)) := by
    have h2 : (∑ i : Fin n, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i))
        + (d : ℝ) * Real.log 2
        ≤ BakerWustholz.C n d * max (Real.log (B : ℝ)) (1 / (d : ℝ))
          * ∏ i : Fin n, BakerWustholz.modifiedHeight φ (α i) := by
      linarith
    linarith
  exact hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.elim_Cstep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `n ≥ 2` the Baker–Wüstholz constant grows fast enough to absorb one factor
`64 n (n+1) d` when the rank is raised from `n-1` to `n` and the degree is kept:

`64 n (n+1) d · C(n-1,d) ≤ C(n,d)`.

The point is that `C(n,d)/C(n-1,d) = 32 (n+1) d · (n^{n+1}/(n-1)^n) · (log(2nd)/log(2(n-1)d))`,
that `n^{n+1}/(n-1)^n = n (n/(n-1))^n ≥ 2n` (Bernoulli), and that `log(2nd) ≥ log(2(n-1)d) > 0`. -/
theorem elim_Cstep {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    64 * (n : ℝ) * ((n : ℝ) + 1) * (d : ℝ) * BakerWustholz.C (n - 1) d ≤ BakerWustholz.C n d := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : n - 1 + 2 = n + 1 := by omega
  have hn3 : n - 1 + 1 = n := by omega
  -- The only genuinely multiplicative input: `2 (n-1)^n ≤ n^n`, i.e. `(1 + 1/(n-1))^n ≥ 2`
  -- (Bernoulli, exponent `n ≥ n-1`).
  have hkey : 2 * (((n - 1 : ℕ) : ℝ)) ^ n ≤ (n : ℝ) ^ n := by
    have hN_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have h := Nat.cast_sub (R := ℝ) hn1
      push_cast at h
      linarith
    set m : ℝ := ((n - 1 : ℕ) : ℝ) with hmdef
    have hm1 : (1 : ℝ) ≤ m := by
      rw [hmdef]; exact_mod_cast (by omega : 1 ≤ n - 1)
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
    have hmeq : (n : ℝ) = m + 1 := by rw [hN_eq, hmdef]
    have hmle : m ≤ (n : ℝ) := by rw [hmeq]; linarith
    have hbern : 1 + (n : ℝ) * (1 / m) ≤ (1 + 1 / m) ^ n := by
      apply one_add_mul_le_pow
      have : (0:ℝ) < 1/m := by positivity
      linarith
    have hge : (2 : ℝ) ≤ 1 + (n : ℝ) * (1 / m) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / m := by
        rw [one_le_div hmpos]; exact hmle
      have h2 : (n : ℝ) * (1 / m) = (n : ℝ) / m := by rw [mul_one_div]
      linarith [h1, h2]
    have hstep : 2 * m ^ n ≤ (1 + 1 / m) ^ n * m ^ n := by
      calc 2 * m ^ n ≤ (1 + (n : ℝ) * (1 / m)) * m ^ n :=
            mul_le_mul_of_nonneg_right hge (pow_nonneg hmpos.le n)
        _ ≤ (1 + 1 / m) ^ n * m ^ n :=
            mul_le_mul_of_nonneg_right hbern (pow_nonneg hmpos.le n)
    have hpow : (1 + 1 / m) ^ n * m ^ n = (m + 1) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hmeq]
    linarith [hstep, hpow]
  -- Monotonicity and positivity of the logarithm factors.
  have hMleN : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.sub_le n 1)
  have hlogargpos : (1:ℝ) < 2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ) := by
    have hm : (1:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have hlogarg0 : (0:ℝ) < 2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ) := by linarith
  have hZpos : 0 < Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ)) := Real.log_pos hlogargpos
  have hlogarg : 2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by
    have hd0 : (0:ℝ) ≤ (d:ℝ) := by positivity
    nlinarith [hMleN, hd0]
  have hlog : Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ)) ≤ Real.log (2 * (n : ℝ) * (d : ℝ)) :=
    Real.log_le_log hlogarg0 hlogarg
  have hcore : 2 * (((n - 1 : ℕ) : ℝ)) ^ n * Real.log (2 * ((n - 1 : ℕ) : ℝ) * (d : ℝ))
      ≤ (n : ℝ) ^ n * Real.log (2 * (n : ℝ) * (d : ℝ)) :=
    mul_le_mul hkey hlog (le_of_lt hZpos) (pow_nonneg (by positivity) n)
  -- Unfold the two constants.
  have hC1 : BakerWustholz.C (n - 1) d
      = 18 * ((n.factorial : ℕ) : ℝ) * (((n-1:ℕ):ℝ))^n * (32*(d:ℝ))^(n+1)
        * Real.log (2 * ((n-1:ℕ):ℝ) * (d:ℝ)) := by
    unfold BakerWustholz.C
    rw [hn3, hn2]
  have hC2 : BakerWustholz.C n d
      = 18 * (((n+1).factorial : ℕ) : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)
        * Real.log (2 * (n:ℝ) * (d:ℝ)) := rfl
  have hfact : (((n+1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (((n.factorial : ℕ) : ℝ)) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hp1 : (n:ℝ)^(n+1) = (n:ℝ)^n * (n:ℝ) := pow_succ _ _
  have hp2 : (32*(d:ℝ))^(n+2) = (32*(d:ℝ))^(n+1) * (32*(d:ℝ)) := by
    rw [show n + 2 = (n+1) + 1 from by omega, pow_succ]
  rw [hC1, hC2]
  have hcoef : 0 ≤ 18 * ((n.factorial:ℕ):ℝ) * (32*(d:ℝ))^(n+1) * (32*(d:ℝ)*(n:ℝ)*((n:ℝ)+1)) := by
    have hF : (0:ℝ) < ((n.factorial:ℕ):ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hQ : (0:ℝ) ≤ (32*(d:ℝ))^(n+1) := pow_nonneg (by positivity) _
    have hrest : (0:ℝ) ≤ 32*(d:ℝ)*(n:ℝ)*((n:ℝ)+1) := by positivity
    positivity
  calc 64 * (n : ℝ) * ((n : ℝ) + 1) * (d : ℝ)
        * (18 * ((n.factorial:ℕ):ℝ) * (((n-1:ℕ):ℝ))^n * (32*(d:ℝ))^(n+1)
           * Real.log (2 * ((n-1:ℕ):ℝ) * (d:ℝ)))
      = 18 * ((n.factorial:ℕ):ℝ) * (32*(d:ℝ))^(n+1) * (32*(d:ℝ)*(n:ℝ)*((n:ℝ)+1))
          * (2 * (((n-1:ℕ):ℝ))^n * Real.log (2 * ((n-1:ℕ):ℝ) * (d:ℝ))) := by ring
    _ ≤ 18 * ((n.factorial:ℕ):ℝ) * (32*(d:ℝ))^(n+1) * (32*(d:ℝ)*(n:ℝ)*((n:ℝ)+1))
          * ((n:ℝ)^n * Real.log (2 * (n:ℝ) * (d:ℝ))) :=
        mul_le_mul_of_nonneg_left hcore hcoef
    _ = 18 * (((n+1).factorial : ℕ) : ℝ) * (n:ℝ)^(n+1) * (32*(d:ℝ))^(n+2)
          * Real.log (2 * (n:ℝ) * (d:ℝ)) := by
        rw [hfact, hp1, hp2]
        ring

end Work.BW

end
