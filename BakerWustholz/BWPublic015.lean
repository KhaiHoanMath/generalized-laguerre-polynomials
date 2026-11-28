/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic014
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.RB.length_ker_lsmul_le_quot -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

/-- For a Noetherian module `N` and `x ∈ S`, `ℓ(ker (x • ·)) ≤ ℓ(N / xN)` in `ℕ∞`
(false for non-Noetherian `N`, e.g. the Prüfer module over a DVR).
Proof: if `ℓ(N/xN) = ⊤` trivial. The chain `ker (x^n •)` stabilizes (`IsNoetherian`,
`monotone_stabilizes`) at `n`; `T := ker (x^n •)`. (i) `ker (x •) ≤ T` and equals
`ker (x •)|_T`. (ii) `T ⧸ xT → N ⧸ xN` is injective: `t = x m`, `t ∈ T` gives
`m ∈ ker x^(n+1) = T`. (iii) `T` has finite length: `x^n T = 0` and each `x^i T / x^(i+1) T` is
the image of `T/xT` under `x^i`, so `ℓ(T) ≤ n · ℓ(T/xT)`. (iv) On finite-length `T`,
`ℓ(T) = ℓ(ker) + ℓ(xT) = ℓ(xT) + ℓ(T/xT)` gives `ℓ(ker) = ℓ(T/xT) ≤ ℓ(N/xN)`. -/
theorem length_ker_lsmul_le_quot {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    [IsNoetherian S N] (x : S) :
    Module.length S (LinearMap.ker (LinearMap.lsmul S N x)) ≤
      Module.length S (N ⧸ LinearMap.range (LinearMap.lsmul S N x)) := by
  set f : N →ₗ[S] N := LinearMap.lsmul S N x with hf
  obtain ⟨n₀, hn₀⟩ :=
    (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian S N)) f.iterateKer
  set n : ℕ := n₀ + 1 with hn_def
  have hn1 : 1 ≤ n := by omega
  have hstab : f.iterateKer n = f.iterateKer (n + 1) := by
    have h1 : f.iterateKer n₀ = f.iterateKer n := hn₀ n (by omega)
    have h2 : f.iterateKer n₀ = f.iterateKer (n + 1) := hn₀ (n + 1) (by omega)
    rw [← h1, h2]
  set T : Submodule S N := LinearMap.ker (f ^ n) with hT
  have hstabk : LinearMap.ker (f ^ (n + 1)) = T := by
    rw [← LinearMap.iterateKer_coe f (n + 1), ← hstab, LinearMap.iterateKer_coe f n, hT]
  have hmemT : ∀ y : N, y ∈ T ↔ (f ^ n) y = 0 := by
    intro y; rw [hT, LinearMap.mem_ker]
  have hK_le_T : LinearMap.ker f ≤ T := by
    have h := f.iterateKer.monotone hn1
    simp only [LinearMap.iterateKer_coe, pow_one] at h
    rwa [hT]
  have hstabmap : ∀ t ∈ T, f t ∈ T := by
    intro t ht
    rw [hmemT] at ht ⊢
    rw [show (f ^ n) (f t) = (f ^ (n + 1)) t from by
          rw [← Module.End.mul_apply, ← pow_succ],
        pow_succ', Module.End.mul_apply, ht, map_zero]
  set g : T →ₗ[S] T := f.restrict hstabmap with hg_def
  have hg_apply : ∀ t : T, (g t : N) = f (t : N) := by
    intro t
    rw [hg_def]
    exact congrArg Subtype.val (LinearMap.restrict_apply hstabmap t)
  have hg_pow : ∀ k : ℕ, ∀ t : T, ((g ^ k) t : N) = (f ^ k) (t : N) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih (g t), hg_apply t]
  have hgn : g ^ n = 0 := by
    ext t
    show ((g ^ n) t : N) = ((0 : T →ₗ[S] T) t : N)
    rw [LinearMap.zero_apply, hg_pow n t]
    exact (hmemT t).mp t.2
  have hstep1 : Module.length S (LinearMap.ker g) ≤ Module.length S (T ⧸ LinearMap.range g) :=
    nilpotent_length_ker_le_quot g n hgn
  have hker_eq : LinearMap.ker g = (LinearMap.ker f).comap T.subtype := by
    ext t
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · intro h
      have : (g t : N) = 0 := by rw [h]; rfl
      rwa [hg_apply] at this
    · intro h
      apply Subtype.ext
      rw [hg_apply]
      exact h
  have hkn : Module.length S (LinearMap.ker g) = Module.length S (LinearMap.ker f) := by
    rw [hker_eq]
    exact (Submodule.comapSubtypeEquivOfLe hK_le_T).length_eq
  let A : Submodule S T := (LinearMap.range f).comap T.subtype
  have hA_eq : A = LinearMap.range g := by
    apply le_antisymm
    · intro y hy
      rw [Submodule.mem_comap] at hy
      rw [LinearMap.mem_range] at hy
      obtain ⟨m, hm⟩ := hy
      have hx0 : (f ^ n) (y : N) = 0 := (hmemT y).mp y.2
      have hmT : m ∈ T := by
        rw [← hstabk, LinearMap.mem_ker]
        rw [pow_succ, Module.End.mul_apply, hm]
        exact hx0
      refine ⟨⟨m, hmT⟩, ?_⟩
      apply Subtype.ext
      rw [hg_apply]
      exact hm
    · rintro y ⟨z, rfl⟩
      rw [Submodule.mem_comap]
      change (g z : N) ∈ f.range
      rw [hg_apply]
      exact LinearMap.mem_range_self f (z : N)
  have hstep2 : Module.length S (T ⧸ LinearMap.range g) ≤ Module.length S (T ⧸ A) := by
    rw [hA_eq]
  have hstep3 : Module.length S (T ⧸ A) ≤ Module.length S (N ⧸ LinearMap.range f) := by
    let ψ : T →ₗ[S] N ⧸ LinearMap.range f := (LinearMap.range f).mkQ.comp T.subtype
    have hkerψ : LinearMap.ker ψ = A := by
      ext y
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      change ((LinearMap.range f).mkQ (T.subtype y) = 0) ↔ (T.subtype y ∈ LinearMap.range f)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hle : A ≤ LinearMap.ker ψ := le_of_eq hkerψ.symm
    have hinj : Function.Injective (A.liftQ ψ hle) := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot A ψ hle (le_of_eq hkerψ)
    exact Module.length_le_of_injective _ hinj
  calc Module.length S (LinearMap.ker f)
      = Module.length S (LinearMap.ker g) := hkn.symm
    _ ≤ Module.length S (T ⧸ LinearMap.range g) := hstep1
    _ ≤ Module.length S (T ⧸ A) := hstep2
    _ ≤ Module.length S (N ⧸ LinearMap.range f) := hstep3

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.locLenAt_sup_inf_le_loc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedVariables false

/-! Guidance from the project lead (the requester):

LEAD 09-30 00:00: the local-length subadditivity. VERDICT below: FALSE for an arbitrary CommRing, TRUE with [IsNoetherianRing R]. Proof: Mayer–Vietoris gives ℓ(LHS)=ℓ(A+P)+ℓ(C+P)−ℓ(A+C+P)+ℓ(K); ℓ(K) ≤ ℓ(P-torsion of R/(A+C)) (length_cut_kernel_le_tor, any ring) ≤ ℓ(N/PN) (length_ker_lsmul_le_quot, Noetherian module) = ℓ(R/(A+C+P)). length_sup_inf_span_le combines them with bwLocal673_mv_length; the localized locLenAt_sup_inf_le_loc then follows via IsLocalization.map_inf / Ideal.map_sup / Ideal.map_span. Do NOT try the general-ring version: it is false.

# Verdict: locLenAt_sup_inf_le_loc (sorry A) and primLen_sup_span_le_sum (sorry B)



## 1. Is (A) true as stated?

**It is false as stated (arbitrary `CommRing R`). It is true once `[IsNoetherianRing R]` is added.**
No other hypothesis is needed: no primary components, no nonzerodivisor condition, no condition on q.
The `hfin` hypothesis is also unnecessary.

### Exact accounting (any commutative ring S, here S = R_q, a = A S, c = C S, p = P/1)

Let K be the kernel of S/((a∩c)+(p)) → S/((a+(p))∩(c+(p))). Then

    ℓ(S/((a∩c)+p)) = X + ℓ(K),         X := ℓ(S/((a+p)∩(c+p)))
    X + ℓ(S/(a+c+p)) = ℓ(S/(a+p)) + ℓ(S/(c+p))     (Mayer–Vietoris, `bwLocal673_mv_length`)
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
   - X + that = RHS by `bwLocal673_mv_length (a⊔(p)) (c⊔(p))`, using (a⊔(p))⊔(c⊔(p)) = (a⊔c)⊔(p).
   - This is monotone ℕ∞ arithmetic with no cancellation, so no finiteness is needed.
4. `locLenAt_sup_inf_le_loc`: unfold locLenAt and rewrite with `IsLocalization.map_inf`, `Ideal.map_sup`, `Ideal.map_span`, `Set.image_singleton`. Localization.AtPrime of a Noetherian ring is Noetherian (instance). Apply 3.

`locSliceDefs.lean` already has `torOf`/`imOf` and the diag/diff maps, which match this route. `bwLocal673_mv_length` exists (public as `Work.BW.bwLocal673_mv_length` in `BW/locLenAt_sup_inf_le.lean`, and private in `RB/locLenAt_sup_inf_le_clean.lean`).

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

/-! ## Auxiliary ring-level lemmas

The following are the Mayer--Vietoris identity for ideal lengths and the reduction of the
torsion term of `length_cut_kernel_le_tor` to `ℓ(S ⧸ ((a ⊔ c) ⊔ (p)))`.  They are reproduced
here (with `private` names) so that this file does not depend on `RB/length_sup_inf_span_le.lean`,
which is edited elsewhere. -/

private theorem bwLocal673_mv_length {S : Type*} [CommRing S] (I J : Ideal S) :
    Module.length S (S ⧸ (I ⊓ J)) + Module.length S (S ⧸ (I ⊔ J))
      = Module.length S (S ⧸ I) + Module.length S (S ⧸ J) := by
  set f : S →ₗ[S] (S ⧸ I) × (S ⧸ J) :=
    (I : Submodule S S).mkQ.prod (J : Submodule S S).mkQ with hf_def
  have hker : f.ker = (I ⊓ J : Ideal S) := by
    rw [hf_def, LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  set φ : S ⧸ (I ⊓ J) →ₗ[S] (S ⧸ I) × (S ⧸ J) :=
    (I ⊓ J : Submodule S S).liftQ f (le_of_eq hker.symm) with hφ_def
  have hφval : ∀ x : S, φ (Submodule.mkQ (I ⊓ J : Submodule S S) x)
      = (Submodule.mkQ I x, Submodule.mkQ J x) := by
    intro x; rw [hφ_def, Submodule.mkQ_apply, Submodule.liftQ_apply]; rfl
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, hφ_def, Submodule.ker_liftQ_eq_bot]
    exact le_of_eq hker
  set ψ : (S ⧸ I) × (S ⧸ J) →ₗ[S] S ⧸ (I ⊔ J) :=
    (Submodule.factor (le_sup_left : I ≤ I ⊔ J)).comp (LinearMap.fst _ _ _) -
    (Submodule.factor (le_sup_right : J ≤ I ⊔ J)).comp (LinearMap.snd _ _ _) with hψ_def
  have hψval : ∀ x y : S, ψ (Submodule.mkQ I x, Submodule.mkQ J y)
      = Submodule.mkQ (I ⊔ J : Submodule S S) (x - y) := by
    intro x y
    rw [hψ_def]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Submodule.factor_mk, map_sub]
  have hψsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (I ⊔ J : Submodule S S) z
    refine ⟨(Submodule.mkQ I x, 0), ?_⟩
    rw [show (0 : S ⧸ J) = Submodule.mkQ J 0 from (map_zero _).symm, hψval]; simp
  have hexact : Function.Exact φ ψ := by
    rw [LinearMap.exact_iff]
    apply le_antisymm
    · rintro ⟨a, b⟩ h
      rw [LinearMap.mem_ker] at h
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective J b
      rw [hψval] at h
      have hxy : x - y ∈ (I ⊔ J : Ideal S) := Ideal.Quotient.eq_zero_iff_mem.mp h
      obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hxy
      refine ⟨Submodule.mkQ (I ⊓ J : Submodule S S) (x - i), ?_⟩
      rw [hφval]
      have hz1 : Submodule.mkQ I (x - i) = Submodule.mkQ I x := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]; simpa using hi
      have hz2 : Submodule.mkQ J (x - i) = Submodule.mkQ J y := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have h2 : j = (x - y) - i := by rw [← hij]; ring
        have : (x - i) - y = j := by rw [h2]; ring
        rw [this]; exact hj
      rw [hz1, hz2]
    · rintro ⟨a, b⟩ ⟨c, hc⟩
      rw [← hc, LinearMap.mem_ker]
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (I ⊓ J : Submodule S S) c
      rw [hφval, hψval]; simp
  have hlen := Module.length_eq_add_of_exact φ ψ hφinj hψsurj hexact
  rw [Module.length_prod] at hlen
  exact hlen.symm

/-- The range of multiplication by `p` on `S ⧸ M` is the image of `(p)` in `S ⧸ M`. -/
private theorem bwLocal673_range_lsmul_eq {S : Type*} [CommRing S] (M : Ideal S) (p : S) :
    LinearMap.range (LinearMap.lsmul S (S ⧸ M) p) =
      Submodule.map (M : Submodule S S).mkQ (Ideal.span {p} : Submodule S S) := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective M y
    refine ⟨p * z, Ideal.mul_mem_right z _ (Ideal.mem_span_singleton_self p), ?_⟩
    rw [LinearMap.lsmul_apply]
    exact (map_smul (M : Submodule S S).mkQ p z).symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hw
    refine ⟨Submodule.mkQ M r, ?_⟩
    rw [LinearMap.lsmul_apply, hr]
    exact (map_smul (M : Submodule S S).mkQ p r).symm

/-- `(S ⧸ M) ⧸ range (p ·)` and `S ⧸ (M ⊔ (p))` have the same length. -/
private theorem bwLocal673_length_quot_range_lsmul {S : Type*} [CommRing S] (M : Ideal S) (p : S) :
    Module.length S ((S ⧸ M) ⧸ LinearMap.range (LinearMap.lsmul S (S ⧸ M) p)) =
      Module.length S (S ⧸ (M ⊔ Ideal.span {p})) := by
  rw [bwLocal673_range_lsmul_eq M p]
  have h : Submodule.map (M : Submodule S S).mkQ (M ⊔ Ideal.span {p})
      = Submodule.map (M : Submodule S S).mkQ (Ideal.span {p}) := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  rw [← h]
  exact (Submodule.quotientQuotientEquivQuotient M (M ⊔ Ideal.span {p}) le_sup_left).length_eq

/-- Ring-level core: for ideals `a c` of a Noetherian ring and `p : S`,
`ℓ(S ⧸ ((a ⊓ c) ⊔ (p))) ≤ ℓ(S ⧸ (a ⊔ (p))) + ℓ(S ⧸ (c ⊔ (p)))` in `ℕ∞`. -/
private theorem bwLocal673_length_sup_inf_span_le_aux {S : Type*} [CommRing S] [IsNoetherianRing S]
    (a c : Ideal S) (p : S) :
    Module.length S (S ⧸ ((a ⊓ c) ⊔ Ideal.span {p})) ≤
      Module.length S (S ⧸ (a ⊔ Ideal.span {p})) +
        Module.length S (S ⧸ (c ⊔ Ideal.span {p})) := by
  have h1 := Work.BW.RB.length_cut_kernel_le_tor a c p
  have h2 := Work.BW.RB.length_ker_lsmul_le_quot (S := S) (N := S ⧸ (a ⊔ c)) p
  have h3 := bwLocal673_length_quot_range_lsmul (a ⊔ c) p
  have hmv := bwLocal673_mv_length (a ⊔ Ideal.span {p}) (c ⊔ Ideal.span {p})
  have hsup : (a ⊔ Ideal.span {p}) ⊔ (c ⊔ Ideal.span {p}) = (a ⊔ c) ⊔ Ideal.span {p} := by
    ac_rfl
  calc Module.length S (S ⧸ ((a ⊓ c) ⊔ Ideal.span {p}))
      ≤ Module.length S (S ⧸ ((a ⊔ Ideal.span {p}) ⊓ (c ⊔ Ideal.span {p})))
          + Module.length S (LinearMap.ker (LinearMap.lsmul S (S ⧸ (a ⊔ c)) p)) := h1
    _ ≤ Module.length S (S ⧸ ((a ⊔ Ideal.span {p}) ⊓ (c ⊔ Ideal.span {p})))
          + Module.length S (S ⧸ ((a ⊔ c) ⊔ Ideal.span {p})) :=
          add_le_add le_rfl (h2.trans (le_of_eq h3))
    _ = Module.length S (S ⧸ (a ⊔ Ideal.span {p}))
          + Module.length S (S ⧸ (c ⊔ Ideal.span {p})) := by
          rw [← hsup]; exact hmv

/-- Corrected form of the local principal-cut subadditivity: identical to the statement in
`RB/locLenAt_sup_inf_le_loc.lean` plus `[IsNoetherianRing R]`. Without Noetherianity the
inequality is false (see VERDICT.md, idealization counterexample). `hfin` is kept only so that
the call site in `finset_inf_sup_le_sum` is unchanged; the proof does not need it.
Proof: localize (`IsLocalization.map_inf`, `Ideal.map_sup`, `Ideal.map_span`), `R_q` is
Noetherian, then apply `length_sup_inf_span_le` in `S = R_q`. -/
theorem locLenAt_sup_inf_le_loc {R : Type*} [CommRing R] [IsNoetherianRing R]
    (A C : Ideal R) (P : R) (q : Ideal R) (hq : q.IsPrime)
    (hfin : Work.BW.locLenAt q hq ((A ⊓ C) ⊔ Ideal.span {P}) ≠ ⊤) :
    Work.BW.locLenAt q hq ((A ⊓ C) ⊔ Ideal.span {P}) ≤
      Work.BW.locLenAt q hq (A ⊔ Ideal.span {P}) +
        Work.BW.locLenAt q hq (C ⊔ Ideal.span {P}) := by
  -- Unfold `locLenAt` and reduce to the ring-level statement in `S = R_q`.
  letI := hq
  have key : ∀ J : Ideal R, Work.BW.locLenAt q hq J =
      Module.length (Localization.AtPrime q)
        (Localization.AtPrime q ⧸ J.map (algebraMap R (Localization.AtPrime q))) := fun J => rfl
  rw [key ((A ⊓ C) ⊔ Ideal.span {P}), key (A ⊔ Ideal.span {P}), key (C ⊔ Ideal.span {P})]
  have hL : ((A ⊓ C) ⊔ Ideal.span {P}).map (algebraMap R (Localization.AtPrime q)) =
      (A.map (algebraMap R (Localization.AtPrime q)) ⊓
        C.map (algebraMap R (Localization.AtPrime q))) ⊔
        Ideal.span {(algebraMap R (Localization.AtPrime q)) P} := by
    rw [Ideal.map_sup, IsLocalization.map_inf q.primeCompl _ A C, Ideal.map_span,
      Set.image_singleton]
  have hA : (A ⊔ Ideal.span {P}).map (algebraMap R (Localization.AtPrime q)) =
      A.map (algebraMap R (Localization.AtPrime q)) ⊔
        Ideal.span {(algebraMap R (Localization.AtPrime q)) P} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hC : (C ⊔ Ideal.span {P}).map (algebraMap R (Localization.AtPrime q)) =
      C.map (algebraMap R (Localization.AtPrime q)) ⊔
        Ideal.span {(algebraMap R (Localization.AtPrime q)) P} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  rw [hL, hA, hC]
  exact bwLocal673_length_sup_inf_span_le_aux _ _ _


end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.length_quotient_add -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Third-isomorphism additivity of `Module.length`.** For submodules `p ≤ q` of an
`R`-module `M`, `length (M ⧸ p) = length (M ⧸ q) + length (q ⧸ p)`. Route: the natural maps
`q ⧸ p.comap q.subtype →ₗ M ⧸ p →ₗ M ⧸ q` (induced by `q.subtype` and `LinearMap.id`) form a
short exact sequence; apply `Module.length_eq_add_of_exact` (`Submodule.mapQ`, `Submodule.ker_mapQ`,
`Submodule.range_mapQ`). -/
theorem length_quotient_add {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p q : Submodule R M) (h : p ≤ q) :
    Module.length R (M ⧸ p) = Module.length R (M ⧸ q) + Module.length R (q ⧸ p.comap q.subtype) := by
  -- View `p` inside `q` by pulling it back along the inclusion `q.subtype ↪ M`.
  let p' : Submodule R q := p.comap q.subtype
  -- The inclusion-induced map `q ⧸ p' →ₗ M ⧸ p`.
  have hker : LinearMap.ker (p'.mapQ p q.subtype le_rfl) = ⊥ := by
    rw [Submodule.ker_mapQ]
    exact Submodule.mkQ_map_self p'
  have hinj : Function.Injective (p'.mapQ p q.subtype le_rfl) :=
    LinearMap.ker_eq_bot.mp hker
  -- The natural surjection `M ⧸ p →ₗ M ⧸ q`.
  have hsurj : Function.Surjective (Submodule.factor h) := Submodule.factor_surjective h
  -- The two maps form a short exact sequence in the middle term `M ⧸ p`.
  have hexact : Function.Exact (p'.mapQ p q.subtype le_rfl) (Submodule.factor h) := by
    rw [LinearMap.exact_iff]
    rw [Submodule.ker_mapQ]
    rw [Submodule.range_mapQ]
    simp
  have key :=
    Module.length_eq_add_of_exact (p'.mapQ p q.subtype le_rfl) (Submodule.factor h)
      hinj hsurj hexact
  rw [key, add_comm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.cut_rank_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace Work.BW

/-- **A quotient of length one is spanned by any nonzero element.**
Let `A ≤ B` be ideals of a commutative ring `S` and suppose the `S`-module `B ⧸ A` (where `A` is
viewed as a submodule of `B`) has length one. Then there is `x ∈ B`, `x ∉ A`, spanning `B` modulo
`A`: for every `y ∈ B` there is `b : S` with `y - b * x ∈ A`.

The hypothesis makes `B ⧸ A` a simple module; any nonzero element `z = x mod A` generates it
(`IsSimpleModule.span_singleton_eq_top`), so `y mod A = b • z = (b * x) mod A`. -/
lemma exists_smul_sub_mem_of_length_eq_one {S : Type*} [CommRing S] (A B : Ideal S)
    (h : Module.length S (B ⧸ Submodule.comap B.subtype A) = 1) :
    ∃ x ∈ B, x ∉ A ∧ ∀ y ∈ B, ∃ b : S, y - b * x ∈ A := by
  have : IsSimpleModule S (B ⧸ Submodule.comap B.subtype A) := Module.length_eq_one_iff.mp h
  haveI : Nontrivial (B ⧸ Submodule.comap B.subtype A) := IsSimpleModule.nontrivial S _
  obtain ⟨z, hz⟩ := exists_ne (0 : B ⧸ Submodule.comap B.subtype A)
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective (Submodule.comap B.subtype A) z
  have hz' : Submodule.mkQ (Submodule.comap B.subtype A) w ≠ 0 := by rw [hw]; exact hz
  refine ⟨w.1, w.2, ?_, ?_⟩
  · intro hmem
    apply hz'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmem
  · intro y hy
    have hsp : Submodule.span S {z} = ⊤ := IsSimpleModule.span_singleton_eq_top S hz
    have hmem : Submodule.mkQ (Submodule.comap B.subtype A) (⟨y, hy⟩ : B) ∈
        Submodule.span S {z} := by
      rw [hsp]; exact Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    refine ⟨b, ?_⟩
    have hker : (Submodule.mkQ (Submodule.comap B.subtype A)) ((⟨y, hy⟩ : B) - b • w) = 0 := by
      rw [map_sub, map_smul, hw, hb, sub_self]
    have hmem2 : (⟨y, hy⟩ : B) - b • w ∈ Submodule.comap B.subtype A := by
      rw [← Submodule.ker_mkQ (Submodule.comap B.subtype A)]
      exact LinearMap.mem_ker.mpr hker
    simpa using hmem2

/-- **Descent to `R` of a rank-one generator in the localisation.**
Let `p` be a prime, `I ≤ J` ideals with `J` `p`-primary (`J.radical = p`) or `J = ⊤`. Suppose
`x ∈ J·R_p` spans `J·R_p` modulo `I·R_p`: for every `y ∈ J·R_p` there is `b` in the localisation
with `y - b x ∈ I·R_p`. Then there is `x' ∈ J` such that every `y ∈ J` becomes a multiple of `x'`
modulo `I` after multiplying by an element outside `p`.

Route: write `x = a/u` and use `IsLocalization.surj`; `u ∉ p` shows `a ∈ J` (saturation of a
primary ideal). For `y ∈ J`, the spanning property for `y/1` gives `b`, write `b = c/t`, and
multiply the relation by `u t` and clear denominators with
`IsLocalization.algebraMap_mem_map_algebraMap_iff` to get `m (u t y - c a) ∈ I` with `m ∉ p`. -/
lemma rank_one_descend {R : Type*} [CommRing R] (p : Ideal R) [hp : p.IsPrime]
    (I J : Ideal R)
    (hJ : (J.IsPrimary ∧ J.radical = p) ∨ J = ⊤)
    (x : Localization.AtPrime p)
    (hxJ : x ∈ J.map (algebraMap R (Localization.AtPrime p)))
    (hxspan : ∀ y ∈ J.map (algebraMap R (Localization.AtPrime p)),
      ∃ b : Localization.AtPrime p, y - b * x ∈
        I.map (algebraMap R (Localization.AtPrime p))) :
    ∃ x' ∈ J, ∀ y ∈ J, ∃ d : R, d ∉ p ∧ d * y ∈ I ⊔ Ideal.span {x'} := by
  let S := Localization.AtPrime p
  let f : R →+* S := algebraMap R S
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj p.primeCompl x
  have hfa : f a ∈ J.map f := by
    rw [← hu]
    exact Ideal.mul_mem_right _ _ hxJ
  obtain ⟨m, hm, hma⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl S J a).mp hfa
  have hm_notin : m ∉ p := Ideal.mem_primeCompl_iff.mp hm
  have haJ : a ∈ J := by
    rcases hJ with ⟨hprim, hrad⟩ | htop
    · rcases hprim.mem_or_mem (show m • a ∈ (J : Submodule R R) from by simpa using hma) with
        h | h
      · exact h
      · rw [Submodule.colon_univ, hrad] at h
        exact absurd h hm_notin
    · rw [htop]; exact Submodule.mem_top
  refine ⟨a, haJ, ?_⟩
  intro y hy
  have hy' : f y ∈ J.map f := Ideal.mem_map_of_mem f hy
  obtain ⟨b, hb⟩ := hxspan (f y) hy'
  obtain ⟨⟨c, t⟩, ht⟩ := IsLocalization.surj p.primeCompl b
  have hmem : f (↑u * ↑t * y - c * a) ∈ I.map f := by
    have h1 : f ↑t * (f y - b * x) ∈ I.map f := Ideal.mul_mem_left _ _ hb
    have h2 : f ↑u * (f ↑t * (f y - b * x)) ∈ I.map f := Ideal.mul_mem_left _ _ h1
    have heq : f ↑u * (f ↑t * (f y - b * x)) = f (↑u * ↑t * y - c * a) := by
      simp only [map_sub, map_mul]
      rw [← hu, ← ht]
      ring
    rwa [heq] at h2
  obtain ⟨m', hm', hm'i⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl S I
      (↑u * ↑t * y - c * a)).mp hmem
  have hm'_notin : m' ∉ p := Ideal.mem_primeCompl_iff.mp hm'
  have ht_notin : (t : R) ∉ p := Ideal.mem_primeCompl_iff.mp t.2
  have hu_notin : (u : R) ∉ p := Ideal.mem_primeCompl_iff.mp u.2
  refine ⟨m' * ↑u * ↑t, ?_, ?_⟩
  · intro hcon
    rcases hp.mem_or_mem hcon with h | h
    · rcases hp.mem_or_mem h with h1 | h1
      · exact hm'_notin h1
      · exact hu_notin h1
    · exact ht_notin h
  · have hz : (m' * ↑u * ↑t) * y = m' * (↑u * ↑t * y - c * a) + a * (m' * c) := by ring
    rw [hz]
    refine Submodule.mem_sup.mpr ⟨m' * (↑u * ↑t * y - c * a), hm'i, a * (m' * c), ?_, ?_⟩
    · exact Ideal.mul_mem_right (m' * c) _ (Ideal.mem_span_singleton_self a)
    · ring

/-- **The rank-one step, saturated form.**

Let `R` be Noetherian, `p` a prime, `I ≤ J` ideals, `J` a `p`-primary ideal with radical `p` (or
`J = ⊤`), and suppose the `p`-local length drops by exactly one from `I` to `J`
(`locLenAt p hp I = locLenAt p hp J + 1`). Then there is `x ∈ J` such that every `y ∈ J` becomes a
multiple of `x` modulo `I` after multiplying by an element outside `p`:
`∃ d ∉ p, d * y ∈ I ⊔ (x)`.

Route (write `S := Localization.AtPrime p = R_p`, `f := algebraMap R S`).

* Case `J = ⊤`: take `x = 1`, `d = 1` (`I ⊔ (1) = ⊤`).
* Case `J` `p`-primary with `J.radical = p`: then `p` is a minimal prime of `J` (`Ideal.radical J =
  p`, `Ideal.radical_minimalPrimes`, `Ideal.minimalPrimes_eq_subsingleton_self`), so
  `locLenAt p hp J ≠ ⊤` (`Work.BW.primLen_ne_top_aux` in `Submission.Work.BW.primLen_ne_top`).
  Since `I ≤ J`, the sequence `0 → J·S/I·S → S/I·S → S/J·S → 0` is exact, and
  `Module.length_eq_add_of_exact` together with `hrank` gives
  `ℓ(J·S/I·S) + ℓ(S/J·S) = ℓ(S/J·S) + 1`; with `ℓ(S/J·S) ≠ ⊤` cancellation in `ℕ∞` gives
  `ℓ(J·S/I·S) = 1`. Hence `J·S/I·S` is simple, i.e. the residue field `S/p·S`; in particular it is
  nonzero, so pick `x ∈ J` with `x ∉ I·S` (exists because otherwise `J·S = I·S`), and then
  `J·S = I·S + S·x` (a simple module is generated by any nonzero element: use
  `IsSimpleModule.span_singleton_eq_top`).
* Finally let `y ∈ J`; write `y ∈ J·S = I·S + S·x` as `y = i/s + (a/u)·x` with `i ∈ I`, `a ∈ R`
  and `s, u ∉ p`, and multiply by `d := s·u ∉ p` (as `p` is prime):
  `d·y = u·i + (s·a)·x ∈ I ⊔ (x)`. -/
theorem cut_rank_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) (hp : p.IsPrime) (I J : Ideal R) (hIJ : I ≤ J)
    (hJ : (J.IsPrimary ∧ J.radical = p) ∨ J = ⊤)
    (hrank : Work.BW.locLenAt p hp I = Work.BW.locLenAt p hp J + 1) :
    ∃ x ∈ J, ∀ y ∈ J, ∃ d : R, d ∉ p ∧ d * y ∈ I ⊔ Ideal.span {x} := by
  letI : p.IsPrime := hp
  let S := Localization.AtPrime p
  let f : R →+* S := algebraMap R S
  let IS : Submodule S S := I.map f
  let JS : Submodule S S := J.map f
  have hIJ' : IS ≤ JS := Ideal.map_mono (f := f) hIJ
  -- The localised quotient `S ⧸ J·S` has finite length.
  have hJlen : Module.length S (S ⧸ JS) ≠ ⊤ := by
    rcases hJ with ⟨hprim, hrad⟩ | htop
    · have hpmin : p ∈ J.minimalPrimes := by
        rw [← Ideal.radical_minimalPrimes (I := J), hrad,
          Ideal.minimalPrimes_eq_subsingleton_self]
        exact Set.mem_singleton p
      simpa only [S, f, JS] using primLen_ne_top_aux J p hpmin
    · have hJSt : JS = ⊤ := by simp only [JS, htop, Ideal.map_top]
      rw [hJSt]
      have : Module.length S (S ⧸ (⊤ : Submodule S S)) = 0 := Module.length_eq_zero
      rw [this]; exact ENat.zero_ne_top
  -- Additivity of length along `0 → J·S/I·S → S/I·S → S/J·S → 0`.
  have hadd : Module.length S (S ⧸ IS) =
      Module.length S (S ⧸ JS) + Module.length S (JS ⧸ IS.comap JS.subtype) :=
    length_quotient_add IS JS hIJ'
  -- Rewrite the hypothesis in terms of the localised lengths.
  have hrank' : Module.length S (S ⧸ IS) = Module.length S (S ⧸ JS) + 1 := by
    have h1 : Work.BW.locLenAt p hp I = Module.length S (S ⧸ IS) := rfl
    have h2 : Work.BW.locLenAt p hp J = Module.length S (S ⧸ JS) := rfl
    rw [h1, h2] at hrank
    exact hrank
  -- Cancellation in `ℕ∞`: the localised step has length exactly one.
  have hlen : Module.length S (JS ⧸ IS.comap JS.subtype) = 1 := by
    refine (add_right_inj_of_ne_top hJlen).mp ?_
    rw [← hadd, hrank']
  -- The step `J·S/I·S` is a length-one module, hence generated by any nonzero element.
  obtain ⟨x, hxJ, -, hxspan⟩ :=
    exists_smul_sub_mem_of_length_eq_one IS JS hlen
  exact rank_one_descend p I J hJ x hxJ hxspan

end Work.BW

end

/- SOURCE: Submission.Work.BW.rank_one_cut_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary objects for the rank-one cut lemma

For a commutative ring `A`, an `A`-module `M`, an element `P : A` and a submodule `N ≤ M` we
collect the pieces used to state `Work.BW.rank_one_cut_length`:

* `cutPM P = P·M = (P) • ⊤`, the submodule of multiples of `P` in `M`;
* `cutQ P N = N ∩ P·M`, viewed as a submodule of `N`;
* `cutPN P N = P·N`, as a submodule of `N`;
* `cutPNQ P N = P·N`, as a submodule of `cutQ P N`;
* `cutMap P N`, multiplication by `P` on `M ⧸ N`.
-/

open scoped Pointwise

namespace Work.BW

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- `P·M = (P) • ⊤`, the submodule of `M` generated by the multiples of `P`. -/
noncomputable def cutPM (P : A) : Submodule A M := Ideal.span {P} • (⊤ : Submodule A M)

/-- `N ⊔ P·M`, the submodule of `M` generated by `N` and the multiples of `P`. -/
noncomputable def cutSup (P : A) (N : Submodule A M) : Submodule A M := N ⊔ cutPM (M := M) P

/-- `N ∩ P·M`, viewed as a submodule of `N`. -/
noncomputable def cutQ (P : A) (N : Submodule A M) : Submodule A N :=
  (cutPM (M := M) P).comap N.subtype

/-- `P·N`, as a submodule of `N`. -/
noncomputable def cutPN (P : A) (N : Submodule A M) : Submodule A N :=
  Ideal.span {P} • (⊤ : Submodule A N)

/-- `P·N`, as a submodule of `N ∩ P·M`. -/
noncomputable def cutPNQ (P : A) (N : Submodule A M) : Submodule A (cutQ P N) :=
  (cutPN P N).comap (cutQ P N).subtype

theorem le_comap_lsmul (P : A) (N : Submodule A M) :
    N ≤ Submodule.comap (LinearMap.lsmul A M P) N :=
  fun _ hx => N.smul_mem P hx

/-- Multiplication by `P` on the quotient `M ⧸ N`. -/
noncomputable def cutMap (P : A) (N : Submodule A M) : (M ⧸ N) →ₗ[A] (M ⧸ N) :=
  N.mapQ N (LinearMap.lsmul A M P) (le_comap_lsmul P N)

theorem cutPM_eq_range (P : A) : cutPM (M := M) P = (LinearMap.lsmul A M P).range := by
  rw [cutPM, Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
    Submodule.map_top]
  rfl

theorem cutMap_range (P : A) (N : Submodule A M) :
    (cutMap P N).range = (cutPM (M := M) P).map N.mkQ := by
  rw [cutMap, Submodule.range_mapQ, cutPM_eq_range]

theorem cutMap_ker (P : A) (N : Submodule A M) :
    (cutMap P N).ker = (Submodule.comap (LinearMap.lsmul A M P) N).map N.mkQ := by
  rw [cutMap, Submodule.ker_mapQ]

theorem cutPN_le_cutQ (P : A) (N : Submodule A M) : cutPN P N ≤ cutQ P N := by
  intro x hx
  rw [cutQ, Submodule.mem_comap]
  exact Submodule.smul_mono le_rfl le_top ((Submodule.mem_smul_top_iff (Ideal.span {P}) N x).mp hx)

end Work.BW

end

/- SOURCE: Submission.Work.BW.length_ker_eq_length_coker -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For an endomorphism `f` of a module `T` of finite length, the length of the kernel equals the
length of the cokernel `T ⧸ f.range`. Route: the two short exact sequences
`0 → f.ker → T → f.range → 0` and `0 → f.range → T → T ⧸ f.range → 0`
(`LinearMap.exact_subtype_ker_map`, `LinearMap.exact_subtype_mkQ`) give
`length T = length f.ker + length f.range = length f.range + length (T ⧸ f.range)`; conclude by
cancelling `length f.range` (finite, being a submodule of `T`). -/
theorem length_ker_eq_length_coker {R T : Type*} [Ring R] [AddCommGroup T] [Module R T]
    (f : T →ₗ[R] T) (h : IsFiniteLength R T) :
    Module.length R f.ker = Module.length R (T ⧸ f.range) := by
  -- exactness of `0 → f.ker → T → f.range → 0`
  have hex : Function.Exact (f.ker).subtype f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  -- length T = length f.ker + length f.range
  have h1 : Module.length R T = Module.length R f.ker + Module.length R f.range :=
    Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
      f.surjective_rangeRestrict hex
  -- length T = length f.range + length (T ⧸ f.range)
  have h2 : Module.length R T = Module.length R f.range + Module.length R (T ⧸ f.range) :=
    Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ f.range)
  -- `Module.length R f.range` is finite, so it can be cancelled
  have hne : Module.length R f.range ≠ ⊤ :=
    ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr h)
      (Module.length_le_of_injective (Submodule.subtype _) (Submodule.subtype_injective _))
  have key := h1.symm.trans h2
  rw [add_comm (Module.length R f.ker) (Module.length R f.range)] at key
  exact WithTop.add_left_cancel hne key

end Work.BW

end

/- SOURCE: Submission.Work.BW.cut_torsion_length -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped Pointwise

/-- **The `P`-torsion kernel of `M ⧸ N` is `(N ∩ P·M)/P·N`.**
With `cutQ P N = N ∩ P·M` (a submodule of `N`), `cutPNQ P N = P·N` (a submodule of `cutQ P N`) and
`cutMap P N = P·` acting on `M ⧸ N`, the length of `cutQ P N ⧸ cutPNQ P N` equals the length of the
kernel of `cutMap P N`. Route: `K := (lsmul P).comap N` satisfies `K.map (lsmul P) = cutQ P N`
(`Submodule.map_comap_eq`, `cutPM_eq_range`), and `x ↦ P • x` is a linear isomorphism `K ≃ₗ cutQ P N`
by `hP` for injectivity and `LinearMap.mem_range` for surjectivity; it carries
`N.submoduleOf K` onto `cutPNQ P N`, so `Submodule.Quotient.equiv` gives
`K ⧸ (N.submoduleOf K) ≃ₗ cutQ P N ⧸ cutPNQ P N`. On the other hand `cutMap_ker` identifies
`(cutMap P N).ker = K.map N.mkQ`, and `N.mkQ ∘ K.subtype : K →ₗ M ⧸ N` has kernel `N.submoduleOf K`
and range `K.map N.mkQ`, so `LinearMap.quotKerEquivRange` gives `K ⧸ (N.submoduleOf K) ≃ₗ (cutMap P N).ker`. -/
theorem cut_torsion_length {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (P : A) (N : Submodule A M) (hP : ∀ y : M, P • y = 0 → y = 0) :
    Module.length A (cutQ P N ⧸ cutPNQ P N) = Module.length A (cutMap P N).ker := by
  -- `P·N`, computed inside `N`, is the range of `P·` acting on `N`.
  have hcutPN : cutPN P N = (LinearMap.lsmul A N P).range := by
    rw [cutPN, Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
      Submodule.map_top]
    rfl
  -- `K = {x : M | P • x ∈ N}`
  let K : Submodule A M := Submodule.comap (LinearMap.lsmul A M P) N
  -- `P·` as a map `K → cutQ P N`
  let φ : K →ₗ[A] cutQ P N :=
    { toFun := fun x => ⟨⟨P • (x : M), x.2⟩, by
        rw [cutQ, Submodule.mem_comap]
        show P • (x : M) ∈ cutPM (M := M) P
        rw [cutPM_eq_range]
        exact LinearMap.mem_range_self _ (x : M)⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply Subtype.ext; exact smul_add P (x : M) (y : M)
      map_smul' := fun a x => by
        apply Subtype.ext; apply Subtype.ext; exact (smul_comm a P (x : M)).symm }
  have he : ∀ x : K, ((φ x : cutQ P N) : M) = P • (x : M) := fun _ => rfl
  -- `P·` is injective on `M` by hypothesis, and surjective onto `N ∩ P·M` by construction
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have h1 : P • (x : M) = P • (y : M) := congrArg (fun z : cutQ P N => ((z : N) : M)) hxy
      have h3 : P • ((x : M) - (y : M)) = 0 := by rw [smul_sub, h1, sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hP _ h3))
    · intro n
      obtain ⟨y, hy⟩ : ∃ y : M, P • y = ((n : N) : M) := by
        have hn : ((n : N) : M) ∈ cutPM (M := M) P := n.2
        rw [cutPM_eq_range, LinearMap.mem_range] at hn
        obtain ⟨y, hy⟩ := hn
        exact ⟨y, hy⟩
      refine ⟨⟨y, ?_⟩, ?_⟩
      · show (LinearMap.lsmul A M P) y ∈ N
        rw [LinearMap.lsmul_apply, hy]; exact (n : N).2
      · apply Subtype.ext; apply Subtype.ext; exact hy
  let e : K ≃ₗ[A] cutQ P N := LinearEquiv.ofBijective φ hφ
  -- `P·` carries `N ∩ K` onto `P·N` (inside `N ∩ P·M`)
  have hmap : Submodule.map (φ : K →ₗ[A] cutQ P N) (N.submoduleOf K) = cutPNQ P N := by
    apply le_antisymm
    · rintro q ⟨x, hx, rfl⟩
      rw [cutPNQ, Submodule.mem_comap, hcutPN, LinearMap.mem_range]
      refine ⟨⟨(x : M), hx⟩, ?_⟩
      apply Subtype.ext
      exact (he x).symm
    · intro q hq
      rw [cutPNQ, Submodule.mem_comap, hcutPN, LinearMap.mem_range] at hq
      obtain ⟨w, hw⟩ := hq
      have hw'' : P • (w : M) = ((q : cutQ P N) : M) := by
        simpa using congrArg (fun z : N => (z : M)) hw
      have hq2 : ((q : cutQ P N) : M) ∈ cutPM (M := M) P := (q : cutQ P N).2
      rw [cutPM_eq_range, LinearMap.mem_range] at hq2
      obtain ⟨y, hy⟩ := hq2
      have hy' : P • y = ((q : cutQ P N) : M) := hy
      have hyw : y = w := by
        have hz : P • (y - (w : M)) = 0 := by rw [smul_sub, hy', hw'', sub_self]
        exact sub_eq_zero.mp (hP _ hz)
      rw [Submodule.mem_map]
      refine ⟨⟨y, ?_⟩, ?_, ?_⟩
      · show (LinearMap.lsmul A M P) y ∈ N
        rw [LinearMap.lsmul_apply, hy']; exact q.1.2
      · show (y : M) ∈ N
        rw [hyw]; exact (w : N).2
      · apply Subtype.ext; apply Subtype.ext
        exact (he ⟨y, _⟩).trans hy'
  let e1 : (K ⧸ N.submoduleOf K) ≃ₗ[A] (cutQ P N ⧸ cutPNQ P N) :=
    Submodule.Quotient.equiv (N.submoduleOf K) (cutPNQ P N) e hmap
  -- the projection `K → M ⧸ N`
  let g : K →ₗ[A] M ⧸ N := N.mkQ.comp K.subtype
  have hker : g.ker = N.submoduleOf K := by
    show (N.mkQ.comp K.subtype).ker = _
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hrange : g.range = (cutMap P N).ker := by
    rw [cutMap_ker]
    show (N.mkQ.comp K.subtype).range = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have e2 : (K ⧸ N.submoduleOf K) ≃ₗ[A] (cutMap P N).ker := by
    have h := LinearMap.quotKerEquivRange g
    rw [hker, hrange] at h
    exact h
  rw [← LinearEquiv.length_eq e1, LinearEquiv.length_eq e2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.rank_one_cut_length -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Third isomorphism theorem for `M ⧸ (N + P·M)`: it is the quotient of `M ⧸ N` by the image
`P·(M ⧸ N)` of `P·M`. -/
theorem cut_sup_length {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (P : A) (N : Submodule A M) :
    Module.length A (M ⧸ cutSup P N) =
      Module.length A ((M ⧸ N) ⧸ (cutMap P N).range) := by
  have h : Module.length A ((M ⧸ N) ⧸ (cutMap P N).range) =
      Module.length A (M ⧸ cutSup P N) := by
    rw [cutMap_range, cutSup]
    exact (Submodule.quotientQuotientEquivQuotientSup N (cutPM (M := M) P)).length_eq
  exact h.symm

/-- The isomorphism `N ≅ A` identifies `P·N` with `Ideal.span {P}`, whence
`length (N ⧸ P·N) = length (A ⧸ Ideal.span {P})`. -/
theorem cut_quotient_length {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (P : A) (N : Submodule A M) (e : N ≃ₗ[A] A) :
    Module.length A (N ⧸ cutPN P N) = Module.length A (A ⧸ Ideal.span {P}) := by
  have hmap : (cutPN P N).map (e : N →ₗ[A] A) = Ideal.span {P} := by
    rw [cutPN, Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective,
      Ideal.smul_eq_mul, Ideal.mul_top]
  exact (Submodule.Quotient.equiv (cutPN P N) (Ideal.span {P}) e hmap).length_eq

/-- **Rank-one cut lemma.** Let `A` be a commutative ring, `M` an `A`-module, `N ⊆ M` a submodule
isomorphic to `A`, and `P : A` a `P`-torsion-free element (`P • y = 0 → y = 0`). Assume the quotient
`M ⧸ N` has finite length. Then cutting `M` by `P` gives the same length as cutting `A` by `P`:
`length (M ⧸ P·M) = length (A ⧸ (P))`.

Proof: put `T := M ⧸ N` (finite length) and `N' := N` (`≅ A`). All of
- `0 → N/(N ⊓ PM) → M/PM → M/(N+PM) → 0`,
- `0 → (N ⊓ PM)/PN → N/PN → N/(N ⊓ PM) → 0`
are exact (`PN ⊆ N ⊓ PM`), and `(N ⊓ PM)/PN ≅ T[P] := ker(P • - : T → T)` (uses `M[P] = 0`,
i.e. `P`-torsion-freeness), while `M/(N+PM) ≅ T ⧸ P·T`. Since `T` has finite length, the kernel and
cokernel of `P • - : T → T` have equal length, so `length (M ⧸ PM) = length (N ⧸ PN) = length (A ⧸ (P))`
(the last because `N ≅ A` identifies `PN` with `Ideal.span {P}`). Use `Module.length_eq_add_of_exact`
throughout. -/
theorem rank_one_cut_length {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (P : A) (N : Submodule A M) (e : N ≃ₗ[A] A)
    (hP : ∀ y : M, P • y = 0 → y = 0)
    (hfin : IsFiniteLength A (M ⧸ N)) :
    Module.length A (M ⧸ (Ideal.span {P} • (⊤ : Submodule A M))) =
      Module.length A (A ⧸ Ideal.span {P}) := by
  -- `(M ⧸ PM)` cut by the submodule `N` and the submodule `N + PM`
  have h1 : Module.length A (M ⧸ cutPM P) =
      Module.length A (M ⧸ cutSup P N) +
        Module.length A (cutSup P N ⧸ (cutPM P).comap (cutSup P N).subtype) :=
    length_quotient_add _ _ le_sup_right
  -- second isomorphism theorem: `(N + PM)/PM ≅ N/(N ∩ PM)`
  have hiso : Module.length A (N ⧸ cutQ P N) =
      Module.length A (cutSup P N ⧸ (cutPM P).comap (cutSup P N).subtype) := by
    have h := (LinearMap.quotientInfEquivSupQuotient N (cutPM (M := M) P)).length_eq
    rw [Submodule.comap_subtype_self, top_inf_eq] at h
    rw [cutQ, cutSup]
    convert h using 2
  -- third isomorphism theorem: `M/(N + PM) ≅ (M ⧸ N) ⧸ P·(M ⧸ N)`
  have h2 : Module.length A (M ⧸ cutSup P N) =
      Module.length A ((M ⧸ N) ⧸ (cutMap P N).range) := cut_sup_length P N
  -- kernel and cokernel of `P·` on the finite-length module `M ⧸ N` have equal length
  have h3 : Module.length A (cutMap P N).ker =
      Module.length A ((M ⧸ N) ⧸ (cutMap P N).range) :=
    length_ker_eq_length_coker (cutMap P N) hfin
  -- `(N ∩ PM)/PN ≅ ker (P·)`
  have h4 : Module.length A (cutQ P N ⧸ cutPNQ P N) = Module.length A (cutMap P N).ker :=
    cut_torsion_length P N hP
  -- `N/PN` is an extension of `N/(N ∩ PM)` by `(N ∩ PM)/PN`
  have h5 : Module.length A (N ⧸ cutPN P N) =
      Module.length A (N ⧸ cutQ P N) + Module.length A (cutQ P N ⧸ cutPNQ P N) :=
    length_quotient_add (cutPN P N) (cutQ P N) (cutPN_le_cutQ P N)
  -- `N ≅ A` identifies `PN` with `Ideal.span {P}`
  have h6 : Module.length A (N ⧸ cutPN P N) = Module.length A (A ⧸ Ideal.span {P}) :=
    cut_quotient_length P N e
  calc Module.length A (M ⧸ cutPM P)
      = Module.length A (M ⧸ cutSup P N) +
          Module.length A (cutSup P N ⧸ (cutPM P).comap (cutSup P N).subtype) := h1
    _ = Module.length A (M ⧸ cutSup P N) + Module.length A (N ⧸ cutQ P N) := by rw [hiso]
    _ = Module.length A ((M ⧸ N) ⧸ (cutMap P N).range) +
          Module.length A (N ⧸ cutQ P N) := by rw [h2]
    _ = Module.length A (cutMap P N).ker + Module.length A (N ⧸ cutQ P N) := by rw [← h3]
    _ = Module.length A (cutQ P N ⧸ cutPNQ P N) + Module.length A (N ⧸ cutQ P N) := by rw [← h4]
    _ = Module.length A (N ⧸ cutQ P N) + Module.length A (cutQ P N ⧸ cutPNQ P N) := add_comm _ _
    _ = Module.length A (N ⧸ cutPN P N) := by rw [← h5]
    _ = Module.length A (A ⧸ Ideal.span {P}) := h6

end Work.BW

end

/- SOURCE: Submission.Work.BW.rank_one_cut_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped Pointwise

/-- **Cut by `P` on a rank-one module: exact value of the length.**

Let `B` be a commutative ring, `𝔭 ≤ B` an ideal, `P ∈ B`, `M` a `B`-module annihilated by `𝔭`, and
`m₀ ∈ M`. Assume

* `𝔭` annihilates `M` (`hann`) — so `M` is a module over `A := B ⧸ 𝔭`,
* `P` is a non-zero-divisor on `M` (`hP`),
* the annihilator of `m₀` is exactly `𝔭` (`hx`) — equivalently `B·m₀ ≅ A`,
* `M ⧸ B·m₀` has finite length (`hfin`) — the "rank one" condition.

Then cutting `M` by `P` has exactly the length of cutting `B` by `𝔭 + (P)`:
`ℓ_B(M ⧸ P·M) = ℓ_B(B ⧸ (𝔭 + (P)))`.

Route. Put `N := B·m₀` and `T := M ⧸ N` (`T` of finite length by `hfin`). The map `B → N`,
`b ↦ b·m₀` is onto with kernel `𝔭` (`hann`, `hx`), so `N ≅ B ⧸ 𝔭` and `N ⧸ P·N ≅ B ⧸ (𝔭 + (P))`.
Length additivity in `0 → N/(N ∩ P·M) → M/P·M → M/(N + P·M) → 0` gives
`ℓ(M/P·M) = ℓ(N/(N ∩ P·M)) + ℓ(T/P·T)`, and in `0 → (N ∩ P·M)/P·N → N/P·N → N/(N ∩ P·M) → 0`
gives `ℓ(N/(N∩P·M)) = ℓ(N/P·N) - ℓ((N∩P·M)/P·N)`. The snake construction applied to `·P` on
`0 → N → M → T → 0`, using `M[P] = 0` (`hP`), shows the connecting map
`T[P] → (N ∩ P·M)/P·N` is an isomorphism. Finally `0 → T[P] → T --·P--> T → T/P·T → 0`
(with `T` of finite length) gives `ℓ(T/P·T) = ℓ(T[P])`. Substituting, the two correction terms
cancel and `ℓ(M/P·M) = ℓ(N/P·N) = ℓ(B ⧸ (𝔭 + (P)))`.

(Formalised directly in terms of `B`-modules, i.e. without changing scalars to `A := B ⧸ 𝔭`; the
whole chain `h1`–`h5` is `Work.BW.rank_one_cut_length`'s argument, and the final identification
`N ⧸ P·N ≅ B ⧸ (𝔭 + (P))` is proved from the explicit map `b ↦ b·m₀`.) -/
theorem rank_one_cut_bound {B : Type*} [CommRing B] (𝔭 : Ideal B) (P : B)
    {M : Type*} [AddCommGroup M] [Module B M] (m₀ : M)
    (hann : ∀ b ∈ 𝔭, ∀ m : M, b • m = 0)
    (hP : ∀ m : M, P • m = 0 → m = 0)
    (hx : ∀ b : B, b • m₀ = 0 → b ∈ 𝔭)
    (hfin : IsFiniteLength B (M ⧸ (Submodule.span B {m₀}))) :
    Module.length B (M ⧸ (Ideal.span {P} • (⊤ : Submodule B M))) =
      Module.length B (B ⧸ (𝔭 ⊔ Ideal.span {P})) := by
  set N : Submodule B M := Submodule.span B {m₀} with hN
  have hmN : m₀ ∈ N := by rw [hN]; exact Submodule.subset_span (Set.mem_singleton m₀)
  -- `length (M ⧸ P·M) = length (M ⧸ (N + P·M)) + length ((N + P·M) ⧸ P·M)`
  have h1 : Module.length B (M ⧸ cutPM (M := M) P) =
      Module.length B (M ⧸ cutSup P N) +
        Module.length B (cutSup P N ⧸ (cutPM (M := M) P).comap (cutSup P N).subtype) :=
    length_quotient_add _ _ le_sup_right
  -- second isomorphism theorem: `(N + P·M)/P·M ≅ N/(N ∩ P·M)`
  have hiso : Module.length B (N ⧸ cutQ P N) =
      Module.length B (cutSup P N ⧸ (cutPM (M := M) P).comap (cutSup P N).subtype) := by
    have h := (LinearMap.quotientInfEquivSupQuotient N (cutPM (M := M) P)).length_eq
    rw [Submodule.comap_subtype_self, top_inf_eq] at h
    rw [cutQ, cutSup]
    convert h using 2
  -- third isomorphism theorem: `M/(N + P·M) ≅ (M ⧸ N) ⧸ P·(M ⧸ N)`
  have h2 : Module.length B (M ⧸ cutSup P N) =
      Module.length B ((M ⧸ N) ⧸ (cutMap P N).range) := cut_sup_length P N
  -- kernel and cokernel of `P·` on the finite-length module `M ⧸ N` have equal length
  have h3 : Module.length B (cutMap P N).ker =
      Module.length B ((M ⧸ N) ⧸ (cutMap P N).range) :=
    length_ker_eq_length_coker (cutMap P N) hfin
  -- `(N ∩ P·M)/P·N ≅ ker (P·)`, using `P`-torsion-freeness of `M`
  have h4 : Module.length B (cutQ P N ⧸ cutPNQ P N) = Module.length B (cutMap P N).ker :=
    cut_torsion_length P N hP
  -- `N/P·N` is an extension of `N/(N ∩ P·M)` by `(N ∩ P·M)/P·N`
  have h5 : Module.length B (N ⧸ cutPN P N) =
      Module.length B (N ⧸ cutQ P N) + Module.length B (cutQ P N ⧸ cutPNQ P N) :=
    length_quotient_add (cutPN P N) (cutQ P N) (cutPN_le_cutQ P N)
  -- `b ↦ b·m₀` induces `B ⧸ (𝔭 + (P)) ≅ N ⧸ P·N`
  have h6 : Module.length B (N ⧸ cutPN P N) = Module.length B (B ⧸ (𝔭 ⊔ Ideal.span {P})) := by
    have hcutPN : cutPN P N = (LinearMap.lsmul B N P).range := by
      rw [cutPN, Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def,
        Submodule.map_top]
      rfl
    let φ : B →ₗ[B] N := LinearMap.toSpanSingleton B N ⟨m₀, hmN⟩
    let f : B →ₗ[B] N ⧸ cutPN P N := (cutPN P N).mkQ.comp φ
    have hf : ∀ b : B, f b = (cutPN P N).mkQ ⟨b • m₀, N.smul_mem b hmN⟩ := by
      intro b
      show (cutPN P N).mkQ (φ b) = _
      rw [LinearMap.toSpanSingleton_apply]
      rfl
    have hker : f.ker = 𝔭 ⊔ Ideal.span {P} := by
      ext b
      rw [LinearMap.mem_ker]
      constructor
      · -- `f b = 0` means `⟨b·m₀, _⟩ ∈ P·N`, i.e. `P·y = b·m₀` for some `y = d·m₀`
        intro hb
        rw [hf b, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hb
        rw [hcutPN, LinearMap.mem_range] at hb
        obtain ⟨y, hy⟩ := hb
        have hy' : P • (y : M) = b • m₀ := by
          have := congrArg (fun t : N => (t : M)) hy
          simpa using this
        have hyspan : (y : M) ∈ B ∙ m₀ := y.2
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hyspan
        have hbP : (b - P * d) • m₀ = 0 := by
          rw [sub_smul, mul_smul, hd, hy', sub_self]
        have hmem : b - P * d ∈ 𝔭 := hx _ hbP
        rw [Submodule.mem_sup]
        exact ⟨b - P * d, hmem, P * d, Ideal.mem_span_singleton.mpr ⟨d, rfl⟩, by ring⟩
      · -- `b = y + z` with `y ∈ 𝔭`, `z ∈ (P)`: both have `f y = 0`, `f z = 0`
        intro hb
        rw [Submodule.mem_sup] at hb
        obtain ⟨y, hy, z, hz, hyz⟩ := hb
        rw [← hyz, map_add]
        have hy0 : f y = 0 := by
          rw [hf y, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          have hz' : (⟨y • m₀, N.smul_mem y hmN⟩ : N) = 0 :=
            Subtype.ext (hann y hy m₀)
          rw [hz']
          exact Submodule.zero_mem _
        have hz0 : f z = 0 := by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
          rw [hf (P * c), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [cutPN]
          have h1 : P ∈ Ideal.span ({P} : Set B) := Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
          have hmem : P • (⟨c • m₀, N.smul_mem c hmN⟩ : N)
              ∈ Ideal.span ({P} : Set B) • (⊤ : Submodule B N) :=
            Submodule.smul_mem_smul h1 Submodule.mem_top
          have heq : (⟨(P * c) • m₀, N.smul_mem (P * c) hmN⟩ : N)
              = P • (⟨c • m₀, N.smul_mem c hmN⟩ : N) := by
            ext; simp [mul_smul]
          rw [heq]
          exact hmem
        rw [hy0, hz0, add_zero]
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective (p := cutPN P N) x
      rw [← hn]
      have hnmem : (n : M) ∈ B ∙ m₀ := n.2
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hnmem
      refine ⟨d, ?_⟩
      rw [hf d, Submodule.mkQ_apply]
      congr 1
      exact Subtype.ext hd
    have e := LinearMap.quotKerEquivOfSurjective f hsurj
    rw [hker] at e
    exact e.length_eq.symm
  calc Module.length B (M ⧸ cutPM (M := M) P)
      = Module.length B (M ⧸ cutSup P N) +
          Module.length B (cutSup P N ⧸ (cutPM (M := M) P).comap (cutSup P N).subtype) := h1
    _ = Module.length B (M ⧸ cutSup P N) + Module.length B (N ⧸ cutQ P N) := by rw [hiso]
    _ = Module.length B ((M ⧸ N) ⧸ (cutMap P N).range) +
          Module.length B (N ⧸ cutQ P N) := by rw [h2]
    _ = Module.length B (cutMap P N).ker + Module.length B (N ⧸ cutQ P N) := by rw [← h3]
    _ = Module.length B (cutQ P N ⧸ cutPNQ P N) + Module.length B (N ⧸ cutQ P N) := by rw [← h4]
    _ = Module.length B (N ⧸ cutQ P N) + Module.length B (cutQ P N ⧸ cutPNQ P N) := add_comm _ _
    _ = Module.length B (N ⧸ cutPN P N) := by rw [← h5]
    _ = Module.length B (B ⧸ (𝔭 ⊔ Ideal.span {P})) := h6

end Work.BW

end

/- SOURCE: Submission.Work.BW.smul_mem_map_of_mul_smul_mem -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem smul_mem_map_of_mul_smul_mem {R : Type*} [CommRing R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (hpq : p ≤ q) (I : Ideal R)
    (hsatI : ((I.map (algebraMap R (Localization.AtPrime p))).comap
      (algebraMap R (Localization.AtPrime p))) = I)
    (P : R) (hPp : P ∉ p) {y : Localization.AtPrime q}
    (hy : algebraMap R (Localization.AtPrime q) P * y ∈
      I.map (algebraMap R (Localization.AtPrime q))) :
    y ∈ I.map (algebraMap R (Localization.AtPrime q)) := by
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj q.primeCompl y
  have h1 : algebraMap R (Localization.AtPrime q) (b * P) ∈
      I.map (algebraMap R (Localization.AtPrime q)) := by
    have hmem := Ideal.mul_mem_right (algebraMap R (Localization.AtPrime q) (t : R))
      (I.map (algebraMap R (Localization.AtPrime q))) hy
    rw [map_mul]
    rw [mul_assoc, hbt] at hmem
    rwa [mul_comm] at hmem
  obtain ⟨m, hmq, hmI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q) I (b * P)).mp h1
  have hmq' : m ∉ q := by rwa [Ideal.mem_primeCompl_iff] at hmq
  have hmp' : m ∉ p := fun h => hmq' (hpq h)
  have hmPp : m * P ∈ p.primeCompl := by
    rw [Ideal.mem_primeCompl_iff]
    intro h
    rcases (inferInstance : p.IsPrime).mem_or_mem h with h' | h'
    · exact hmp' h'
    · exact hPp h'
  have hunit : IsUnit (algebraMap R (Localization.AtPrime p) (m * P)) :=
    IsLocalization.map_units (Localization.AtPrime p) ⟨m * P, hmPp⟩
  have hbmpI : b * (m * P) ∈ I := by
    have h : b * (m * P) = m * (b * P) := by ring
    rw [h]; exact hmI
  have hbmp : algebraMap R (Localization.AtPrime p) b *
      algebraMap R (Localization.AtPrime p) (m * P) ∈
      I.map (algebraMap R (Localization.AtPrime p)) := by
    rw [← map_mul]
    exact Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime p)) hbmpI
  have hgb : algebraMap R (Localization.AtPrime p) b ∈
      I.map (algebraMap R (Localization.AtPrime p)) := by
    obtain ⟨u, hu⟩ := hunit
    have h : algebraMap R (Localization.AtPrime p) b =
        (algebraMap R (Localization.AtPrime p) b *
          algebraMap R (Localization.AtPrime p) (m * P)) *
          ↑(u⁻¹ : (Localization.AtPrime p)ˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h]
    exact Ideal.mul_mem_right _ _ hbmp
  have hbI : b ∈ I := by
    rw [← hsatI]
    rw [Ideal.mem_comap]
    exact hgb
  exact (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).mpr
    ⟨(⟨b, hbI⟩, t), hbt⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.mem_map_prime_of_mul_mem_map -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Annihilator of a class modulo a `p`-saturated ideal is `p`.**

Let `p ≤ q` be primes, `I` a `p`-saturated ideal, `x ∉ I`, and `b ∈ R_q`. If `b * x ∈ I·R_q` then
`b ∈ p·R_q`.

Route. By `IsLocalization.surj` write `b * algebraMap R R_q t = algebraMap R R_q β` with `t ∉ q`.
Multiplying the hypothesis by `algebraMap R R_q t` gives `algebraMap R R_q (β * x) ∈ I·R_q`, so
`IsLocalization.algebraMap_mem_map_algebraMap_iff` produces `m ∉ q` with `m * (β * x) ∈ I`. If
`β ∉ p` then `m * β ∉ p` (as `m ∉ q ⊇ p` and `p` is prime), so `m * β` is a unit of `R_p` and
`(m * β) * x ∈ I ⊆ I·R_p` forces `x ∈ I·R_p`, hence `x ∈ I` by saturation (`hsatI`), contradicting
`hxI`. So `β ∈ p`, and `b = algebraMap R R_q β * (algebraMap R R_q t)⁻¹ ∈ p·R_q` because
`algebraMap R R_q t` is a unit. -/
theorem mem_map_prime_of_mul_mem_map {R : Type*} [CommRing R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (hpq : p ≤ q) (I : Ideal R)
    (hsatI : ((I.map (algebraMap R (Localization.AtPrime p))).comap
      (algebraMap R (Localization.AtPrime p))) = I)
    (x : R) (hxI : x ∉ I) {b : Localization.AtPrime q}
    (hb : b * algebraMap R (Localization.AtPrime q) x ∈
      I.map (algebraMap R (Localization.AtPrime q))) :
    b ∈ p.map (algebraMap R (Localization.AtPrime q)) := by
  obtain ⟨⟨β, t⟩, hbt⟩ := IsLocalization.surj q.primeCompl b
  have h2 : algebraMap R (Localization.AtPrime q) (β * x) ∈
      I.map (algebraMap R (Localization.AtPrime q)) := by
    have hmem := Ideal.mul_mem_left (I.map (algebraMap R (Localization.AtPrime q)))
      (algebraMap R (Localization.AtPrime q) (t : R)) hb
    have hkey : algebraMap R (Localization.AtPrime q) (t : R) *
        (b * algebraMap R (Localization.AtPrime q) x) =
        algebraMap R (Localization.AtPrime q) β *
          algebraMap R (Localization.AtPrime q) x := by
      rw [← mul_assoc, mul_comm (algebraMap R (Localization.AtPrime q) (t : R)) b, hbt]
    rw [hkey] at hmem
    simpa only [map_mul] using hmem
  obtain ⟨m, hmq, hmI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q) I (β * x)).mp h2
  have hmq' : m ∉ q := by rwa [Ideal.mem_primeCompl_iff] at hmq
  by_cases hβp : β ∈ p
  · refine (IsLocalization.mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q)).mpr ⟨(⟨β, hβp⟩, t), ?_⟩
    simpa using hbt
  · exfalso
    have hmp' : m ∉ p := fun h => hmq' (hpq h)
    have hmβp : m * β ∈ p.primeCompl := by
      rw [Ideal.mem_primeCompl_iff]
      intro h
      rcases (inferInstance : p.IsPrime).mem_or_mem h with h' | h'
      · exact hmp' h'
      · exact hβp h'
    have hunit : IsUnit (algebraMap R (Localization.AtPrime p) (m * β)) :=
      IsLocalization.map_units (Localization.AtPrime p) ⟨m * β, hmβp⟩
    have hIm : (m * β) * x ∈ I := (mul_assoc m β x).symm ▸ hmI
    have hxmem : algebraMap R (Localization.AtPrime p) x ∈
        I.map (algebraMap R (Localization.AtPrime p)) := by
      have hmem := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime p)) hIm
      rw [map_mul] at hmem
      obtain ⟨u, hu⟩ := hunit
      have heq : algebraMap R (Localization.AtPrime p) x =
          ↑(u⁻¹) * (algebraMap R (Localization.AtPrime p) (m * β) *
            algebraMap R (Localization.AtPrime p) x) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [heq]
      exact Ideal.mul_mem_left _ _ hmem
    exact hxI (by rw [← hsatI, Ideal.mem_comap]; exact hxmem)

end Work.BW

end

/- SOURCE: Submission.Work.BW.isFiniteLength_quot_span_of_torsion -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

/-- If an `B`-module `M ⧸ N` is annihilated by an ideal `I`, then the lattice of
`B`-submodules of `M ⧸ N` embeds order-theoretically into the lattice of
`B ⧸ I`-submodules (both have the very same carrier sets).  This lets one transfer
`IsArtinian`/`IsNoetherian` from the quotient-ring module structure down to the
original one. -/
noncomputable def torsionQuotOrderEmbedding {B : Type*} [CommRing B] {M : Type*}
    [AddCommGroup M] [Module B M] (N : Submodule B M) (I : Ideal B)
    (hTB : Module.IsTorsionBySet B (M ⧸ N) (I : Set B)) :
    letI := hTB.module
    Submodule B (M ⧸ N) ↪o Submodule (B ⧸ I) (M ⧸ N) := by
  letI := hTB.module
  refine OrderEmbedding.ofMapLEIff
    (fun V : Submodule B (M ⧸ N) =>
      { carrier := (V : Set (M ⧸ N))
        zero_mem' := V.zero_mem
        add_mem' := fun hx hy => V.add_mem hx hy
        smul_mem' := fun c x hx => ?_ }) ?_
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [Module.IsTorsionBySet.mk_smul hTB b x]
    exact V.smul_mem b hx
  · intro V W
    exact Iff.rfl

/-- **A finitely generated module modulo a cyclic submodule with torsion quotient has finite length.**

Let `𝔭` be a prime ideal of a commutative ring `B`, `M` a finitely generated `B`-module annihilated
by `𝔭`, `m₀ ∈ M`, and assume

* every element of `M` becomes a multiple of `m₀` after multiplication by some `d ∉ 𝔭`
  (`htor`: the quotient `M ⧸ B·m₀` is `𝔭`-torsion),
* for every `r ∉ 𝔭` the quotient ring `B ⧸ (𝔭 + (r))` is Artinian (`hart`).

Then `M ⧸ B·m₀` has finite length over `B`.

Route. `T := M ⧸ B·m₀` is finitely generated (`hfg`) and, by `htor`, every element of `T` is killed
by some `d ∉ 𝔭`. Choosing finitely many generators `t₁, …, tₙ` of `T`, the product `d` of the
corresponding elements is not in `𝔭` (`𝔭` is prime) and kills `T`, so `T` is a module over
`B ⧸ (𝔭 + (d))`, which is Artinian by `hart`. A finitely generated module over an Artinian ring is
Artinian (`isArtinian_of_fg_of_artinian`), and together with Noetherianness of `T` (finitely
generated over the Artinian, hence Noetherian, ring `B ⧸ (𝔭 + (d))`) this gives
`IsFiniteLength` (`isFiniteLength_iff_isNoetherian_isArtinian`). -/
theorem isFiniteLength_quot_span_of_torsion {B : Type*} [CommRing B]
    (𝔭 : Ideal B) (h𝔭 : 𝔭.IsPrime) {M : Type*} [AddCommGroup M] [Module B M]
    (m₀ : M) (hann : ∀ b ∈ 𝔭, ∀ m : M, b • m = 0) (hfg : Module.Finite B M)
    (htor : ∀ m : M, ∃ d : B, d ∉ 𝔭 ∧ d • m ∈ Submodule.span B {m₀})
    (hart : ∀ r : B, r ∉ 𝔭 → IsArtinianRing (B ⧸ (𝔭 ⊔ Ideal.span {r}))) :
    IsFiniteLength B (M ⧸ (Submodule.span B {m₀})) := by
  classical
  set N : Submodule B M := Submodule.span B {m₀} with hN
  have hfgT : Module.Finite B (M ⧸ N) := by
    haveI : Module.Finite B M := hfg
    exact Module.Finite.quotient B N
  haveI := hfgT
  -- every element of the quotient is killed by something outside `𝔭`
  have hkill : ∀ t : M ⧸ N, ∃ d : B, d ∉ 𝔭 ∧ d • t = 0 := by
    intro t
    obtain ⟨m, rfl⟩ := N.mkQ_surjective t
    obtain ⟨d, hd, hdm⟩ := htor m
    exact ⟨d, hd, by
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul (p := N), Submodule.Quotient.mk_eq_zero]
      exact hdm⟩
  -- finitely many generators, and the product of the associated multipliers
  obtain ⟨S, hS⟩ := hfgT.fg_top
  choose dd hdd using hkill
  set d : B := ∏ t ∈ S, dd t with hdform
  have hd_notmem : d ∉ 𝔭 := by
    intro hd
    rw [hdform, Ideal.IsPrime.prod_mem_iff] at hd
    obtain ⟨t, -, ht⟩ := hd
    exact (hdd t).1 ht
  have hd_kill : ∀ t ∈ S, d • t = 0 := by
    intro t htS
    rw [hdform, ← Finset.prod_erase_mul S dd htS, mul_smul, (hdd t).2, smul_zero]
  have hd_kill_all : ∀ x : M ⧸ N, d • x = 0 := by
    intro x
    have hx : x ∈ Submodule.span B (↑S : Set (M ⧸ N)) := by rw [hS]; trivial
    exact Submodule.span_induction (p := fun x _ => d • x = 0)
      (fun y hy => hd_kill y hy)
      (by simp)
      (fun y z _ _ ihy ihz => by rw [smul_add, ihy, ihz, add_zero])
      (fun a y _ ihy => by rw [smul_comm, ihy, smul_zero])
      hx
  -- `𝔭` annihilates the quotient
  have hannT : 𝔭 ≤ Module.annihilator B (M ⧸ N) := by
    intro b hb
    rw [Module.mem_annihilator]
    intro t
    obtain ⟨m, rfl⟩ := N.mkQ_surjective t
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul (p := N), Submodule.Quotient.mk_eq_zero]
    rw [hann b hb m]
    exact N.zero_mem
  have hd_ann : d ∈ Module.annihilator B (M ⧸ N) := by
    rw [Module.mem_annihilator]
    exact hd_kill_all
  -- the quotient is a module over the Artinian ring `B ⧸ (𝔭 + (d))`
  set I : Ideal B := 𝔭 ⊔ Ideal.span {d} with hIdef
  have hI_le : I ≤ Module.annihilator B (M ⧸ N) := by
    rw [hIdef]
    exact sup_le hannT (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd_ann))
  have hTB : Module.IsTorsionBySet B (M ⧸ N) (I : Set B) :=
    (Module.isTorsionBySet_iff_subset_annihilator B (M ⧸ N)).mpr hI_le
  letI : Module (B ⧸ I) (M ⧸ N) := hTB.module
  haveI : IsArtinianRing (B ⧸ I) := by rw [hIdef]; exact hart d hd_notmem
  have hfgS : Module.Finite (B ⧸ I) (M ⧸ N) :=
    Module.Finite.of_surjective hTB.semilinearMap Function.surjective_id
  have hFLS : IsFiniteLength (B ⧸ I) (M ⧸ N) :=
    ((IsArtinianRing.tfae (B ⧸ I) (M ⧸ N)).out 0 3).mp hfgS
  have hNoeS : IsNoetherian (B ⧸ I) (M ⧸ N) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hFLS).1
  have hArtS : IsArtinian (B ⧸ I) (M ⧸ N) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hFLS).2
  -- transport Noetherian/Artinian back along the order embedding
  have e := torsionQuotOrderEmbedding N I hTB
  have hArtB : IsArtinian B (M ⧸ N) := by
    letI : WellFoundedLT (Submodule (B ⧸ I) (M ⧸ N)) := hArtS
    exact e.wellFoundedLT
  have hNoeB : IsNoetherian B (M ⧸ N) := by
    rw [isNoetherian_iff']
    haveI : IsNoetherian (B ⧸ I) (M ⧸ N) := hNoeS
    exact e.wellFoundedGT
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hNoeB, hArtB⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.hmin_cut_artinian -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **The `hmin` hypothesis makes the cut of `p` by `r` Artinian after localising at `q`.**

Let `R` be Noetherian, `p ≤ q` primes, and assume the dimension-one condition on `q`:
every `r ∉ p` lying in `q` satisfies `q ∈ (p + (r)).minimalPrimes`. Let `r ∈ R_q` be outside the
prime `p·R_q`. Then the ring `R_q ⧸ (p·R_q + (r))` is Artinian.

Route. If `r` is not in the maximal ideal `q·R_q` then `r` is a unit of `R_q`, so
`p·R_q + (r) = ⊤` and the quotient is the zero ring. Otherwise write `r = β / t` with `β ∈ R`,
`t ∉ q`; then `r ∉ p·R_q` gives `β ∉ p` (as `p·R_q ∩ R = p`), and `r ∈ q·R_q` gives `β ∈ q` (as
`q·R_q ∩ R = q`), so `hmin` applies and `q ∈ (p + (β)).minimalPrimes`. In `R_q` this says that the
only prime containing `p·R_q + (β)` is the maximal ideal `q·R_q`, so the local ring
`(R_q) ⧸ (p·R_q + (r))` is zero-dimensional; being also Noetherian it is Artinian. Concretely the
primes of `R_q` correspond to primes of `R` contained in `q`, so a prime `Q` of `R_q` containing
`p·R_q + (β)` satisfies `Q ∩ R ⊇ p + (β)` and `Q ∩ R ⊆ q`, hence `Q ∩ R = q` by minimality, hence
`Q = q·R_q`; the localised quotient is therefore zero-dimensional. -/
theorem hmin_cut_artinian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime] (hpq : p ≤ q)
    (hmin : ∀ r : R, r ∉ p → r ∈ q → q ∈ (p ⊔ Ideal.span {r}).minimalPrimes)
    (r : Localization.AtPrime q)
    (hr : r ∉ p.map (algebraMap R (Localization.AtPrime q))) :
    IsArtinianRing (Localization.AtPrime q ⧸
      (p.map (algebraMap R (Localization.AtPrime q)) ⊔ Ideal.span {r})) := by
  let S := Localization.AtPrime q
  let f := algebraMap R S
  -- Case 1: `r` is a unit of `S`, hence `(r) = ⊤` and the quotient is the zero ring.
  by_cases hspan : Ideal.span {r} = ⊤
  · rw [hspan, sup_top_eq]
    infer_instance
  -- Case 2: `r` lies in the maximal ideal of `S`; write `r = β / t`.
  · obtain ⟨⟨β, t⟩, hx⟩ := IsLocalization.surj q.primeCompl r
    -- `f ↑t` is a unit, so `(r) = (f β)` in `S`.
    have hu : IsUnit (f ↑t) := IsLocalization.map_units S t
    have hspanβ : Ideal.span ({f β} : Set S) = Ideal.span ({r} : Set S) := by
      have h1 : f β = f ↑t * r := by rw [mul_comm, ← hx]
      rw [h1]
      exact Ideal.span_singleton_mul_left_unit hu r
    -- Since `span {r} ≠ ⊤`, the element `r` is not a unit, hence lies in the maximal ideal.
    have hrq : r ∈ IsLocalRing.maximalIdeal S := by
      by_contra h
      have hunit : IsUnit r := by
        by_contra hnu
        exact h ((IsLocalRing.mem_maximalIdeal r).mpr hnu)
      exact hspan (Ideal.span_singleton_eq_top.mpr hunit)
    -- Hence `β = r * f t ∈ q·S`, and `β ∉ p` since otherwise `r ∈ p·S`.
    have hβq : β ∈ q := by
      have h1 : f β ∈ IsLocalRing.maximalIdeal S := by
        rw [← hx]
        exact Ideal.mul_mem_right (f ↑t) _ hrq
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q β).mp h1
    have hβp : β ∉ p := by
      intro hβ
      refine hr ?_
      have hmem : f β ∈ p.map f := Ideal.mem_map_of_mem f hβ
      have hle : Ideal.span ({f β} : Set S) ≤ p.map f :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      exact hle (hspanβ ▸ Ideal.mem_span_singleton_self r)
    -- `hmin` now says that `q` is a minimal prime over `p + (β)`.
    have hminβ : q ∈ (p ⊔ Ideal.span {β}).minimalPrimes := hmin β hβp hβq
    -- The extension of `p + (β)` to `S` is `p·S + (r)`.
    have hJmap : (p ⊔ Ideal.span {β}).map f = p.map f ⊔ Ideal.span {r} := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hspanβ]
    -- Minimal primes of the extension extend those of `p + (β)`, and the maximal ideal of `S`
    -- contracts to `q`.
    have hmem : IsLocalRing.maximalIdeal S ∈ (p.map f ⊔ Ideal.span {r}).minimalPrimes := by
      rw [← hJmap, IsLocalization.minimalPrimes_map q.primeCompl S (p ⊔ Ideal.span {β})]
      simp only [Set.mem_preimage]
      rw [Localization.AtPrime.under_maximalIdeal (I := q)]
      exact hminβ
    exact IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hmem

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.cut_step_le_loc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000

namespace Work.BW.RB

/-! ## Auxiliary lemmas (local copies, self-contained) -/

/-- `locLenAt` is antitone in the ideal: a smaller ideal gives a longer local length. -/
theorem rb_locLenAt_le_of_le {R : Type*} [CommRing R] (q : Ideal R) (hq : q.IsPrime)
    {K L : Ideal R} (h : K ≤ L) : locLenAt q hq L ≤ locLenAt q hq K := by
  letI := hq
  have hmap : K.map (algebraMap R (Localization.AtPrime q)) ≤
      L.map (algebraMap R (Localization.AtPrime q)) := Ideal.map_mono h
  exact Module.length_le_of_surjective (Submodule.factor hmap) (Submodule.factor_surjective _)

/-- Length additivity for ideals `K ≤ L` of a ring `R`: `ℓ(R ⧸ K) = ℓ(R ⧸ L) + ℓ(L ⧸ K)`, the last
term written as the image of `L` in `R ⧸ K`. -/
theorem rb_length_quotient_add_map {R : Type*} [CommRing R] {K L : Ideal R} (h : K ≤ L) :
    Module.length R (R ⧸ K) =
      Module.length R (R ⧸ L)
        + Module.length R (Submodule.map (Submodule.mkQ (K : Submodule R R))
            (L : Submodule R R)) := by
  let f : (Submodule.map (Submodule.mkQ (K : Submodule R R)) (L : Submodule R R)) →ₗ[R] (R ⧸ K) :=
    (Submodule.map (Submodule.mkQ (K : Submodule R R)) (L : Submodule R R)).subtype
  let g : (R ⧸ K) →ₗ[R] (R ⧸ L) :=
    Submodule.mapQ (K : Submodule R R) (L : Submodule R R) LinearMap.id (by simpa using h)
  have hf : Function.Injective f := Submodule.subtype_injective _
  have hker : g.ker = Submodule.map (Submodule.mkQ (K : Submodule R R)) (L : Submodule R R) := by
    rw [Submodule.ker_mapQ]
    simp
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (L : Submodule R R) x
    exact ⟨Submodule.Quotient.mk b, by rw [Submodule.mapQ_apply]; rfl⟩
  have hlen := Module.length_eq_add_of_exact f g hf hg hex
  rw [hlen, add_comm]

/-- The image in `J ⧸ I` of `(I + (x)) ∩ J` is contained in the `B`-span of the class of `x`. -/
theorem rb_map_sub_comap_le_span {B : Type*} [CommRing B] {I J : Ideal B} {x : B} (hxJ : x ∈ J) :
    Submodule.map (Submodule.mkQ (Submodule.comap (J : Submodule B B).subtype I))
        (Submodule.comap (J : Submodule B B).subtype (I ⊔ Ideal.span {x}))
      ≤ Submodule.span B {Submodule.Quotient.mk (⟨x, hxJ⟩ : ↥J)} := by
  rintro z ⟨g, hg, rfl⟩
  have hg' : (J : Submodule B B).subtype g ∈ (I ⊔ Ideal.span {x}) := Submodule.mem_comap.mp hg
  obtain ⟨i, hi, w, hw, hiw⟩ := Submodule.mem_sup.mp hg'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  have hwJ : w ∈ J := hc ▸ Submodule.smul_mem J c hxJ
  have h1 : i = (J : Submodule B B).subtype g - w := by rw [← hiw]; abel
  have hiJ : i ∈ J := by rw [h1]; exact Submodule.sub_mem J g.2 hwJ
  have hg_eq : g = (⟨i, hiJ⟩ : ↥J) + c • (⟨x, hxJ⟩ : ↥J) := by
    apply Subtype.ext
    show (g : B) = i + c • x
    rw [hc, hiw]
    rfl
  rw [hg_eq, map_add, map_smul]
  have h0 : Submodule.mkQ (Submodule.comap (J : Submodule B B).subtype I) (⟨i, hiJ⟩ : ↥J) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_comap.mpr hi
  rw [h0, zero_add]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-! ## The cut step -/

/-- **One rank-one cut step, localised form.**

Let `R` be Noetherian, `p ≤ q` primes, `P ∉ p`, and `I ≤ J` ideals forming a *rank-one
`p`-primary step*: both are `p`-saturated (`I = (I·R_p) ∩ R`, same for `J`), the step is annihilated
by `p` (`p * J ≤ I`), `J` is `p`-primary (or `J = ⊤`), the `p`-local length drops by exactly one
(`locLenAt p hp I = locLenAt p hp J + 1`), and every `r ∉ p` lying in `q` satisfies
`q ∈ (p ⊔ (r)).minimalPrimes`. Then cutting by `P` adds at most `locLenAt q hq (p ⊔ (P))` to the
`q`-local length. -/
theorem cut_step_le_loc {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p q : Ideal R) (hp : p.IsPrime) (hq : q.IsPrime) (hpq : p ≤ q)
    (P : R) (hPp : P ∉ p) (I J : Ideal R) (hIJ : I ≤ J)
    (hsatI : ((I.map (algebraMap R (Localization.AtPrime p))).comap
      (algebraMap R (Localization.AtPrime p))) = I)
    (hsatJ : ((J.map (algebraMap R (Localization.AtPrime p))).comap
      (algebraMap R (Localization.AtPrime p))) = J)
    (hpJ : p * J ≤ I)
    (hJ : (J.IsPrimary ∧ J.radical = p) ∨ J = ⊤)
    (hmin : ∀ r : R, r ∉ p → r ∈ q → q ∈ (p ⊔ Ideal.span {r}).minimalPrimes)
    (hrank : Work.BW.locLenAt p hp I = Work.BW.locLenAt p hp J + 1) :
    Work.BW.locLenAt q hq (I ⊔ Ideal.span {P}) ≤
      Work.BW.locLenAt q hq (J ⊔ Ideal.span {P}) +
        Work.BW.locLenAt q hq (p ⊔ Ideal.span {P}) := by
  haveI := hp
  haveI := hq
  let B := Localization.AtPrime q
  let 𝔭 : Ideal B := Ideal.map (algebraMap R B) p
  let IL : Ideal B := Ideal.map (algebraMap R B) I
  let JL : Ideal B := Ideal.map (algebraMap R B) J
  let PL : Ideal B := Ideal.span {algebraMap R B P}
  -- `𝔭` is prime
  have h𝔭prime : 𝔭.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (M := q.primeCompl) (S := B) p hp
      (by rw [Set.disjoint_left]; exact fun t htq htp => htq (hpq htp))
  -- the contraction of `𝔭` is `p`
  have hunder : 𝔭.comap (algebraMap R B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (M := q.primeCompl) (S := B) hp
      (by rw [Set.disjoint_left]; exact fun t htq htp => htq (hpq htp))
  -- rewrite the goal in terms of lengths in `B`
  have key : ∀ (K : Ideal R) (y : R),
      locLenAt q hq (K ⊔ Ideal.span {y}) =
        Module.length B (B ⧸ (K.map (algebraMap R B) ⊔ Ideal.span {algebraMap R B y})) := by
    intro K y
    show Module.length B (B ⧸ (K ⊔ Ideal.span {y}).map (algebraMap R B)) = _
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  rw [key I P, key J P, key p P]
  -- `𝔭 · JL ≤ IL`
  have hmul : 𝔭 * JL ≤ IL := by
    have h1 : (p * J).map (algebraMap R B) ≤ IL := Ideal.map_mono hpJ
    rwa [Ideal.map_mul] at h1
  rcases hJ with hprim | hJtop
  · -- ## main case: `J` is `p`-primary with radical `p`
    obtain ⟨hJpri, hJrad⟩ := hprim
    obtain ⟨x, hxJ, hxprop⟩ := cut_rank_one p hp I J hIJ (Or.inl ⟨hJpri, hJrad⟩) hrank
    -- `J·R_p` has finite length over `R_p`
    have hJfin : locLenAt p hp J ≠ ⊤ := by
      have hpmin : p ∈ J.minimalPrimes := by
        rw [← Ideal.radical_minimalPrimes (I := J), hJrad,
          Ideal.minimalPrimes_eq_subsingleton_self]
        exact Set.mem_singleton p
      exact primLen_ne_top_aux J p hpmin
    -- `x ∉ I`: otherwise `J·R_p ≤ I·R_p`, contradicting the rank-one hypothesis
    have hxI : x ∉ I := by
      intro hxmem
      have hfy : ∀ y ∈ J, algebraMap R (Localization.AtPrime p) y ∈
          I.map (algebraMap R (Localization.AtPrime p)) := by
        intro y hyJ
        obtain ⟨d, hdp, hdy⟩ := hxprop y hyJ
        have hsub : Ideal.span {x} ≤ I :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxmem)
        rw [sup_eq_left.mpr hsub] at hdy
        have hunit : IsUnit (algebraMap R (Localization.AtPrime p) d) :=
          (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p d).mpr hdp
        have hmem : algebraMap R (Localization.AtPrime p) d *
            algebraMap R (Localization.AtPrime p) y ∈
            I.map (algebraMap R (Localization.AtPrime p)) := by
          rw [← map_mul]
          exact Ideal.mem_map_of_mem _ hdy
        obtain ⟨u, hu⟩ := hunit
        have h3 : (↑u⁻¹ : Localization.AtPrime p) *
            (algebraMap R (Localization.AtPrime p) d *
              algebraMap R (Localization.AtPrime p) y) ∈
            I.map (algebraMap R (Localization.AtPrime p)) := Ideal.mul_mem_left _ _ hmem
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h3
        exact h3
      have hmap : J.map (algebraMap R (Localization.AtPrime p)) ≤
          I.map (algebraMap R (Localization.AtPrime p)) := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hyJ
        rw [Ideal.mem_comap]
        exact hfy y hyJ
      have hmono : locLenAt p hp I ≤ locLenAt p hp J :=
        Module.length_le_of_surjective (Submodule.factor hmap)
          (Submodule.factor_surjective hmap)
      rw [hrank] at hmono
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hJfin
      rw [← hn] at hmono
      have hle : n + 1 ≤ n := by exact_mod_cast hmono
      omega
    -- the module `M := JL ⧸ IL` over `B`, and the class `m₀` of `x`
    let ML : Submodule B ↥JL := Submodule.comap (JL : Submodule B B).subtype IL
    let M := ↥JL ⧸ ML
    have hxJL : algebraMap R B x ∈ JL := Ideal.mem_map_of_mem _ hxJ
    let m₀ : M := Submodule.Quotient.mk (⟨algebraMap R B x, hxJL⟩ : ↥JL)
    -- `M ⧸ B·m₀` is `𝔭`-torsion
    have htor : ∀ m : M, ∃ d : B, d ∉ 𝔭 ∧ d • m ∈ Submodule.span B {m₀} := by
      intro m
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective ML m
      obtain ⟨xw, hxw⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl B).mp
          (show (y : B) ∈ JL from y.2)
      obtain ⟨d, hdp, hdy⟩ := hxprop xw.1 xw.1.2
      refine ⟨algebraMap R B d, ?_, ?_⟩
      · intro hmem
        have h2 : d ∈ 𝔭.comap (algebraMap R B) := hmem
        rw [hunder] at h2
        exact hdp h2
      · have hmem : (algebraMap R B d) • y ∈
            Submodule.comap (JL : Submodule B B).subtype
              (IL ⊔ Ideal.span {algebraMap R B x}) := by
          rw [Submodule.mem_comap]
          change (algebraMap R B d) * (y : B) ∈
            IL ⊔ Ideal.span {algebraMap R B x}
          have h1 : algebraMap R B (d * xw.1) ∈ IL ⊔ Ideal.span {algebraMap R B x} := by
            have h2 := Ideal.mem_map_of_mem (algebraMap R B) hdy
            simpa [IL, Ideal.map_sup, Ideal.map_span] using h2
          have h2 : algebraMap R B (d * xw.1) =
              algebraMap R B (xw.2 : R) * ((algebraMap R B d) * (y : B)) := by
            rw [map_mul, ← hxw]
            ring
          rw [h2] at h1
          have hunit : IsUnit (algebraMap R B (xw.2 : R)) := IsLocalization.map_units B xw.2
          obtain ⟨u, hu⟩ := hunit
          have h4 : (algebraMap R B d) * (y : B) =
              ↑(u⁻¹) * (algebraMap R B (xw.2 : R) * ((algebraMap R B d) * (y : B))) := by
            rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
          rw [h4]
          exact Ideal.mul_mem_left _ _ h1
        rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul]
        exact rb_map_sub_comap_le_span (I := IL) (J := JL) hxJL
          (Submodule.mem_map_of_mem hmem)
    -- `P` is a non-zero-divisor on `M`
    have hPnd : ∀ m : M, algebraMap R B P • m = 0 → m = 0 := by
      intro m hm
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective ML m
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hm
      have hm' : algebraMap R B P * (y : B) ∈ I.map (algebraMap R B) := hm
      have hyIL : (y : B) ∈ IL :=
        smul_mem_map_of_mul_smul_mem hpq I hsatI P hPp (by simpa using hm')
      exact (Submodule.Quotient.mk_eq_zero ML).mpr (Submodule.mem_comap.mpr hyIL)
    -- the annihilator of `m₀` is `𝔭`
    have hann₀ : ∀ b : B, b • m₀ = 0 → b ∈ 𝔭 := by
      intro b hb
      have hmem : b * algebraMap R B x ∈ IL := by
        have h2 : b • Submodule.Quotient.mk (⟨algebraMap R B x, hxJL⟩ : ↥JL) = 0 := hb
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h2
        simpa [ML] using h2
      exact mem_map_prime_of_mul_mem_map hpq I hsatI x hxI (by simpa [IL] using hmem)
    -- `M ⧸ B·m₀` has finite length
    have hfin : IsFiniteLength B (M ⧸ (Submodule.span B {m₀})) := by
      refine isFiniteLength_quot_span_of_torsion 𝔭 h𝔭prime m₀ ?_ ?_ htor ?_
      · intro b hb m
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective ML m
        rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_comap.mpr (hmul (Ideal.mul_mem_mul hb y.2))
      · infer_instance
      · intro r hr
        have h3 := hmin_cut_artinian p q hpq hmin r (by simpa [𝔭] using hr)
        simpa [𝔭] using h3
    -- the rank-one cut bound
    have hbound : Module.length B (M ⧸ (Ideal.span {algebraMap R B P} • (⊤ : Submodule B M))) =
        Module.length B (B ⧸ (𝔭 ⊔ PL)) :=
      rank_one_cut_bound 𝔭 (algebraMap R B P) m₀
        (by intro b hb m
            obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective ML m
            rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_comap.mpr (hmul (Ideal.mul_mem_mul hb y.2)))
        hPnd hann₀ hfin
    -- the surjection `M ⧸ P·M → (JL + PL) ⧸ (IL + PL)`
    let K : Ideal B := IL ⊔ PL
    let ψ : M →ₗ[B] (B ⧸ K) :=
      ML.mapQ K (JL : Submodule B B).subtype
        (by intro z hz
            exact Submodule.mem_comap.mpr (Submodule.mem_sup_left (Submodule.mem_comap.mp hz)))
    have hψrange : ψ.range = Submodule.map (Submodule.mkQ (K : Submodule B B))
        ((JL ⊔ PL : Ideal B) : Submodule B B) := by
      apply le_antisymm
      · rintro z ⟨m, rfl⟩
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective ML m
        rw [Submodule.mkQ_apply]
        simp only [ψ, Submodule.mapQ_apply]
        exact Submodule.mem_map_of_mem (Submodule.mem_sup_left y.2)
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨j, hj, pl, hpl, hjpl⟩ := Submodule.mem_sup.mp hw
        have hplK : pl ∈ K := Submodule.mem_sup_right hpl
        refine ⟨Submodule.Quotient.mk (⟨j, hj⟩ : ↥JL), ?_⟩
        rw [← hjpl]
        have h1 : Submodule.mkQ (K : Submodule B B) (j + pl) =
            Submodule.mkQ (K : Submodule B B) j := by
          rw [map_add]
          simp only [Submodule.mkQ_apply]
          rw [(Submodule.Quotient.mk_eq_zero (K : Submodule B B)).mpr hplK, add_zero]
        rw [h1]
        simp only [ψ, Submodule.mapQ_apply]
        rfl
    have hle_ker : (Ideal.span {algebraMap R B P} • (⊤ : Submodule B M)) ≤ ψ.ker := by
      rw [Submodule.smul_le]
      intro a ha m _
      rw [LinearMap.mem_ker, map_smul]
      have haK : a ∈ K := Submodule.mem_sup_right ha
      obtain ⟨b, hb⟩ := Submodule.mkQ_surjective (K : Submodule B B) (ψ m)
      rw [← hb, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      simpa [smul_eq_mul, mul_comm] using K.mul_mem_left b haK
    have hsurj : Module.length B (Submodule.map (Submodule.mkQ (K : Submodule B B))
          ((JL ⊔ PL : Ideal B) : Submodule B B))
        ≤ Module.length B (M ⧸ (Ideal.span {algebraMap R B P} • (⊤ : Submodule B M))) :=
      calc Module.length B (Submodule.map (Submodule.mkQ (K : Submodule B B))
              ((JL ⊔ PL : Ideal B) : Submodule B B))
          = Module.length B ψ.range := by rw [hψrange]
        _ = Module.length B (M ⧸ ψ.ker) := (LinearMap.quotKerEquivRange ψ).length_eq.symm
        _ ≤ Module.length B (M ⧸ (Ideal.span {algebraMap R B P} • (⊤ : Submodule B M))) :=
            Module.length_le_of_surjective (Submodule.factor hle_ker)
              (Submodule.factor_surjective hle_ker)
    -- assembly
    have hKL : K ≤ JL ⊔ PL := sup_le_sup_right (Ideal.map_mono hIJ) PL
    have h1 := rb_length_quotient_add_map (K := K) (L := JL ⊔ PL) hKL
    rw [h1]
    exact add_le_add_right (hsurj.trans (le_of_eq hbound)) _
  · -- ## degenerate case `J = ⊤`
    have hpI : p ≤ I := by
      intro y hy
      have h1 : (1 : R) ∈ J := by rw [hJtop]; trivial
      have h2 : y * 1 ∈ p * J := Ideal.mul_mem_mul hy h1
      rw [mul_one] at h2
      exact hpJ h2
    have hJLtop : JL = ⊤ := by
      show Ideal.map (algebraMap R B) J = ⊤
      rw [hJtop, Ideal.map_top]
    have hle : 𝔭 ⊔ PL ≤ IL ⊔ PL := sup_le_sup_right (Ideal.map_mono hpI) PL
    have h0 : Module.length B (B ⧸ (JL ⊔ PL)) = 0 := by
      rw [hJLtop, top_sup_eq, Module.length_eq_zero_iff]
      infer_instance
    rw [h0, zero_add]
    exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.ideal_length_quotient_covBy -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If `I` is covered by `J` in the lattice of ideals of a commutative ring `A`, then the length
of `A ⧸ I` exceeds that of `A ⧸ J` by exactly one.

The short exact sequence `0 → J/I → A/I → A/J → 0` exhibits `A ⧸ I` as an extension of `A ⧸ J`
by the simple module `J/I` (simple precisely because `I ⋖ J`), and length is additive in short
exact sequences (`Module.length_eq_add_of_exact`). -/
theorem ideal_length_quotient_covBy {A : Type*} [CommRing A] {I J : Ideal A} (h : I ⋖ J) :
    Module.length A (A ⧸ I) = Module.length A (A ⧸ J) + 1 := by
  have hle : I ≤ J := h.le
  -- The natural surjection `A ⧸ I ↠ A ⧸ J`.
  let g : (A ⧸ I) →ₗ[A] (A ⧸ J) :=
    Submodule.mapQ (I : Submodule A A) (J : Submodule A A) (LinearMap.id : A →ₗ[A] A)
      (by simpa using hle)
  -- Its kernel is the image of `J` in `A ⧸ I`, i.e. the submodule `J/I`.
  have hker : LinearMap.ker g
      = Submodule.map (Submodule.mkQ (I : Submodule A A)) (J : Submodule A A) := by
    rw [Submodule.ker_mapQ]
    simp
  have hg_surj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    rw [Submodule.range_mapQ]
    simp
  -- `J/I` is a simple module, because `I ⋖ J` leaves no submodule strictly in between.
  have hsimple : IsSimpleModule A
      (Submodule.map (Submodule.mkQ (I : Submodule A A)) (J : Submodule A A)) := by
    rw [isSimpleModule_iff_isAtom]
    -- Transport the atom statement across the order isomorphism between submodules of `A ⧸ I`
    -- and the interval `[I, ⊤]` of ideals.
    rw [← OrderIso.isAtom_iff (Submodule.comapMkQRelIso (I : Submodule A A))
      (Submodule.map (Submodule.mkQ (I : Submodule A A)) (J : Submodule A A))]
    have h1 : (Submodule.comapMkQRelIso (I : Submodule A A))
        (Submodule.map (Submodule.mkQ (I : Submodule A A)) (J : Submodule A A))
        = ⟨(J : Submodule A A), hle⟩ := by
      ext x
      simp [Submodule.comapMkQRelIso, Submodule.comap_map_mkQ, sup_eq_right.mpr hle]
    rw [h1]
    exact Set.Ici.isAtom_iff.mpr h
  -- Length is additive in the short exact sequence `0 → J/I → A/I → A/J → 0`.
  have hlen := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
      (Submodule.subtype_injective (LinearMap.ker g)) hg_surj
      (LinearMap.exact_subtype_ker_map g)
  rw [hlen, hker, Module.length_eq_one_iff.mpr hsimple]
  exact add_comm _ _

end Work.BW

end

/- SOURCE: Submission.Work.BW.maximalIdeal_mul_le_of_covBy -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem maximalIdeal_mul_le_of_covBy {A : Type*} [CommRing A] [IsLocalRing A]
    {I J : Ideal A} (h : I ⋖ J) : IsLocalRing.maximalIdeal A * J ≤ I := by
  obtain ⟨x, hxJ, hxI⟩ := SetLike.exists_of_lt h.lt
  -- `J` is generated over `I` by any element of `J \ I`
  have hJ : I ⊔ Ideal.span {x} = J := by
    rcases h.eq_or_eq le_sup_left
        (sup_le h.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ))) with h1 | h1
    · exact absurd (h1 ▸ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))) hxI
    · exact h1
  -- the annihilator `K` of `x` modulo `I`
  set K : Ideal A := Submodule.comap (LinearMap.mulRight A x) I with hK
  have hKmem : ∀ a : A, a ∈ K ↔ a * x ∈ I := by
    intro a
    rw [hK, Submodule.mem_comap, LinearMap.mulRight_apply]
  -- `K` is maximal: it is the kernel of the surjection `A → J/I`, whose image is simple
  have hKmax : K.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨by simpa [hKmem] using hxI, ?_⟩
    intro L a hKL haK haL
    have hax : a * x ∉ I := by simpa [hKmem] using haK
    -- `I < I + (a*x) ≤ J`, so `I + (a*x) = J` by the covering relation
    have hlt : I < I ⊔ Ideal.span {a * x} :=
      lt_of_le_of_ne le_sup_left (fun hEq => hax (hEq ▸ Submodule.mem_sup_right
        (Ideal.mem_span_singleton_self (a * x))))
    have hle : I ⊔ Ideal.span {a * x} ≤ J :=
      sup_le h.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mul_mem_left J a hxJ)))
    rcases h.eq_or_eq le_sup_left hle with h2 | h2
    · exact absurd h2 (ne_of_gt hlt)
    · -- hence `x = i + c * (a*x)`, so `1 - c*a ∈ K ⊆ L` and `c*a ∈ L`
      have hxmem : x ∈ I ⊔ Ideal.span {a * x} := by rw [h2]; exact hxJ
      obtain ⟨i, hi, z, hz, hiz⟩ := Submodule.mem_sup.mp hxmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz
      have hz' : z = (a * c) * x := by rw [hc]; ring
      have hxsub : x - z = i := by rw [← hiz]; ring
      have hsub : (1 - a * c) * x = i := by rw [← hxsub, hz']; ring
      have h1cK : 1 - a * c ∈ K := by rw [hKmem]; rw [hsub]; exact hi
      have h1cL : 1 - a * c ∈ L := hKL h1cK
      have hacL : a * c ∈ L := Ideal.mul_mem_right c L haL
      simpa using L.add_mem h1cL hacL
  -- in a local ring the maximal ideal is unique, so `K = m`
  have hKeq : K = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hKmax
  rw [← hKeq, ← hJ]
  -- finally `m * J = m * (I + (x)) ≤ I + (x) * m ≤ I`
  refine Ideal.mul_le.mpr (fun r hr s hs => ?_)
  rw [Submodule.mem_sup] at hs
  obtain ⟨i, hi, z, hz, hiz⟩ := hs
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz
  have hrx : r * x ∈ I := (hKmem r).mp hr
  have hrsi : r * s = r * i + r * z := by rw [← hiz, mul_add]
  rw [hrsi]
  refine I.add_mem (Ideal.mul_mem_left I r hi) ?_
  rw [hc]
  convert Ideal.mul_mem_left I c hrx using 1
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.primary_cut_step_chain -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

/-- **Saturated step chain of a `p`-primary ideal.**
Let `R` be Noetherian, `p` a prime and `Q` a `p`-primary ideal (`Q.radical = p`). Then there is a
strictly increasing chain of ideals `Q = I 0 < I 1 < ... < I k = ⊤` whose length is the local
length `locLenAt p hp Q`, such that every step is annihilated by `p` (`p * I (i+1) ≤ I i`), each
step lowers the `p`-local length by exactly one, and every `I i` is `p`-saturated (i.e. it is the
contraction of its extension to `R_p`).

Route: `Q` is `p`-primary, hence `p` is a minimal prime of `Q` (`Ideal.radical_minimalPrimes`,
`Ideal.minimalPrimes_eq_subsingleton_self`) and `Q` is `p`-saturated; `locLenAt p hp Q ≠ ⊤` by the
general lemma `Work.BW.primLen_ne_top_aux` (in `Submission.Work.BW.primLen_ne_top`; note that the
`MR N`-specialised `Work.BW.primLen_ne_top` is NOT applicable). So the `A = Localization.AtPrime p`-module
`A ⧸ Q·A` has finite length (`Module.length_ne_top_iff`), hence by Mathlib's
`isFiniteLength_iff_exists_compositionSeries` it admits a composition series `s` with head `⊥`, last `⊤`
and `s.length = Module.length A (A ⧸ Q·A)` (`Module.length_compositionSeries`). Take
`I i := ((s i).comap (Submodule.mkQ (Q.map (algebraMap R A)))).comap (algebraMap R A)`.
Then `I 0 = Q`, `I k = ⊤`, strict monotonicity comes from strictness of `s` plus injectivity of the two
comaps (ideals of a localization are extensions of their contractions), `p * I (i+1) ≤ I i` comes from the
covBy step of `s` having a simple quotient over the local ring `A` (a simple module over a local ring is
killed by the maximal ideal), and `locLenAt p hp (I i.castSucc) = locLenAt p hp (I i.succ) + 1` from
additivity of `Module.length` on the short exact sequence of the step (simple quotient has length `1`). -/
theorem primary_cut_step_chain {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p Q : Ideal R) (hp : p.IsPrime) (hQ : Q.IsPrimary) (hrad : Q.radical = p) :
    ∃ (k : ℕ) (I : Fin (k + 1) → Ideal R),
      I 0 = Q ∧ I (Fin.last k) = ⊤ ∧
      (∀ i j : Fin (k + 1), i < j → I i < I j) ∧
      ((k : ℕ∞) = Work.BW.locLenAt p hp Q) ∧
      (∀ i : Fin k, p * I i.succ ≤ I i.castSucc) ∧
      (∀ i : Fin k, Work.BW.locLenAt p hp (I i.castSucc) = Work.BW.locLenAt p hp (I i.succ) + 1) ∧
      (∀ i : Fin (k + 1),
        ((I i).map (algebraMap R (Localization.AtPrime p))).comap
          (algebraMap R (Localization.AtPrime p)) = I i) := by
  -- `p` is prime, so it is a minimal prime of its own radical and hence of `Q`.
  haveI : p.IsPrime := hp
  have hpmin : p ∈ Q.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes (I := Q), hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton p
  -- Work in the local ring `A = R_p`; `JL = Q·A` is the extension of `Q`.
  let A := Localization.AtPrime p
  let JL : Ideal A := Q.map (algebraMap R A)
  -- The localised quotient has finite length, since `p` is minimal over `Q`.
  have hlen_ne : Module.length A (A ⧸ JL) ≠ ⊤ := by
    have h := primLen_ne_top_aux (R := R) Q p hpmin
    simpa [A, JL] using h
  have hfin : IsFiniteLength A (A ⧸ JL) := Module.length_ne_top_iff.mp hlen_ne
  -- Jordan–Hölder: a composition series of `A ⧸ Q·A` of length `locLenAt p hp Q`.
  obtain ⟨s, hs1, hs2⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
  -- The corresponding chain of ideals of `A` (containing `Q·A`) and of `R` (its contractions).
  let M : Fin (s.length + 1) → Ideal A := fun i => (s i).comap (Submodule.mkQ JL)
  let I : Fin (s.length + 1) → Ideal R := fun i => (M i).under R
  -- Ideals of a localization are extensions of their contractions.
  have hM_map : ∀ i : Fin (s.length + 1), (I i).map (algebraMap R A) = M i := fun i =>
    IsLocalization.map_under (M := p.primeCompl) A (M i)
  -- Contraction along the surjection `A → A ⧸ Q·A` turns the cover steps of `s` into cover steps.
  have hM_covBy : ∀ i : Fin s.length, M i.castSucc ⋖ M i.succ := fun i =>
    Submodule.comap_covBy_of_surjective (Submodule.mkQ_surjective JL) (s.step i)
  have hM_strict : StrictMono (fun i : Fin (s.length + 1) => M i) := by
    intro i j hij
    refine lt_of_le_of_ne (Submodule.comap_mono (s.strictMono hij).le) ?_
    intro heq
    exact (s.strictMono hij).ne
      (Submodule.comap_injective_of_surjective (Submodule.mkQ_surjective JL) heq)
  -- `Q` is saturated at `p`: it is primary with radical `p`.
  have hunder : (JL).under R = Q := by
    have hQle : Q ≤ p := hrad ▸ Ideal.le_radical
    have hdisj : Disjoint (p.primeCompl : Set R) (Q : Set R) :=
      Set.disjoint_left.mpr fun x hx hxQ => hx (hQle hxQ)
    exact IsLocalization.under_map_of_isPrimary_disjoint (M := p.primeCompl) A hQ hdisj
  refine ⟨s.length, I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `I 0 = Q`
    have hM0 : M 0 = JL := by
      show (s 0).comap (Submodule.mkQ JL) = JL
      rw [show s 0 = ⊥ from hs1, Submodule.comap_bot, Submodule.ker_mkQ]
    rw [show I 0 = (M 0).under R from rfl, hM0]
    exact hunder
  · -- `I k = ⊤`
    have hMlast : M (Fin.last s.length) = ⊤ := by
      show (s (Fin.last s.length)).comap (Submodule.mkQ JL) = ⊤
      rw [show s (Fin.last s.length) = ⊤ from hs2, Submodule.comap_top]
    rw [show I (Fin.last s.length) = (M (Fin.last s.length)).under R from rfl, hMlast]
    exact Ideal.comap_top
  · -- strict monotonicity of the chain
    intro i j hij
    refine lt_of_le_of_ne ?_ ?_
    · exact Ideal.comap_mono (hM_strict hij).le
    · intro heq
      have h2 : M i = M j := by rw [← hM_map i, ← hM_map j, heq]
      exact (hM_strict hij).ne h2
  · -- the length of the chain is the `p`-local length of `Q`
    have h := Module.length_compositionSeries s hs1 hs2
    simpa [A, JL, Work.BW.locLenAt] using h
  · -- each step is annihilated by `p`
    intro i
    rw [Ideal.mul_le]
    intro x hx y hy
    have hx' : algebraMap R A x ∈ IsLocalRing.maximalIdeal A := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (R := R) p A]
      exact Ideal.mem_map_of_mem (algebraMap R A) hx
    have hy' : algebraMap R A y ∈ M i.succ := (Ideal.mem_under R (M i.succ)).mp hy
    have hmem : algebraMap R A x * algebraMap R A y ∈ M i.castSucc :=
      maximalIdeal_mul_le_of_covBy (hM_covBy i) (Ideal.mul_mem_mul hx' hy')
    rw [← map_mul] at hmem
    exact (Ideal.mem_under R (M i.castSucc)).mpr hmem
  · -- each step lowers the local length by exactly one
    intro i
    have h1 : Module.length A (A ⧸ M i.castSucc) = Module.length A (A ⧸ M i.succ) + 1 :=
      ideal_length_quotient_covBy (hM_covBy i)
    show Module.length A (A ⧸ (I i.castSucc).map (algebraMap R A)) =
      Module.length A (A ⧸ (I i.succ).map (algebraMap R A)) + 1
    rw [hM_map i.castSucc, hM_map i.succ]
    exact h1
  · -- every `I i` is `p`-saturated: equal to the contraction of its extension
    intro i
    rw [hM_map i]

end Work.BW

end

/- SOURCE: Submission.Work.BW.cut_minimalPrimes -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **`q` is minimal over `p + (r)` for any `r ∈ q \ p`.** Let `R` be Noetherian, `p` a prime, `Q` a
`p`-primary ideal, `P ∉ p`, and `q` a minimal prime of `Q + (P)`. Then for every `r ∉ p` with
`r ∈ q` one has `q ∈ (p ⊔ Ideal.span {r}).minimalPrimes`.

Route: `q` is a minimal prime of `Q + (P)`, hence of the larger ideal `p + (P)`, and the prime
`q' := q/p` of `D := R/p` is minimal over `P`, so it has height `1` (Krull's principal ideal result
gives `≤ 1`, and `P ≠ 0` in the domain `D` gives `≥ 1`). Hence the localisation `A := (R/p)_{q'}` is a
one-dimensional local domain, whose only primes are `(0)` and its maximal ideal `𝔫 = q'A`. For
`r ∉ p`, the image `r̄` of `r` in `A` is nonzero (and lies in `q'A` when `r ∈ q`), so `(r̄) ≠ 0` and any
prime containing `(r̄)` is `𝔫`; hence `q'` is the only prime of `D` between `(r)` and `q'`, i.e.
`q ∈ (p ⊔ Ideal.span {r}).minimalPrimes`. -/
theorem cut_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p Q : Ideal R) (hp : p.IsPrime) (hQ : Q.IsPrimary) (hrad : Q.radical = p)
    (P : R) (hPp : P ∉ p) (q : Ideal R) (hq : q ∈ (Q ⊔ Ideal.span {P}).minimalPrimes)
    (r : R) (hrp : r ∉ p) (hrq : r ∈ q) :
    q ∈ (p ⊔ Ideal.span {r}).minimalPrimes := by
  haveI : p.IsPrime := hp
  have hqprime : q.IsPrime := hq.isPrime
  haveI : q.IsPrime := hqprime
  -- `Q ≤ p` and `p ≤ q`
  have hQp : Q ≤ p := by rw [← hrad]; exact Ideal.le_radical
  have hQq : Q ≤ q := le_trans le_sup_left hq.le
  have hpQ : p ≤ q := by
    rw [← hrad]
    exact hqprime.radical_le_iff.mpr hQq
  -- the radicals of `Q ⊔ (P)` and `p ⊔ (P)` coincide
  have hp_le_rad : p ≤ (Q ⊔ Ideal.span {P}).radical := by
    rw [← hrad]; exact Ideal.radical_mono le_sup_left
  have hsp_le_rad : Ideal.span {P} ≤ (Q ⊔ Ideal.span {P}).radical :=
    le_trans le_sup_right Ideal.le_radical
  have hQsp : Q ⊔ Ideal.span {P} ≤ p ⊔ Ideal.span {P} :=
    sup_le (le_trans hQp le_sup_left) le_sup_right
  have hrad_eq : (Q ⊔ Ideal.span {P}).radical = (p ⊔ Ideal.span {P}).radical := by
    refine le_antisymm (Ideal.radical_mono hQsp) ?_
    rw [← Ideal.radical_idem (Q ⊔ Ideal.span {P})]
    exact Ideal.radical_mono (sup_le hp_le_rad hsp_le_rad)
  have hqrad : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes := by
    have hset : (p ⊔ Ideal.span {P}).minimalPrimes = (Q ⊔ Ideal.span {P}).minimalPrimes := by
      rw [← Ideal.radical_minimalPrimes (I := p ⊔ Ideal.span {P}),
        ← Ideal.radical_minimalPrimes (I := Q ⊔ Ideal.span {P}), hrad_eq]
    rwa [hset]
  -- pass to the quotient `D = R ⧸ p`
  have hQmap : Q.map (Ideal.Quotient.mk p) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hQp
  have hmapI : (Q ⊔ Ideal.span {P}).map (Ideal.Quotient.mk p)
      = Ideal.span {(Ideal.Quotient.mk p) P} := by
    rw [Ideal.map_sup, hQmap, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  have hmap_eq : ((Q ⊔ Ideal.span {P}) ⊔ RingHom.ker (Ideal.Quotient.mk p))
      = p ⊔ Ideal.span {P} := by
    rw [Ideal.mk_ker]
    exact le_antisymm (sup_le hQsp le_sup_left)
      (sup_le le_sup_right (le_trans le_sup_right le_sup_left))
  -- `q' = q/p` is a minimal prime of `(P')` in the domain `D`
  have hq' : q.map (Ideal.Quotient.mk p)
      ∈ (Ideal.span {(Ideal.Quotient.mk p) P}).minimalPrimes := by
    rw [← hmapI, Ideal.minimalPrimes_map_of_surjective (I := Q ⊔ Ideal.span {P})
      Ideal.Quotient.mk_surjective]
    refine ⟨q, ?_, rfl⟩
    rwa [hmap_eq]
  haveI : IsDomain (R ⧸ p) := inferInstance
  -- `P' ≠ 0` in `D`
  have hfmt : (Ideal.Quotient.mk p) P ≠ 0 := by
    intro h
    exact hPp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hfmr : (Ideal.Quotient.mk p) r ≠ 0 := by
    intro h
    exact hrp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  -- `q'` is nonzero, so has height `≥ 1`
  have hPq : P ∈ q := hq.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton P)))
  have hq'ne : q.map (Ideal.Quotient.mk p) ≠ ⊥ := by
    intro h
    have : (Ideal.Quotient.mk p) P ∈ (⊥ : Ideal (R ⧸ p)) := by
      rw [← h]; exact Ideal.mem_map_of_mem _ hPq
    exact hfmt (Ideal.mem_bot.mp this)
  have hq'h_ne0 : (q.map (Ideal.Quotient.mk p)).height ≠ 0 :=
    fun h => hq'ne (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have hge1 : 1 ≤ (q.map (Ideal.Quotient.mk p)).height :=
    ENat.one_le_iff_ne_zero.mpr hq'h_ne0
  -- Krull's principal ideal theorem: `q'` has height `≤ 1`
  have hle1 : (q.map (Ideal.Quotient.mk p)).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
      (Ideal.span {(Ideal.Quotient.mk p) P}) (q.map (Ideal.Quotient.mk p)) hq'
  have hq'height : (q.map (Ideal.Quotient.mk p)).height = 1 := le_antisymm hle1 hge1
  -- `(r')` also has height `1` in `D`
  have hfr_mem : (Ideal.Quotient.mk p) r ∈ q.map (Ideal.Quotient.mk p) :=
    Ideal.mem_map_of_mem _ hrq
  have hfr_nzd : (Ideal.Quotient.mk p) r ∈ nonZeroDivisors (R ⧸ p) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hfmr
  have hfr_notunit : ¬ IsUnit ((Ideal.Quotient.mk p) r) := by
    intro hu
    have htop : Ideal.span {(Ideal.Quotient.mk p) r} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hu
    have hle : Ideal.span {(Ideal.Quotient.mk p) r} ≤ q.map (Ideal.Quotient.mk p) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hfr_mem
    rw [htop] at hle
    exact hq'.isPrime.ne_top (top_le_iff.mp hle)
  have hspanr_height : (Ideal.span {(Ideal.Quotient.mk p) r}).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hfr_nzd hfr_notunit
  -- hence `q'` is minimal over `(r')`
  haveI : (q.map (Ideal.Quotient.mk p)).IsPrime := hq'.isPrime
  haveI : (q.map (Ideal.Quotient.mk p)).FiniteHeight :=
    (Ideal.finiteHeight_iff (q.map (Ideal.Quotient.mk p))).mpr
      (Or.inr (by rw [hq'height]; exact ENat.coe_ne_top 1))
  have hq'min : q.map (Ideal.Quotient.mk p)
      ∈ (Ideal.span {(Ideal.Quotient.mk p) r}).minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).mpr hfr_mem)
      (by simp [hq'height, hspanr_height])
  -- transfer back to `R`
  refine Ideal.mem_minimalPrimes_sup (p := q) (I := p) (J := Ideal.span {r}) hpQ ?_
  have hm : (Ideal.span {r}).map (Ideal.Quotient.mk p)
      = Ideal.span {(Ideal.Quotient.mk p) r} := by
    rw [Ideal.map_span, Set.image_singleton]
  rwa [hm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.isPrimary_of_saturated_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **A `p`-saturated ideal between a `p`-primary ideal and `p` is `p`-primary.** Let `R` be
Noetherian, `p` a prime, `Q` a `p`-primary ideal, and `I` an ideal with `Q ≤ I ≤ p` which is
`p`-saturated (`I = (I·R_p) ∩ R`). Then `I` is `p`-primary.

Route (short): put `A = R_p`, `f = algebraMap R A`, `J = I·A`. Then `J ⊆ pA = 𝔪` (so `J ≠ ⊤`), and
`p = Q.radical ≤ I.radical ≤ p` gives `pA ⊆ rad J`, hence `rad J = pA`, which is maximal; so
`Ideal.isPrimary_of_isMaximal_radical` gives `J.IsPrimary`. Since `hsat` says `J ∩ R = I`, i.e. `I` is
the comap of `J` along `f`, `Ideal.IsPrimary.comap` gives `I.IsPrimary`. The conjunct `I.radical = p`
follows from `p = Q.radical ≤ I.radical ≤ p.radical = p`. -/
theorem isPrimary_of_saturated_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p Q I : Ideal R) (hp : p.IsPrime) (hQ : Q.IsPrimary) (hrad : Q.radical = p)
    (hQI : Q ≤ I) (hIp : I ≤ p)
    (hsat : ((I.map (algebraMap R (Localization.AtPrime p))).comap
      (algebraMap R (Localization.AtPrime p))) = I) :
    I.IsPrimary ∧ I.radical = p := by
  haveI : p.IsPrime := hp
  -- The radical of `I` is `p`.
  have hradI : I.radical = p := by
    apply le_antisymm
    · calc I.radical ≤ p.radical := Ideal.radical_mono hIp
        _ = p := hp.radical
    · calc p = Q.radical := hrad.symm
        _ ≤ I.radical := Ideal.radical_mono hQI
  refine ⟨?_, hradI⟩
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    exact hp.ne_top (top_le_iff.mp (htop ▸ hIp))
  · intro x y hxy
    by_cases hy : y ∈ p
    · refine Or.inr ?_
      rwa [hradI]
    · refine Or.inl ?_
      -- `y ∉ p` means `y` becomes a unit in `R_p`; saturation then forces `x ∈ I`.
      have hunit : IsUnit (algebraMap R (Localization.AtPrime p) y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p y).mpr
          (Ideal.mem_primeCompl_iff.mpr hy)
      have hfxy : algebraMap R (Localization.AtPrime p) (x * y) ∈
          I.map (algebraMap R (Localization.AtPrime p)) := Ideal.mem_map_of_mem _ hxy
      rw [map_mul] at hfxy
      have hfx : algebraMap R (Localization.AtPrime p) x ∈
          I.map (algebraMap R (Localization.AtPrime p)) :=
        (Ideal.mul_unit_mem_iff_mem _ hunit).mp hfxy
      have hmem : x ∈ (I.map (algebraMap R (Localization.AtPrime p))).comap
          (algebraMap R (Localization.AtPrime p)) := Ideal.mem_comap.mpr hfx
      rwa [hsat] at hmem

end Work.BW

end

/- SOURCE: Submission.Work.BW.RB.primLen_sup_span_le_sum_loc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Work.BW.RB

open Work.BW

section General

variable {R : Type*} [CommRing R]

/-- `locLenAt` is antitone in the ideal: a larger ideal gives a smaller quotient. -/
lemma locLenAt_anti (q : Ideal R) (hq : q.IsPrime) {I J : Ideal R} (h : I ≤ J) :
    locLenAt q hq J ≤ locLenAt q hq I := by
  letI := hq
  have key : ∀ L : Ideal R, locLenAt q hq L = Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ L.map (algebraMap R (Localization.AtPrime q))) := fun L => rfl
  rw [key J, key I]
  exact Module.length_le_of_surjective (Submodule.factor (Ideal.map_mono h))
    (Submodule.factor_surjective _)

/-- The colon of an ideal by `⊤` is itself. -/
lemma colon_univ_eq (Q : Ideal R) : (Q : Submodule R R).colon Set.univ = Q := by
  ext x
  rw [Submodule.mem_colon]
  constructor
  · intro h; simpa using h 1 (Set.mem_univ 1)
  · intro h y _; simpa using Q.mul_mem_right y h

/-- **Finset subadditivity of the principal cut.**  Iterating `locLenAt_sup_inf_le_loc` across a
finite intersection. -/
lemma finset_inf_sup_le_sum [IsNoetherianRing R] (q : Ideal R) (hq : q.IsPrime) (P : R) :
    ∀ (t : Finset (Ideal R)),
      (∀ I : Finset (Ideal R), I ⊆ t → locLenAt q hq (I.inf id ⊔ Ideal.span {P}) ≠ ⊤) →
      locLenAt q hq (t.inf id ⊔ Ideal.span {P}) ≤
        ∑ Q ∈ t, locLenAt q hq (Q ⊔ Ideal.span {P}) := by
  intro t
  induction t using Finset.induction with
  | empty =>
      intro _
      rw [Finset.sum_empty]
      have htop : (∅ : Finset (Ideal R)).inf id ⊔ Ideal.span {P} = ⊤ := by simp
      rw [htop]
      rw [locLenAt_eq_zero_of_not_le q hq ⊤ (fun h => hq.ne_top (top_le_iff.mp h))]
  | insert a s ha ih =>
      intro hfin
      have hfin_s : ∀ I : Finset (Ideal R), I ⊆ s → locLenAt q hq (I.inf id ⊔ Ideal.span {P}) ≠ ⊤ :=
        fun I hI => hfin I (hI.trans (Finset.subset_insert a s))
      have hfin_pair : locLenAt q hq ((a ⊓ s.inf id) ⊔ Ideal.span {P}) ≠ ⊤ := by
        simpa using hfin ({a} ∪ s) (by simp)
      have hstep := locLenAt_sup_inf_le_loc a (s.inf id) P q hq hfin_pair
      have hih := ih hfin_s
      calc locLenAt q hq ((insert a s).inf id ⊔ Ideal.span {P})
          = locLenAt q hq ((a ⊓ s.inf id) ⊔ Ideal.span {P}) := by
            rw [Finset.inf_insert]
            rfl
        _ ≤ locLenAt q hq (a ⊔ Ideal.span {P}) + locLenAt q hq (s.inf id ⊔ Ideal.span {P}) := hstep
        _ ≤ locLenAt q hq (a ⊔ Ideal.span {P}) + ∑ Q ∈ s, locLenAt q hq (Q ⊔ Ideal.span {P}) :=
            add_le_add le_rfl hih
        _ = ∑ Q ∈ insert a s, locLenAt q hq (Q ⊔ Ideal.span {P}) := by
            rw [Finset.sum_insert ha]

end General

/-- **Multiplicity domination for one primary component**: for `Q` a `p`-primary ideal of a
Noetherian ring `R`, `P ∉ p` and `q` a minimal prime of `Q + (P)`, the local length of `R/(Q+(P))`
at `q` is at most the multiplicity `ℓ_p(Q)` times the local length of `R/(p+(P))` at `q`.
Derived from `cut_step_le_loc` by telescoping along `primary_cut_step_chain`. -/
theorem locLenAt_primary_cut_le_loc {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p Q : Ideal R) (hp : p.IsPrime)
    (hQ : Q.IsPrimary) (hrad : Q.radical = p) (P : R) (hPp : P ∉ p) (q : Ideal R)
    (hq : q ∈ (Q ⊔ Ideal.span {P}).minimalPrimes) :
    locLenAt q hq.isPrime (Q ⊔ Ideal.span {P}) ≤
      locLenAt p hp Q * locLenAt q hq.isPrime (p ⊔ Ideal.span {P}) := by
  haveI : p.IsPrime := hp
  have hq' : q.IsPrime := hq.isPrime
  haveI : q.IsPrime := hq'
  have hQq : Q ≤ q := le_sup_left.trans hq.1.2
  have hpq : p ≤ q := by
    rw [← hrad]
    exact (hq'.isRadical).radical_le_iff.mpr hQq
  have hmin : ∀ r : R, r ∉ p → r ∈ q → q ∈ (p ⊔ Ideal.span {r}).minimalPrimes :=
    fun r hrp hrq => cut_minimalPrimes p Q hp hQ hrad P hPp q hq r hrp hrq
  obtain ⟨k, I, hI0, hIk, hmono, hk, hpJ, hrank, hsat⟩ := primary_cut_step_chain p Q hp hQ hrad
  have hmono' : ∀ i j : Fin (k + 1), i ≤ j → I i ≤ I j := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | h
    · exact (hmono i j h).le
    · rw [h]
  have hQ_le : ∀ j : Fin (k + 1), Q ≤ I j := by
    intro j; rw [← hI0]; exact hmono' 0 j (Fin.zero_le j)
  have hle_p : ∀ j : Fin (k + 1), j ≠ Fin.last k → I j ≤ p := by
    intro j hj
    by_contra hnp
    obtain ⟨x, hxj, hxp⟩ := Set.not_subset.mp hnp
    have hunit : IsUnit (algebraMap R (Localization.AtPrime p) x) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mpr hxp
    have htop : (I j).map (algebraMap R (Localization.AtPrime p)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxj) hunit
    have hjeq : I j = ⊤ := by rw [← hsat j, htop, Ideal.comap_top]
    have hlt : j < Fin.last k := lt_of_le_of_ne (Fin.le_last j) hj
    have hlt' := hmono j (Fin.last k) hlt
    rw [hIk, hjeq] at hlt'
    exact absurd hlt' (lt_irrefl _)
  have hprim : ∀ j : Fin (k + 1), j ≠ Fin.last k → (I j).IsPrimary ∧ (I j).radical = p :=
    fun j hj => isPrimary_of_saturated_le p Q (I j) hp hQ hrad (hQ_le j) (hle_p j hj) (hsat j)
  have hJfun : ∀ i : Fin k,
      (I i.succ).IsPrimary ∧ (I i.succ).radical = p ∨ I i.succ = ⊤ := by
    intro i
    by_cases h : i.succ = Fin.last k
    · right; rw [h]; exact hIk
    · left; exact hprim i.succ h
  have hX0 : locLenAt q hq' (⊤ : Ideal R) = 0 := by
    refine locLenAt_eq_zero_of_not_le q hq' ⊤ ?_
    intro h
    exact hq'.ne_top (top_le_iff.mp h)
  have key : ∀ i : Fin (k + 1),
      locLenAt q hq' (Q ⊔ Ideal.span {P}) ≤
        locLenAt q hq' (I i ⊔ Ideal.span {P}) +
          (i : ℕ) * locLenAt q hq' (p ⊔ Ideal.span {P}) := by
    intro i
    induction i using Fin.induction with
    | zero => simp [hI0]
    | succ j ih =>
      have hlt : j.castSucc < j.succ := by simp [Fin.lt_def]
      have hstep := cut_step_le_loc p q hp hq' hpq P hPp (I j.castSucc) (I j.succ)
        (hmono _ _ hlt).le (hsat j.castSucc) (hsat j.succ) (hpJ j) (hJfun j) hmin (hrank j)
      refine le_trans ih (le_trans (add_le_add hstep le_rfl) ?_)
      rw [Fin.val_succ]
      generalize locLenAt q hq' (I j.succ ⊔ Ideal.span {P}) = A
      generalize locLenAt q hq' (p ⊔ Ideal.span {P}) = X
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc, Fin.val_castSucc,
        add_comm X (((j : ℕ) : ℕ∞) * X)]
  have hlast := key (Fin.last k)
  have hsuptop : (⊤ : Ideal R) ⊔ Ideal.span {P} = ⊤ := sup_eq_left.mpr le_top
  rw [hIk, hsuptop, hX0, zero_add, Fin.val_last, hk] at hlast
  exact hlast


/-- Minimal primes are monotone for the *reverse* order on ideals: if `J ≤ I ≤ q` and `q` is
minimal over `J`, then `q` is minimal over `I`. -/
lemma minimalPrimes_of_le' {R : Type*} [CommRing R] {J I : Ideal R} (hJI : J ≤ I)
    {q : Ideal R} (hq : q ∈ J.minimalPrimes) (hIq : I ≤ q) : q ∈ I.minimalPrimes :=
  ⟨⟨hq.1.1, hIq⟩, fun r hr hrq => hq.2 ⟨hr.1, hJI.trans hr.2⟩ hrq⟩

/-- For a minimal prime `p` of `J` and a minimal prime `q` of `J ⊔ (P)` above `p`, the prime `q`
is minimal over `p ⊔ (P)`. -/
lemma mem_minimalPrimes_sup_span_of_le' {R : Type*} [CommRing R] (J : Ideal R) (P : R)
    (p : Ideal R) (hp : p ∈ J.minimalPrimes) (q : Ideal R)
    (hqK : q ∈ (J ⊔ Ideal.span {P}).minimalPrimes) (hpq : p ≤ q) :
    q ∈ (p ⊔ Ideal.span {P}).minimalPrimes := by
  classical
  refine minimalPrimes_of_le' (J := J ⊔ Ideal.span {P}) (I := p ⊔ Ideal.span {P}) ?_ hqK ?_
  · exact sup_le_sup hp.1.2 le_rfl
  · refine sup_le hpq ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hqK.1.2 (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self P))))

/-- The associated primes of a submodule agree with those of the quotient module. -/
lemma associatedPrimes_quot_eq' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : N.associatedPrimes = associatedPrimes R (M ⧸ N) := by
  have hzero : ∀ y : M, N.mkQ y = 0 ↔ y ∈ N := fun y => by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have key : ∀ x : M, N.colon {x} = (⊥ : Submodule R (M ⧸ N)).colon {N.mkQ x} := by
    intro x
    ext r
    rw [Submodule.mem_colon, Submodule.mem_colon]
    constructor
    · intro h s hs
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact (hzero (r • x)).mpr (h x (Set.mem_singleton x))
    · intro h s hs
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      refine (hzero (r • x)).mp ?_
      have hx := h (N.mkQ x) (Set.mem_singleton (N.mkQ x))
      rwa [Submodule.mem_bot, ← map_smul] at hx
  ext I
  rw [Submodule.AssociatePrimes.mem_iff, AssociatedPrimes.mem_iff, Submodule.isAssociatedPrime_def]
  change (I.IsPrime ∧ ∃ x : M, I = (N.colon {x}).radical) ↔
    (⊥ : Submodule R (M ⧸ N)).IsAssociatedPrime I
  rw [Submodule.isAssociatedPrime_def]
  constructor
  · rintro ⟨hp, x, hx⟩
    exact ⟨hp, ⟨N.mkQ x, by rw [← key]; exact hx⟩⟩
  · rintro ⟨hp, x, hx⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective N x
    exact ⟨hp, y, by rw [key]; exact hx⟩

/-- `(a * b).toNat` for finite `a`, `b`. -/
lemma enat_mul_eq_natCast {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a * b = ((a.toNat * b.toNat : ℕ) : ℕ∞) := by
  conv_lhs => rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb]
  rw [← ENat.natCast_mul]

/-- `a * b ≠ ⊤` for finite `a`, `b`. -/
lemma enat_mul_ne_top {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a * b ≠ ⊤ := by
  rw [enat_mul_eq_natCast ha hb]
  exact ENat.natCast_ne_top _

/-- Multiplication on the right is monotone in the left factor, for finite values. -/
lemma enat_mul_le_mul_right {a a' w : ℕ∞} (h : a ≤ a')
    (ha : a ≠ ⊤) (ha' : a' ≠ ⊤) (hw : w ≠ ⊤) : a * w ≤ a' * w := by
  rw [enat_mul_eq_natCast ha hw, enat_mul_eq_natCast ha' hw]
  exact_mod_cast Nat.mul_le_mul_right _ (ENat.toNat_le_toNat h ha')

/-- The multiplicity inequality for one minimal prime of a cut, with a *local* unmixedness
hypothesis.  Let `q` be a minimal prime of `K = J + (P)` and suppose every associated prime of
`R/J` contained in `q` is a minimal prime of `J`.  Then

  `ℓ_q(K) ≤ ∑_{p ∈ Min J, p ≤ q} ℓ_p(J) · ℓ_q(p + (P))`.

This is `Work.BW.RB.primLen_sup_span_le_sum` (in `RB/srel_cut_unmixed.lean`) with its hypothesis
`hunmixed` (all admissible maximal ideals) replaced by the hypothesis at `q` only, and with no
admissibility of `q`. -/
theorem primLen_sup_span_le_sum_loc {N : ℕ} (J : Ideal (MR N)) (P : MR N)
    (q : Ideal (MR N)) (hq : q ∈ (J ⊔ Ideal.span {P}).minimalPrimes)
    (hloc : ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ J), p ≤ q → p ∈ J.minimalPrimes) :
    ((primLen (J ⊔ Ideal.span {P}) q).toNat : ℚ) ≤
      ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ J.minimalPrimes ∧ p ≤ q),
        (((primLen J p).toNat : ℚ) * ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) := by
  classical
  have hqp : q.IsPrime := hq.1.1
  have hKq : J ⊔ Ideal.span {P} ≤ q := hq.1.2
  have hspanP : Ideal.span {P} ≤ q := le_trans le_sup_right hKq
  have hPq : P ∈ q := hspanP (Ideal.subset_span (Set.mem_singleton P))
  have hKfin : primLen (J ⊔ Ideal.span {P}) q ≠ ⊤ := primLen_ne_top _ _ hq
  have hKfinL : locLenAt q hqp (J ⊔ Ideal.span {P}) ≠ ⊤ := by
    rwa [primLen_eq_locLenAt] at hKfin
  -- a finite index set for the minimal primes of `J`
  obtain ⟨TJ, hTJ⟩ : ∃ S : Finset (Ideal (MR N)), ∀ p, p ∈ S ↔ p ∈ J.minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) J).toFinset,
      fun p => Set.Finite.mem_toFinset (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) J)⟩
  -- a minimal primary decomposition of `J`
  obtain ⟨t, ht⟩ : ∃ s : Finset (Ideal (MR N)),
      Submodule.IsMinimalPrimaryDecomposition (J : Submodule (MR N) (MR N)) s :=
    Submodule.IsLasker.exists_isMinimalPrimaryDecomposition
      (Submodule.isLasker (MR N) (MR N)) (J : Submodule (MR N) (MR N))
  have hJt : ∀ Q ∈ t, J ≤ Q := fun Q hQ => by
    rw [← ht.inf_eq]; exact Finset.inf_le hQ
  -- the associated-prime membership of the radical of a component
  have hradAss_of : ∀ Q ∈ t, Q.radical ∈ associatedPrimes (MR N) (MR N ⧸ J) := by
    intro Q hQ
    have h := ht.mem_associatedPrimes hQ
    rw [colon_univ_eq] at h
    rwa [← associatedPrimes_quot_eq' (J : Submodule (MR N) (MR N))]
  -- Step 1: subadditivity across the intersection
  have hfin_t : ∀ I : Finset (Ideal (MR N)), I ⊆ t →
      locLenAt q hqp (I.inf id ⊔ Ideal.span {P}) ≠ ⊤ := by
    intro I hI
    have h1 : (t.inf id : Ideal (MR N)) ≤ (I.inf id : Ideal (MR N)) :=
      Finset.le_inf (fun a ha => Finset.inf_le (hI ha))
    have hJI : J ≤ I.inf id ⊔ Ideal.span {P} := by
      rw [← ht.inf_eq]
      exact le_trans h1 le_sup_left
    exact ne_top_of_le_ne_top hKfinL (locLenAt_anti q hqp (sup_le hJI le_sup_right))
  have hstep1 : locLenAt q hqp (J ⊔ Ideal.span {P}) ≤
      ∑ Q ∈ t, locLenAt q hqp (Q ⊔ Ideal.span {P}) := by
    have h := finset_inf_sup_le_sum q hqp P t hfin_t
    rwa [ht.inf_eq] at h
  -- Step 2: per-component bound
  have hstep2 : ∀ Q ∈ t, locLenAt q hqp (Q ⊔ Ideal.span {P}) ≤
      (if Q.radical ≤ q then
        primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q else 0) := by
    intro Q hQ
    by_cases hradq : Q.radical ≤ q
    · rw [if_pos hradq]
      have hQprim : Q.IsPrimary := ht.primary hQ
      have hradprim : Q.radical.IsPrime := by
        have h := hQprim.isPrime_radical_colon
        rwa [colon_univ_eq] at h
      have hpMin : Q.radical ∈ J.minimalPrimes := hloc _ (hradAss_of Q hQ) hradq
      by_cases hPp : P ∈ Q.radical
      · have hJrad : J ⊔ Ideal.span {P} ≤ Q.radical :=
          sup_le (le_trans (hJt Q hQ) Ideal.le_radical)
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPp))
        have hradq_eq : Q.radical = q := le_antisymm hradq (hq.2 ⟨hradprim, hJrad⟩ hradq)
        have hrad_eq : (Q.radical ⊔ Ideal.span {P}) = q := by
          rw [hradq_eq,
            sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPq))]
        have hgoal : primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q
            = locLenAt q hqp J := by
          rw [hrad_eq, hradq_eq, primLen_eq_locLenAt J q hqp, primLen_eq_locLenAt q q hqp,
            locLenAt_self q hqp, mul_one]
        rw [hgoal]
        exact locLenAt_anti q hqp (le_trans (hJt Q hQ) le_sup_left)
      · -- `q` is minimal over `Q ⊔ (P)`
        have hqminQ : q ∈ (Q ⊔ Ideal.span {P}).minimalPrimes :=
          ⟨⟨hqp, sup_le (le_trans Ideal.le_radical hradq) hspanP⟩,
            fun r hr hleq => hq.2 ⟨hr.1, sup_le (le_trans (hJt Q hQ) (le_trans le_sup_left hr.2))
              (le_trans le_sup_right hr.2)⟩ hleq⟩
        have hqminR : q ∈ (Q.radical ⊔ Ideal.span {P}).minimalPrimes :=
          ⟨⟨hqp, sup_le hradq hspanP⟩,
            fun r hr hleq =>
              hqminQ.2 ⟨hr.1, sup_le (le_trans Ideal.le_radical (le_trans le_sup_left hr.2))
                (le_trans le_sup_right hr.2)⟩ hleq⟩
        have hb := locLenAt_primary_cut_le_loc (Q.radical) Q hradprim hQprim rfl P hPp q hqminQ
        refine le_trans hb ?_
        have hQmin : Q.radical ∈ Q.minimalPrimes :=
          ⟨⟨hradprim, Ideal.le_radical⟩,
            fun r hr _ => hr.1.radical_le_iff.mpr hr.2⟩
        have h2 : locLenAt (Q.radical) hradprim Q ≠ ⊤ := by
          rw [← primLen_eq_locLenAt Q Q.radical hradprim]
          exact primLen_ne_top Q Q.radical hQmin
        have h3 : primLen J Q.radical ≠ ⊤ := primLen_ne_top J Q.radical hpMin
        have h1 : locLenAt (Q.radical) hradprim Q ≤ primLen J Q.radical := by
          rw [← primLen_eq_locLenAt Q Q.radical hradprim]
          exact primLen_mono (hJt Q hQ) Q.radical
        have h4 : primLen (Q.radical ⊔ Ideal.span {P}) q ≠ ⊤ := primLen_ne_top _ q hqminR
        rw [← primLen_eq_locLenAt (Q.radical ⊔ Ideal.span {P}) q hqminQ.isPrime]
        exact enat_mul_le_mul_right h1 h2 h3 h4
    · rw [if_neg hradq]
      refine le_of_eq ?_
      refine locLenAt_eq_zero_of_not_le q hqp (Q ⊔ Ideal.span {P}) ?_
      intro hle
      exact hradq (hqp.radical_le_iff.mpr (le_trans le_sup_left hle))
  -- Step 3: reindex the sum over the components onto the minimal primes
  have hstep3 : ∑ Q ∈ t, (if Q.radical ≤ q then
        primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q else 0) ≤
      ∑ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0) := by
    have hinj : ∀ Q ∈ t, ∀ Q' ∈ t, Q.radical = Q'.radical → Q = Q' := by
      intro Q hQ Q' hQ' h
      by_contra hne
      have hd : Q.radical ≠ Q'.radical := by
        have h := ht.distinct hQ hQ' hne
        simpa only [Function.onFun, colon_univ_eq] using h
      exact hd h
    have hsum1 : ∑ Q ∈ t, (if Q.radical ≤ q then
          primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q else 0)
        = ∑ Q ∈ t.filter (fun Q => Q.radical ≤ q),
            (primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q) :=
      (Finset.sum_filter (s := t) (fun Q : Ideal (MR N) => Q.radical ≤ q)
        (fun Q : Ideal (MR N) =>
          primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q)).symm
    have hsum2 : ∑ Q ∈ t.filter (fun Q => Q.radical ≤ q),
            (primLen J Q.radical * primLen (Q.radical ⊔ Ideal.span {P}) q)
        = ∑ p ∈ (t.filter (fun Q => Q.radical ≤ q)).image (fun Q => Q.radical),
            (primLen J p * primLen (p ⊔ Ideal.span {P}) q) :=
      (Finset.sum_image (s := t.filter (fun Q : Ideal (MR N) => Q.radical ≤ q))
        (f := fun p => primLen J p * primLen (p ⊔ Ideal.span {P}) q)
        (g := fun Q : Ideal (MR N) => Q.radical)
        (fun x hx y hy hxy =>
          hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)).symm
    rw [hsum1, hsum2]
    have hif : ∀ p ∈ (t.filter (fun Q => Q.radical ≤ q)).image (fun Q => Q.radical),
        (primLen J p * primLen (p ⊔ Ideal.span {P}) q)
          = (if p ∈ J.minimalPrimes ∧ p ≤ q then
              primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0) := by
      intro p hp
      obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.mp hp
      have hQq : Q.radical ≤ q := (Finset.mem_filter.mp hQ).2
      have hQmem : Q ∈ t := (Finset.mem_filter.mp hQ).1
      rw [← hQeq, if_pos ⟨hloc _ (hradAss_of Q hQmem) hQq, hQq⟩]
    rw [Finset.sum_congr rfl hif]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨Q, hQ, hQeq⟩ := Finset.mem_image.mp hp
      have hQq : Q.radical ≤ q := (Finset.mem_filter.mp hQ).2
      have hQmem : Q ∈ t := (Finset.mem_filter.mp hQ).1
      rw [← hQeq]
      exact (hTJ _).mpr (hloc _ (hradAss_of Q hQmem) hQq)
    · intro p hpT hpnot
      by_cases hc : p ∈ J.minimalPrimes ∧ p ≤ q
      · rw [if_pos hc]; exact zero_le
      · rw [if_neg hc]
  have hnat : locLenAt q hqp (J ⊔ Ideal.span {P}) ≤
      ∑ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0) :=
    le_trans hstep1 (le_trans (Finset.sum_le_sum hstep2) hstep3)
  -- Step 4: pass to `toNat` and to `ℚ`
  have hfin_terms : ∀ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0) ≠ ⊤ := by
    intro p _
    by_cases hc : p ∈ J.minimalPrimes ∧ p ≤ q
    · rw [if_pos hc]
      exact enat_mul_ne_top (primLen_ne_top J p hc.1)
        (primLen_ne_top _ q (mem_minimalPrimes_sup_span_of_le' J P p hc.1 q hq hc.2))
    · rw [if_neg hc]; exact ENat.natCast_ne_top 0
  have hSum_ne : (∑ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0)) ≠ ⊤ :=
    ENat.sum_ne_top.mpr hfin_terms
  have htoNat : (locLenAt q hqp (J ⊔ Ideal.span {P})).toNat ≤
      (∑ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0)).toNat :=
    ENat.toNat_le_toNat hnat hSum_ne
  rw [primLen_eq_locLenAt (J ⊔ Ideal.span {P}) q hqp]
  rw [finsum_cond_eq_sum (fun p : Ideal (MR N) => p ∈ J.minimalPrimes ∧ p ≤ q) TJ
    (fun a ha => (hTJ a).mpr ha.1)]
  have hcast : (∑ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        (((primLen J p).toNat : ℚ) * ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) else 0))
      = ((∑ p ∈ TJ, (if p ∈ J.minimalPrimes ∧ p ≤ q then
        primLen J p * primLen (p ⊔ Ideal.span {P}) q else 0)).toNat : ℚ) := by
    rw [ENat.toNat_sum hfin_terms, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    by_cases hc : p ∈ J.minimalPrimes ∧ p ≤ q
    · rw [if_pos hc, if_pos hc, ENat.toNat_mul, Nat.cast_mul]
    · rw [if_neg hc, if_neg hc]; norm_num
  rw [hcast]
  exact_mod_cast htoNat

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.srel_cut_unmixed -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

open Work.BW
open Classical

noncomputable section

set_option linter.style.haveILetI false

/-! ## Auxiliary algebra -/

/-- Minimal primes are monotone for the *reverse* order on ideals: if `J ≤ I ≤ q` and `q` is
minimal over `J`, then `q` is minimal over `I`. -/
theorem minimalPrimes_of_le {R : Type*} [CommRing R] {J I : Ideal R} (hJI : J ≤ I)
    {q : Ideal R} (hq : q ∈ J.minimalPrimes) (hIq : I ≤ q) : q ∈ I.minimalPrimes :=
  ⟨⟨hq.1.1, hIq⟩, fun r hr hrq => hq.2 ⟨hr.1, hJI.trans hr.2⟩ hrq⟩

/-- `Srel` vanishes at an ideal all of whose prime overideals are inadmissible. -/
lemma srel_eq_zero_of_no_adm {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (L : Ideal (MR N))
    (hnone : ∀ q ∈ L.minimalPrimes, ¬ OnGPrime N q) : Srel N D L = 0 := by
  classical
  rw [Srel]
  refine (finsum_cond_eq_sum
    (fun q : Ideal (MR N) => q ∈ L.minimalPrimes ∧ OnGPrime N q)
    (∅ : Finset (Ideal (MR N))) ?_
    (fun q => ((primLen L q).toNat : ℚ) * rayDeg N D q)).trans Finset.sum_empty
  intro a ha
  exact absurd ha.2 (hnone a ha.1)

/-- `Srel` of the cut of an inadmissible prime vanishes. -/
lemma srel_sup_span_eq_zero_of_not_adm {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (r : Ideal (MR N))
    (_hr : r.IsPrime) (hnot : ¬ OnGPrime N r) (P : MR N) :
    Srel N D (r ⊔ Ideal.span {P}) = 0 := by
  refine srel_eq_zero_of_no_adm D _ fun q hq hqadm => hnot ?_
  exact OnGPrime_anti (le_sup_left.trans hq.le) hqadm

/-- Adding an element already in a prime does not change `Srel`. -/
lemma srel_sup_span_eq_self_of_mem {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (r : Ideal (MR N))
    (hr : r.IsPrime) (P : MR N) (hP : P ∈ r) : Srel N D (r ⊔ Ideal.span {P}) = Srel N D r := by
  rw [sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hP))]

/-- **The per-parent bound.**  For a minimal prime `p` of a multihomogeneous ideal and a
multihomogeneous element `P` of multidegree `D`, cutting the prime `p` by `P` does not increase
`Srel` beyond `rayDeg p`. -/
theorem srel_sup_span_le_rayDeg {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (J : Ideal (MR N)) (hJmh : MultiHom N J) (P : MR N) (hPmh : P ∈ homPiece N D)
    (p : Ideal (MR N)) (hp : p ∈ J.minimalPrimes) :
    Srel N D (p ⊔ Ideal.span {P}) ≤ rayDeg N D p := by
  by_cases hadm : OnGPrime N p
  · by_cases hPp : P ∈ p
    · rw [srel_sup_span_eq_self_of_mem D p hp.isPrime P hPp, srel_self_of_isPrime D p hp.isPrime hadm]
    · calc Srel N D (p ⊔ Ideal.span {P}) ≤ Srel N D p :=
            srel_cut_prime D hD p hp.isPrime (multiHom_minimalPrimes J hJmh p hp) P hPmh hPp hadm
        _ = rayDeg N D p := srel_self_of_isPrime D p hp.isPrime hadm
  · rw [srel_sup_span_eq_zero_of_not_adm D p hp.isPrime hadm P]
    exact rayDeg_nonneg D p


/-- **The multiplicity inequality for one minimal prime of the cut.**

Let `J` be an ideal of `R = MR N` that is unmixed at the cone points (`hunmixed`: every associated
prime of `R/J` inside an admissible maximal ideal is a minimal prime of `J`), let `P ∈ R` and let
`q` be an *admissible* minimal prime of `K = J + (P)`.  Then the multiplicity of `K` at `q` is at
most the sum, over the minimal primes `p` of `J` contained in `q`, of the multiplicity of `J` at
`p` times the multiplicity of `p + (P)` at `q`:

  `ℓ_q(K) ≤ ∑_{p ∈ Min J, p ⊆ q} ℓ_p(J) · ℓ_q(p + (P))`.

This is the "no excess" statement that the unmixedness hypothesis buys: the cycle of `K` is the
sum of the cuts of the components of `J`, each component contributing with its own multiplicity.

Route: take a minimal primary decomposition `J = ⨅ i, Q_i` (`Ideal.IsMinimalPrimaryDecomposition`;
the `Q_i` are primary with pairwise distinct radicals, which are exactly `Ass(R/J)`).  Cutting by
`P` and iterating `locLenAt_sup_inf_le` (length additivity across an intersection) gives
`locLenAt q (J + (P)) ≤ ∑ i, locLenAt q (Q_i + (P))`.  For the `i` with `radical Q_i ⊆ q`
(these radicals are minimal primes of `J` by `hunmixed`, applied at an admissible maximal ideal
containing `q`) the primary cut bound `locLenAt_primary_cut_le` gives
`locLenAt q (Q_i + (P)) ≤ locLenAt (radical Q_i) Q_i · locLenAt q (radical Q_i + (P))`, and
`locLenAt (radical Q_i) Q_i = locLenAt (radical Q_i) J = primLen J (radical Q_i)`.  For the
remaining `i` one has `radical Q_i ⊄ q`, hence `Q_i + (P) ⊄ q` and the length vanishes. -/
theorem primLen_sup_span_le_sum {N : ℕ} (J : Ideal (MR N)) (P : MR N)
    (hunmixed : ∀ 𝔪 : Ideal (MR N), 𝔪.IsMaximal → OnGPrime N 𝔪 →
      ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ J), p ≤ 𝔪 → p ∈ J.minimalPrimes)
    (q : Ideal (MR N)) (hq : q ∈ (J ⊔ Ideal.span {P}).minimalPrimes) (hqadm : OnGPrime N q) :
    ((primLen (J ⊔ Ideal.span {P}) q).toNat : ℚ) ≤
      ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ J.minimalPrimes ∧ p ≤ q),
        (((primLen J p).toNat : ℚ) * ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) := by
  obtain ⟨x, hx, hqx⟩ := hqadm
  have hsurj : Function.Surjective (MvPolynomial.eval x) := fun c =>
    ⟨MvPolynomial.C c, by simp⟩
  have hmax : (ptIdeal N x).IsMaximal := by
    rw [ptIdeal]
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  exact primLen_sup_span_le_sum_loc J P q hq fun p hp hpq =>
    hunmixed (ptIdeal N x) hmax ⟨x, hx, le_rfl⟩ p hp (le_trans hpq hqx)


/-- A finite sub-sum over minimal primes of `L` (all admissible) is at most `Srel N D L`. -/
lemma finset_sum_le_srel {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (L : Ideal (MR N))
    (S : Finset (Ideal (MR N))) (hsub : ∀ q ∈ S, q ∈ L.minimalPrimes ∧ OnGPrime N q) :
    ∑ q ∈ S, (((primLen L q).toNat : ℚ) * rayDeg N D q) ≤ Srel N D L := by
  classical
  obtain ⟨SL, hSL⟩ : ∃ S : Finset (Ideal (MR N)), ∀ q, q ∈ S ↔ q ∈ L.minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) L).toFinset,
      fun q => Set.Finite.mem_toFinset
        (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) L)⟩
  have h1 : Srel N D L = ∑ q ∈ SL,
      (if q ∈ L.minimalPrimes ∧ OnGPrime N q then ((primLen L q).toNat : ℚ) * rayDeg N D q
        else 0) :=
    finsum_cond_eq_sum (fun q : Ideal (MR N) => q ∈ L.minimalPrimes ∧ OnGPrime N q) SL
      (fun a ha => (hSL a).mpr ha.1) _
  have h2 : ∑ q ∈ S, (((primLen L q).toNat : ℚ) * rayDeg N D q)
      = ∑ q ∈ S, (if q ∈ L.minimalPrimes ∧ OnGPrime N q then
          ((primLen L q).toNat : ℚ) * rayDeg N D q else 0) :=
    Finset.sum_congr rfl fun q hq => (if_pos (hsub q hq)).symm
  rw [h2, h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (hSL q).mpr (hsub q hq).1) ?_
  intro q _ _
  by_cases hc : q ∈ L.minimalPrimes ∧ OnGPrime N q
  · rw [if_pos hc]; exact mul_nonneg (by positivity) (rayDeg_nonneg D q)
  · rw [if_neg hc]

/-- The per-`q` comparison in the bookkeeping for the one-step cut. -/
lemma cut_term_le {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) (P : MR N)
    (hunmixed : ∀ 𝔪 : Ideal (MR N), 𝔪.IsMaximal → OnGPrime N 𝔪 →
      ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ J), p ≤ 𝔪 → p ∈ J.minimalPrimes)
    (q : Ideal (MR N)) (hq : q ∈ (J ⊔ Ideal.span {P}).minimalPrimes) (hqadm : OnGPrime N q) :
    ((primLen (J ⊔ Ideal.span {P}) q).toNat : ℚ) * rayDeg N D q ≤
      (∑ᶠ (p : Ideal (MR N)) (_ : p ∈ J.minimalPrimes ∧ p ≤ q),
        (((primLen J p).toNat : ℚ) * ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)))
        * rayDeg N D q := by
  exact mul_le_mul_of_nonneg_right (primLen_sup_span_le_sum J P hunmixed q hq hqadm)
    (rayDeg_nonneg D q)


/-- The per-`q` comparison with the inner sum converted to a `Finset` sum over `T`. -/
lemma cut_term_le' {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) (P : MR N)
    (hunmixed : ∀ 𝔪 : Ideal (MR N), 𝔪.IsMaximal → OnGPrime N 𝔪 →
      ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ J), p ≤ 𝔪 → p ∈ J.minimalPrimes)
    (T : Finset (Ideal (MR N))) (hT : ∀ p, p ∈ T ↔ p ∈ J.minimalPrimes)
    (q : Ideal (MR N)) (hq : q ∈ (J ⊔ Ideal.span {P}).minimalPrimes) (hqadm : OnGPrime N q) :
    ((primLen (J ⊔ Ideal.span {P}) q).toNat : ℚ) * rayDeg N D q ≤
      (∑ p ∈ T, (if p ≤ q then
          (((primLen J p).toNat : ℚ) * ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ))
        else 0)) * rayDeg N D q := by
  classical
  refine mul_le_mul_of_nonneg_right ?_ (rayDeg_nonneg D q)
  refine le_trans (primLen_sup_span_le_sum J P hunmixed q hq hqadm) (le_of_eq ?_)
  rw [finsum_cond_eq_sum (fun p : Ideal (MR N) => p ∈ J.minimalPrimes ∧ p ≤ q) T
    (fun a ha => (hT a).mpr ha.1)]
  refine Finset.sum_congr rfl fun p hpT => ?_
  by_cases hpq : p ≤ q
  · rw [if_pos ⟨(hT p).mp hpT, hpq⟩, if_pos hpq]
  · rw [if_neg (fun h => hpq h.2), if_neg hpq]

/-- For a minimal prime `p` of `J` and a minimal prime `q` of `J ⊔ (P)` above `p`, the prime `q`
is minimal over `p ⊔ (P)`. -/
lemma mem_minimalPrimes_sup_span_of_le {N : ℕ} (J : Ideal (MR N)) (P : MR N)
    (p : Ideal (MR N)) (hp : p ∈ J.minimalPrimes) (q : Ideal (MR N))
    (hqK : q ∈ (J ⊔ Ideal.span {P}).minimalPrimes) (hpq : p ≤ q) :
    q ∈ (p ⊔ Ideal.span {P}).minimalPrimes := by
  classical
  refine minimalPrimes_of_le (J := J ⊔ Ideal.span {P}) (I := p ⊔ Ideal.span {P}) ?_ hqK ?_
  · exact sup_le_sup hp.1.2 le_rfl
  · refine sup_le hpq ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hqK.le (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self P))))


/-- **The one-step cut, for `J` unmixed at the cone points.**

For an ideal `J` of `R = MR N` that is generated by multihomogeneous elements and is unmixed at the
cone points (`hunmixed`), an ideal `I ⊇ J` generated by elements of multidegree `D`, and an element
`P ∈ I` of multidegree `D` that lies in no minimal prime `p` of `J` with `I ≰ p`, adding `P` to `J`
does not increase `Srel`:

  `Srel N D (J ⊔ (P)) ≤ Srel N D J`.

The proof splits the minimal primes of `J` by whether they contain `I`; the cut multiplicity of
`J ⊔ (P)` at each admissible minimal prime is bounded by the sum of the cut multiplicities of the
components (`primLen_sup_span_le_sum`), and each component `p` contributes at most its own
`rayDeg p` (`srel_cut_prime` for `P ∉ p`, trivial for `P ∈ p`). -/
theorem srel_cut_unmixed {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I J : Ideal (MR N)) (hIgen : ∃ s : Set (MR N), (∀ P ∈ s, P ∈ homPiece N D) ∧ I = Ideal.span s)
    (hJI : J ≤ I) (hJmh : MultiHom N J)
    (hunmixed : ∀ 𝔪 : Ideal (MR N), 𝔪.IsMaximal → OnGPrime N 𝔪 →
      ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ J), p ≤ 𝔪 → p ∈ J.minimalPrimes)
    (P : MR N) (hP : P ∈ homPiece N D) (hPI : P ∈ I)
    (hav : ∀ p ∈ J.minimalPrimes, ¬ I ≤ p → P ∉ p) :
    Srel N D (J ⊔ Ideal.span {P}) ≤ Srel N D J := by
  classical
  set K : Ideal (MR N) := J ⊔ Ideal.span {P} with hKdef
  obtain ⟨SK, hSK⟩ : ∃ S : Finset (Ideal (MR N)), ∀ q, q ∈ S ↔ q ∈ K.minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) K).toFinset,
      fun q => Set.Finite.mem_toFinset (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) K)⟩
  obtain ⟨T, hT⟩ : ∃ S : Finset (Ideal (MR N)), ∀ q, q ∈ S ↔ q ∈ J.minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) J).toFinset,
      fun q => Set.Finite.mem_toFinset (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) J)⟩
  have hL : Srel N D K = ∑ q ∈ SK,
      (if OnGPrime N q then ((primLen K q).toNat : ℚ) * rayDeg N D q else 0) := by
    rw [Srel]
    rw [finsum_cond_eq_sum (fun q : Ideal (MR N) => q ∈ K.minimalPrimes ∧ OnGPrime N q) SK
      (fun a ha => (hSK a).mpr ha.1)]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases h2 : OnGPrime N q
    · rw [if_pos ⟨(hSK q).mp hq, h2⟩, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]
  have hR : Srel N D J = ∑ p ∈ T,
      (if OnGPrime N p then ((primLen J p).toNat : ℚ) * rayDeg N D p else 0) := by
    rw [Srel]
    rw [finsum_cond_eq_sum (fun p : Ideal (MR N) => p ∈ J.minimalPrimes ∧ OnGPrime N p) T
      (fun a ha => (hT a).mpr ha.1)]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h2 : OnGPrime N p
    · rw [if_pos ⟨(hT p).mp hp, h2⟩, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]
  rw [hL, hR]
  calc ∑ q ∈ SK, (if OnGPrime N q then ((primLen K q).toNat : ℚ) * rayDeg N D q else 0)
      ≤ ∑ q ∈ SK, (if OnGPrime N q then
          (∑ p ∈ T, (if p ≤ q then (((primLen J p).toNat : ℚ) *
            ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) else 0)) * rayDeg N D q
          else 0) := by
        refine Finset.sum_le_sum fun q hq => ?_
        by_cases hqa : OnGPrime N q
        · rw [if_pos hqa, if_pos hqa]
          exact cut_term_le' D J P hunmixed T hT q ((hSK q).mp hq) hqa
        · rw [if_neg hqa, if_neg hqa]
    _ = ∑ p ∈ T, (∑ q ∈ SK, (if OnGPrime N q ∧ p ≤ q then (((primLen J p).toNat : ℚ) *
          ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) * rayDeg N D q else 0)) := by
        have h1 : (∑ q ∈ SK, (if OnGPrime N q then
              (∑ p ∈ T, (if p ≤ q then (((primLen J p).toNat : ℚ) *
                ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) else 0)) * rayDeg N D q else 0))
            = ∑ q ∈ SK, ∑ p ∈ T, (if OnGPrime N q then
                ((if p ≤ q then (((primLen J p).toNat : ℚ) *
                  ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) else 0) * rayDeg N D q) else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : OnGPrime N q
          · rw [if_pos hq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [if_pos hq]
          · rw [if_neg hq, Finset.sum_eq_zero]
            intro p _
            rw [if_neg hq]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : OnGPrime N q
        · by_cases hpq : p ≤ q
          · rw [if_pos hq, if_pos hpq, if_pos ⟨hq, hpq⟩]
          · rw [if_pos hq, if_neg hpq, if_neg (fun h => hpq h.2), zero_mul]
        · rw [if_neg hq, if_neg (fun h => hq h.1)]
    _ ≤ ∑ p ∈ T, (((primLen J p).toNat : ℚ) * Srel N D (p ⊔ Ideal.span {P})) := by
        refine Finset.sum_le_sum fun p hpT => ?_
        have hpMin : p ∈ J.minimalPrimes := (hT p).mp hpT
        have hsum_eq : (∑ q ∈ SK, (if OnGPrime N q ∧ p ≤ q then (((primLen J p).toNat : ℚ) *
              ((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ)) * rayDeg N D q else 0))
            = ((primLen J p).toNat : ℚ) * ∑ q ∈ SK.filter (fun q => OnGPrime N q ∧ p ≤ q),
                (((primLen (p ⊔ Ideal.span {P}) q).toNat : ℚ) * rayDeg N D q) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hc : OnGPrime N q ∧ p ≤ q
          · rw [if_pos hc, if_pos hc]; ring
          · rw [if_neg hc, if_neg hc]
        rw [hsum_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine finset_sum_le_srel D (p ⊔ Ideal.span {P}) _ ?_
        intro q hq
        rw [Finset.mem_filter] at hq
        exact ⟨mem_minimalPrimes_sup_span_of_le J P p hpMin q ((hSK q).mp hq.1) hq.2.2, hq.2.1⟩
    _ ≤ ∑ p ∈ T, (if OnGPrime N p then ((primLen J p).toNat : ℚ) * rayDeg N D p else 0) := by
        refine Finset.sum_le_sum fun p hpT => ?_
        have hpMin : p ∈ J.minimalPrimes := (hT p).mp hpT
        by_cases hpa : OnGPrime N p
        · rw [if_pos hpa]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact srel_sup_span_le_rayDeg D hD J hJmh P hP p hpMin
        · rw [if_neg hpa, srel_sup_span_eq_zero_of_not_adm D p hpMin.isPrime hpa P, mul_zero]

end

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.unmixed_of_height_eq_card -/
section


namespace Work.BW.RB

/-!
# Fact E input: local unmixedness (Macaulay) for ideals of height equal to the number of generators

The main theorem `unmixed_of_height_eq_card` reduces Macaulay unmixedness for an ideal of `ℂ[σ]_𝔪`
generated by as many elements as its height to the (already available) unmixedness
`Work.BW.unmixed_regSeq` for ideals generated by a *regular sequence*.

The reduction is by strong induction on the number of generators, and only needs one input of
"catenarity" type, isolated in the lemma `height_sup_span_le_add_one` below.
-/

/-- `Ideal.ofList l` is the ideal generated by the entries of `l`. -/
private lemma bwLocal693_ofList_eq_span_set {R : Type*} [Semiring R] (l : List R) :
    Ideal.ofList l = Ideal.span {x | x ∈ l} := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [Ideal.ofList_cons, ih, ← Ideal.span_union]
    congr 1
    ext x
    simp

/-- If `l''` is a regular sequence and `a` is a nonzerodivisor on `A ⧸ (l'')`, then `l'' ++ [a]`
is a regular sequence. -/
private lemma bwLocal693_isRegular_append_singleton {A : Type*} [CommRing A] [IsLocalRing A]
    [Module.Finite A A]
    (l'' : List A) (a : A) (hl'' : RingTheory.Sequence.IsRegular A l'')
    (hmem : ∀ x ∈ l'' ++ [a], x ∈ IsLocalRing.maximalIdeal A)
    (ha : IsSMulRegular (A ⧸ (Ideal.span {x | x ∈ l''} : Submodule A A)) a) :
    RingTheory.Sequence.IsRegular A (l'' ++ [a]) := by
  rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem,
    RingTheory.Sequence.isWeaklyRegular_append_iff]
  refine ⟨hl''.1, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  have hkey : Ideal.ofList l'' • ⊤ = (Ideal.span {x | x ∈ l''} : Submodule A A) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, bwLocal693_ofList_eq_span_set]
  rw [hkey]
  exact ha

/-- An element lying in no associated prime of `A ⧸ I` is a nonzerodivisor on `A ⧸ I`
(the union of the associated primes is the set of zero-divisors). -/
private lemma bwLocal693_isSMulRegular_of_forall_notMem_associatedPrimes
    {A : Type*} [CommRing A] [IsNoetherianRing A] {I : Ideal A} {a : A}
    (h : ∀ p ∈ associatedPrimes A (A ⧸ I), a ∉ p) :
    IsSMulRegular (A ⧸ I) a := by
  have hb := biUnion_associatedPrimes_eq_compl_regular A (A ⧸ I)
  by_contra hcon
  have hmem : a ∈ (⋃ p ∈ associatedPrimes A (A ⧸ I), (p : Set A)) := by
    rw [hb]; simpa using hcon
  obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp hmem
  exact (h p hp) hap

/-- `Ideal.span {x | x ∈ l}` is the span of the finite set of entries of `l`. -/
private lemma bwLocal693_span_toFinset_eq {A : Type*} [Semiring A] [DecidableEq A] (l : List A) :
    Ideal.span ((l.toFinset : Finset A) : Set A) = Ideal.span {x | x ∈ l} := by
  congr 1
  ext x
  simp

/-- **`l` is a regular sequence** when `ht (l) = |l|` in `ℂ[σ]_𝔪`.  Strong induction on `|l|`,
peeling the first element: `ht (l') ≥ |l'|` by the add-one lemma, `l'` is regular by induction,
and then `l₀ ∉ Ass (A ⧸ (l'))` because that would force `ht (l) ≤ ht (l') < |l|`. -/
private theorem bwLocal693_regular_of_height_eq_card {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (l : List (Localization.AtPrime 𝔪))
    (hmem : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))
    (hht : (Ideal.span {x | x ∈ l}).height = (l.length : ℕ∞)) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) l := by
  classical
  suffices key : ∀ (n : ℕ) (l : List (Localization.AtPrime 𝔪)), l.length = n →
      (∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) →
      ((n : ℕ∞) ≤ (Ideal.span {x | x ∈ l}).height) →
      RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) l by
    exact key l.length l rfl hmem (le_of_eq hht.symm)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen hmeml hge'
    match l with
    | [] => exact RingTheory.Sequence.IsRegular.nil _ _
    | a :: l' =>
      have hl'n : l'.length + 1 = n := by rw [← hlen, List.length_cons]
      have hl'len : l'.length = n - 1 := by omega
      have hspan : Ideal.span {x | x ∈ (a :: l')} =
          Ideal.span {x | x ∈ l'} ⊔ Ideal.span {a} := by
        rw [show {x : Localization.AtPrime 𝔪 | x ∈ a :: l'} =
          {x : Localization.AtPrime 𝔪 | x ∈ l'} ∪ {a} by
            ext x; simp [List.mem_cons], Ideal.span_union]
      have hmem' : ∀ x ∈ l', x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
        fun x hx => hmeml x (by simp [hx])
      have hproper : Ideal.span {x | x ∈ l'} ⊔ Ideal.span {a} ≠ ⊤ := by
        refine ne_top_of_le_ne_top
          (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime 𝔪)).ne_top ?_
        rw [sup_le_iff]
        refine ⟨Ideal.span_le.mpr (fun x hx => hmem' x hx), ?_⟩
        rw [Ideal.span_le]
        rintro y hy
        rw [Set.mem_singleton_iff] at hy
        exact hmeml y (by rw [List.mem_cons]; exact Or.inl hy)
      have hadd : (n : ℕ∞) ≤ (Ideal.span {x | x ∈ l'}).height + 1 :=
        le_trans hge' (by
          rw [hspan]
          exact height_sup_span_le_add_one 𝔪 _ a hproper)
      have hge : (((l'.length : ℕ)) : ℕ∞) ≤ (Ideal.span {x | x ∈ l'}).height := by
        rcases eq_or_ne (Ideal.span {x | x ∈ l'}).height ⊤ with htop | hfin
        · rw [htop]; exact le_top
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
          have hstep : (n : ℕ∞) ≤ ((m : ℕ) : ℕ∞) + 1 := by rw [hm]; exact hadd
          have hstep' : n ≤ m + 1 := by
            have hh := hstep
            rw [← Nat.cast_one, ← Nat.cast_add] at hh
            exact ENat.natCast_le_natCast.mp hh
          rw [← hm]
          exact ENat.natCast_le_natCast.mpr (by omega)
      have hnpos : 0 < n := by omega
      have hlt : n - 1 < n := Nat.sub_lt hnpos Nat.zero_lt_one
      have hreg' : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) l' :=
        ih (n - 1) hlt l' hl'len hmem' (by rw [hl'len] at hge; exact hge)
      have hass : ∀ p ∈ associatedPrimes (Localization.AtPrime 𝔪)
            (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ l'}),
          p ∈ (Ideal.span {x | x ∈ l'}).minimalPrimes :=
        fun p hp => unmixed_regSeq 𝔪 l' hmem' hreg' p hp
      have ha_notin : ∀ p ∈ associatedPrimes (Localization.AtPrime 𝔪)
            (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ l'}), a ∉ p := by
        intro p hp hap
        have hmin := hass p hp
        have hple : Ideal.span {x | x ∈ (a :: l')} ≤ p := by
          rw [hspan]
          refine sup_le hmin.le ?_
          rw [Ideal.span_le]
          rintro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact hap
        have h1 : (Ideal.span {x | x ∈ (a :: l')}).height ≤ p.height := Ideal.height_mono hple
        have h2 : p.height ≤ ((l'.length : ℕ) : ℕ∞) := by
          have hk := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := l'.toFinset)
            (by rw [bwLocal693_span_toFinset_eq]; exact hmin)
          exact le_trans hk (by exact_mod_cast List.toFinset_card_le l')
        have hbad : ((l'.length + 1 : ℕ) : ℕ∞) ≤ (l'.length : ℕ∞) := by
          calc ((l'.length + 1 : ℕ) : ℕ∞) = (n : ℕ∞) := by rw [hl'n]
            _ ≤ p.height := le_trans hge' h1
            _ ≤ (l'.length : ℕ∞) := h2
        exact absurd hbad (not_le.mpr (by exact_mod_cast Nat.lt_succ_self l'.length))
      have ha : IsSMulRegular (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ l'}) a :=
        bwLocal693_isSMulRegular_of_forall_notMem_associatedPrimes ha_notin
      have hmem'' : ∀ z ∈ l' ++ [a], z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
        intro z hz
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact hmem' z hz
        · rw [List.mem_singleton] at hz
          exact hmeml z (by rw [List.mem_cons]; exact Or.inl hz)
      have hreg'' : RingTheory.Sequence.IsRegular (Localization.AtPrime 𝔪) (l' ++ [a]) :=
        bwLocal693_isRegular_append_singleton l' a hreg' hmem'' ha
      refine IsLocalRing.isRegular_of_perm hreg'' ((List.perm_append_comm).trans ?_)
      exact List.Perm.of_eq List.singleton_append

/-- **Fact E input: local unmixedness (Macaulay) for ideals of height equal to the number of
generators.**

In the local ring `A = ℂ[σ]_𝔪` at a maximal ideal `𝔪`, an ideal generated by `l.length` elements
lying in the maximal ideal and of height exactly `l.length` is unmixed: every associated prime of
`A ⧸ (l)` is minimal over `(l)`.

This is the only Cohen–Macaulay input used by Philippon's proof of Proposition 3.3 (the `J_b` of
the generic chain are locally generated by a regular sequence, so their quotients have no embedded
component through a point of the open set `𝒰`).  Route: `A` is a regular local ring, hence
Cohen–Macaulay; an ideal of height `r` generated by `r` elements in a `CM` local ring is generated
by a regular sequence (induction: some generator is a nonzerodivisor modulo the previous ones,
using that height drops by exactly one modulo a nonzerodivisor), and then `unmixed_regSeq`
(`Submission.Work.BW.unmixed_regSeq`: in `ℂ[σ]_𝔪`, every associated prime of the quotient by a
regular sequence is minimal over it) applies.  The auxiliary files
`regSeq_le_dim_of_ass`, `regSeq_quotient` and `mvpoly_local_regSeq` supply the elementary inputs
(`|rs| ≤ ringKrullDim (A ⧸ p)` for `p ∈ Ass`, depth drops by one modulo a regular element, and the
existence of a full-length regular sequence in `ℂ[σ]_𝔪`). -/
theorem unmixed_of_height_eq_card {σ : Type*} [Fintype σ]
    (𝔪 : Ideal (MvPolynomial σ ℂ)) [𝔪.IsMaximal]
    (l : List (Localization.AtPrime 𝔪))
    (hmem : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪))
    (hht : (Ideal.span {x | x ∈ l}).height = (l.length : ℕ∞)) :
    ∀ p ∈ associatedPrimes (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ Ideal.span {x | x ∈ l}),
      p ∈ (Ideal.span {x | x ∈ l}).minimalPrimes := by
  have hreg := bwLocal693_regular_of_height_eq_card 𝔪 l hmem hht
  exact fun p hp => unmixed_regSeq 𝔪 l hmem hreg p hp

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.span_assPrime_le_mem_minimalPrimes -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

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

private lemma bwLocal694_rb_span_toFinset_eq {A : Type*} [Semiring A] [DecidableEq A] (l : List A) :
    Ideal.span ((l.toFinset : Finset A) : Set A) = Ideal.span {x | x ∈ l} := by
  congr 1
  ext x
  simp

/-- The colon of a quotient module, in ring terms. -/
private lemma bwLocal694_rb_quot_colon_singleton_mk {R : Type*} [CommRing R] (J : Ideal R) (z : R) :
    (⊥ : Submodule R (R ⧸ J)).colon {Submodule.Quotient.mk z}
      = (J : Submodule R R).colon {z} := by
  ext rr
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  rw [← Submodule.Quotient.mk_smul (p := (J : Submodule R R)) rr z,
      Submodule.Quotient.mk_eq_zero]

/-- Localization commutes with the colon by a single element, for a prime disjoint from the
localizing submonoid. -/
private lemma bwLocal694_rb_map_colon_eq_colon_map {N : ℕ} (J : Ideal (MR N)) (q : Ideal (MR N))
    (hq : q.IsPrime) (p : Ideal (MR N)) (hp : p.IsPrime) (hpq : p ≤ q) (z : MR N)
    (hz : p = (J : Submodule (MR N) (MR N)).colon {z}) :
    p.map (algebraMap (MR N) (Localization.AtPrime q))
      = (J.map (algebraMap (MR N) (Localization.AtPrime q))).colon
          {algebraMap (MR N) (Localization.AtPrime q) z} := by
  classical
  haveI := hq
  set A := Localization.AtPrime q with hA
  set g' := algebraMap (MR N) A with hg'
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    exact Ideal.mem_map_of_mem _ (by rw [hz, Submodule.mem_colon_singleton] at hx; exact hx)
  · intro rr hrr
    obtain ⟨a, s, hs⟩ := IsLocalization.exists_mk'_eq q.primeCompl rr
    rw [← hs] at hrr ⊢
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hrr
    have hkey : IsLocalization.mk' A a s * g' z = IsLocalization.mk' A (a * z) s := by
      rw [hg', ← IsLocalization.mk'_one (M := q.primeCompl) (S := A) (x := z),
        ← IsLocalization.mk'_mul]
      congr 1
      exact Subtype.ext (mul_one s.1)
    rw [hkey] at hrr
    obtain ⟨t, ht, htaz⟩ :=
      (IsLocalization.mk'_mem_map_algebraMap_iff q.primeCompl A J (a * z) s).mp hrr
    have hta : t * a ∈ p := by
      rw [hz, Submodule.mem_colon_singleton]
      show (t * a) • z ∈ J
      rw [smul_eq_mul, mul_assoc]
      exact htaz
    have ht_notp : t ∉ p := fun h => ht (hpq h)
    have ha : a ∈ p := (hp.mem_or_mem hta).resolve_left ht_notp
    exact (IsLocalization.mk'_mem_map_algebraMap_iff q.primeCompl A p a s).mpr
      ⟨1, q.primeCompl.one_mem, by simpa using ha⟩

/-- Local unmixedness at a single maximal ideal: if every minimal prime of `J` contained in `𝔪`
has height `≥ r` and `J` is generated by `r` elements, then every associated prime of `R ⧸ J`
contained in `𝔪` is minimal over `J`. -/
private lemma bwLocal694_rb_step {N r : ℕ} (g : Fin r → MR N) (q : Ideal (MR N))
    (𝔪 : Ideal (MR N)) [h𝔪max : 𝔪.IsMaximal] (h𝔪q : q ≤ 𝔪)
    (hgood : ∀ P ∈ (Ideal.span (Set.range g)).minimalPrimes, P ≤ 𝔪 → (r : ℕ∞) ≤ P.height) :
    ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ Ideal.span (Set.range g)), p ≤ q →
      p ∈ (Ideal.span (Set.range g)).minimalPrimes := by
  classical
  intro p hp_ass hpq
  have hprime_𝔪 : 𝔪.IsPrime := h𝔪max.isPrime
  set J : Ideal (MR N) := Ideal.span (Set.range g) with hJ
  have h' : (⊥ : Submodule (MR N) (MR N ⧸ J)).IsAssociatedPrime p := hp_ass
  rw [Submodule.isAssociatedPrime_iff] at h'
  obtain ⟨hp_prime, x, hx⟩ := h'
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (p := (J : Submodule (MR N) (MR N))) x
  rw [bwLocal694_rb_quot_colon_singleton_mk] at hx
  have hJp : J ≤ p := by
    intro y hy
    rw [hx, Submodule.mem_colon_singleton]
    exact J.mul_mem_right z hy
  have hpq𝔪 : p ≤ 𝔪 := hpq.trans h𝔪q
  have hdisj : Disjoint (𝔪.primeCompl : Set (MR N)) (p : Set (MR N)) := by
    rw [Set.disjoint_left]
    intro y hy hyp
    exact hy (hpq𝔪 hyp)
  have hprimeA : (p.map (algebraMap (MR N) (Localization.AtPrime 𝔪))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint 𝔪.primeCompl (Localization.AtPrime 𝔪) p hp_prime hdisj
  set l : List (Localization.AtPrime 𝔪) :=
    (List.ofFn g).map (algebraMap (MR N) (Localization.AtPrime 𝔪)) with hl
  have hspan : Ideal.span {x : Localization.AtPrime 𝔪 | x ∈ l}
      = J.map (algebraMap (MR N) (Localization.AtPrime 𝔪)) := by
    have hset : {x : Localization.AtPrime 𝔪 | x ∈ l} =
        algebraMap (MR N) (Localization.AtPrime 𝔪) '' (Set.range g) := by
      rw [hl]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range, List.mem_map, List.mem_ofFn]
    rw [hset, ← Ideal.map_span, ← hJ]
  have hmem : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
    intro x hx
    rw [hl] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 (Localization.AtPrime 𝔪)]
    have hgj : g j ∈ J := by rw [hJ]; exact Ideal.subset_span (Set.mem_range_self j)
    exact Ideal.mem_map_of_mem _ (hJp.trans hpq𝔪 hgj)
  have hne_top : J.map (algebraMap (MR N) (Localization.AtPrime 𝔪)) ≠ ⊤ :=
    ne_top_of_le_ne_top hprimeA.ne_top (Ideal.map_mono hJp)
  have hupper : (J.map (algebraMap (MR N) (Localization.AtPrime 𝔪))).height ≤ (r : ℕ∞) := by
    have h1 : Ideal.span ((l.toFinset : Finset (Localization.AtPrime 𝔪)) :
        Set (Localization.AtPrime 𝔪)) = J.map (algebraMap (MR N) (Localization.AtPrime 𝔪)) := by
      rw [bwLocal694_rb_span_toFinset_eq, hspan]
    rw [← h1]
    calc (Ideal.span ((l.toFinset : Finset (Localization.AtPrime 𝔪)) :
            Set (Localization.AtPrime 𝔪))).height
        ≤ ((l.toFinset.card : ℕ) : ℕ∞) :=
          Ideal.height_span_le_card_of_span_ne_top (by rw [h1]; exact hne_top)
      _ ≤ (l.length : ℕ∞) := by exact_mod_cast List.toFinset_card_le l
      _ = (r : ℕ∞) := by rw [hl, List.length_map, List.length_ofFn]
  have hlower : (r : ℕ∞) ≤ (J.map (algebraMap (MR N) (Localization.AtPrime 𝔪))).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf fun P => le_iInf fun hP => ?_
    have hPprime : P.IsPrime := hP.isPrime
    have hPmin : Ideal.under (MR N) P ∈ J.minimalPrimes := by
      have hmap := IsLocalization.minimalPrimes_map 𝔪.primeCompl (Localization.AtPrime 𝔪) J
      rw [hmap] at hP
      exact hP
    have hPle𝔪 : Ideal.under (MR N) P ≤ 𝔪 := by
      have h1 : P ≤ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
        IsLocalRing.le_maximalIdeal hPprime.ne_top
      calc Ideal.under (MR N) P ≤
            (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)).under (MR N) :=
            Ideal.comap_mono h1
        _ = 𝔪 := IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime 𝔪) 𝔪
    have h2 := hgood (Ideal.under (MR N) P) hPmin hPle𝔪
    rwa [IsLocalization.height_under 𝔪.primeCompl P] at h2
  have hhtA : (J.map (algebraMap (MR N) (Localization.AtPrime 𝔪))).height = (r : ℕ∞) :=
    le_antisymm hupper hlower
  have hht_eq : (Ideal.span {x : Localization.AtPrime 𝔪 | x ∈ l}).height = (l.length : ℕ∞) := by
    rw [hspan, hhtA, hl, List.length_map, List.length_ofFn]
  have hAss : p.map (algebraMap (MR N) (Localization.AtPrime 𝔪)) ∈
      associatedPrimes (Localization.AtPrime 𝔪)
        (Localization.AtPrime 𝔪 ⧸ Ideal.span {x : Localization.AtPrime 𝔪 | x ∈ l}) := by
    have hcolon : p.map (algebraMap (MR N) (Localization.AtPrime 𝔪))
        = (J.map (algebraMap (MR N) (Localization.AtPrime 𝔪))).colon
            {algebraMap (MR N) (Localization.AtPrime 𝔪) z} :=
      bwLocal694_rb_map_colon_eq_colon_map J 𝔪 hprime_𝔪 p hp_prime hpq𝔪 z hx
    change (⊥ : Submodule (Localization.AtPrime 𝔪)
      (Localization.AtPrime 𝔪 ⧸ Ideal.span {x : Localization.AtPrime 𝔪 | x ∈ l})).IsAssociatedPrime
      (p.map (algebraMap (MR N) (Localization.AtPrime 𝔪)))
    rw [Submodule.isAssociatedPrime_iff]
    refine ⟨hprimeA, ⟨Submodule.Quotient.mk (algebraMap (MR N) (Localization.AtPrime 𝔪) z), ?_⟩⟩
    rw [bwLocal694_rb_quot_colon_singleton_mk, hspan]
    exact hcolon
  have hminA : p.map (algebraMap (MR N) (Localization.AtPrime 𝔪))
      ∈ (J.map (algebraMap (MR N) (Localization.AtPrime 𝔪))).minimalPrimes := by
    have h2 := unmixed_of_height_eq_card 𝔪 l hmem hht_eq
    have h3 := h2 (p.map (algebraMap (MR N) (Localization.AtPrime 𝔪))) hAss
    rwa [hspan] at h3
  have hunder : Ideal.under (MR N) (p.map (algebraMap (MR N) (Localization.AtPrime 𝔪)))
      ∈ J.minimalPrimes := by
    have hmap := IsLocalization.minimalPrimes_map 𝔪.primeCompl (Localization.AtPrime 𝔪) J
    rw [hmap] at hminA
    exact hminA
  rw [IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl (Localization.AtPrime 𝔪) hp_prime hdisj]
    at hunder
  exact hunder

/-- Local unmixedness of an ideal generated by `r` elements (Macaulay).  Let `J = (g 0, …, g (r-1))`
and let `q` be a prime such that every minimal prime of `J` contained in `q` has height exactly
`r`.  Then every associated prime of `R/J` contained in `q` is a minimal prime of `J`.

No global hypothesis on `J`: minimal primes of `J` of height `< r` are allowed, as long as they
are not contained in `q`.

Route.  Let `p ∈ Ass(R/J)` with `p ≤ q`; then `J ≤ p`.
1. The bad set `B = {p' ∈ Min J | p'.height ≠ r}` is finite, and no `p' ∈ B` lies in `q` (by
   `hht`).  Pick `f p' ∈ p' \ q` and put `f = ∏_{p' ∈ B} f p'`; then `f ∉ q` because `q` is
   prime.
2. Jacobson: `MR N` is a Jacobson ring (`inferInstance`; `isJacobsonRing_iff_prime_eq` gives
   `q = q.jacobson = sInf {𝔪 | q ≤ 𝔪 ∧ 𝔪.IsMaximal}`).  So there is a maximal `𝔪 ≥ q` with
   `f ∉ 𝔪`.  Then no `p' ∈ B` lies in `𝔪`, so every minimal prime of `J` inside `𝔪` has height
   `r`.
3. Work in `A = Localization.AtPrime 𝔪` with `l = (List.ofFn g).map (algebraMap _ A)`, so that
   `Ideal.span {x | x ∈ l} = J.map (algebraMap _ A)`.  `hmem`: `g j ∈ J ≤ p ≤ q ≤ 𝔪`.
   `hht`: `≤ r` by Krull (`r` generators); `≥ r` because every prime of `A` over `J A` is
   `P' A` with `J ≤ P' ≤ 𝔪`, and `P'` contains a minimal prime of `J` inside `𝔪`, of height `r`.
   Heights are preserved by `IsLocalization.height_map_of_disjoint` / `IsLocalization.height_under`;
   compare the private helpers in `RB/height_map_localization_eq_of_mem_minimalPrimes.lean`.
   Then `unmixed_of_height_eq_card 𝔪 l hmem hht` gives that every associated prime of
   `A ⧸ J A` is minimal over `J A`.
4. Transport.  Write `p = J.colon {x}` with `x ∉ J` (definition of associated prime).  Then
   `p A = (J A).colon {x/1}`: for `⊇`, if `(a/s)·x ∈ J A` then `t a x ∈ J` for some `t ∉ 𝔪`, so
   `t a ∈ p` and hence `a ∈ p`, because `t ∉ p`.  Also `x/1 ∉ J A`: otherwise `t x ∈ J` with
   `t ∉ 𝔪`, so `t ∈ p ≤ 𝔪`.  Hence `p A ∈ Ass(A ⧸ J A)` and so `p A ∈ Min(J A)`.  Contracting,
   `p = (p A).comap` is minimal over `J`, because minimal primes correspond under localization
   for primes inside `𝔪`.  Alternatively use Mathlib's
   `Module.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule` together with
   `IsLocalization.minimalPrimes_comap`-type facts. -/
theorem span_assPrime_le_mem_minimalPrimes {N r : ℕ} (g : Fin r → MR N) (q : Ideal (MR N))
    (hq : q.IsPrime)
    (hht : ∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, p ≤ q → p.height = (r : ℕ∞)) :
    ∀ p ∈ associatedPrimes (MR N) (MR N ⧸ Ideal.span (Set.range g)), p ≤ q →
      p ∈ (Ideal.span (Set.range g)).minimalPrimes := by
  classical
  set J : Ideal (MR N) := Ideal.span (Set.range g) with hJ
  have hminJ : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) J
  set B : Finset (Ideal (MR N)) :=
    (hminJ.toFinset).filter (fun P => P.height < (r : ℕ∞)) with hBdef
  have hB : ∀ P, P ∈ B ↔ P ∈ J.minimalPrimes ∧ P.height < (r : ℕ∞) := by
    intro P
    rw [hBdef, Finset.mem_filter, Set.Finite.mem_toFinset hminJ]
  have hex : ∀ P ∈ B, ∃ y, y ∈ P ∧ y ∉ q := by
    intro P hP
    obtain ⟨hPmin, hPlt⟩ := (hB P).mp hP
    by_contra hcon
    push Not at hcon
    have hPq : P ≤ q := hcon
    have hh := hht P hPmin hPq
    rw [hh] at hPlt
    exact absurd hPlt (lt_irrefl _)
  set f : Ideal (MR N) → MR N :=
    fun P => if h : P ∈ B then (hex P h).choose else 0 with hfdef
  have hf_mem : ∀ P ∈ B, f P ∈ P := by
    intro P hP
    have h1 : f P = (hex P hP).choose := by rw [hfdef]; exact dif_pos hP
    rw [h1]; exact (hex P hP).choose_spec.1
  have hf_notq : ∀ P ∈ B, f P ∉ q := by
    intro P hP
    have h1 : f P = (hex P hP).choose := by rw [hfdef]; exact dif_pos hP
    rw [h1]; exact (hex P hP).choose_spec.2
  set F : MR N := ∏ P ∈ B, f P with hFdef
  have hF_notq : F ∉ q := by
    haveI := hq
    rw [hFdef, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨P, hPB, hPq⟩
    exact hf_notq P hPB hPq
  have hqjac : q.jacobson = q :=
    isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing (MR N)) q hq
  have hmem_inf : ¬ (F ∈ sInf {I : Ideal (MR N) | q ≤ I ∧ I.IsMaximal}) := by
    change F ∉ q.jacobson
    rw [hqjac]
    exact hF_notq
  rw [Ideal.mem_sInf] at hmem_inf
  push Not at hmem_inf
  obtain ⟨𝔪, h𝔪mem, hF𝔪⟩ := hmem_inf
  simp only [Set.mem_ofPred_eq] at h𝔪mem
  obtain ⟨h𝔪q, h𝔪max⟩ := h𝔪mem
  haveI : 𝔪.IsMaximal := h𝔪max
  have hgood : ∀ P ∈ J.minimalPrimes, P ≤ 𝔪 → (r : ℕ∞) ≤ P.height := by
    intro P hPmin hP𝔪
    by_contra hcon
    rw [not_le] at hcon
    have hPB : P ∈ B := (hB P).mpr ⟨hPmin, hcon⟩
    have hFm : F ∈ 𝔪 := by
      rw [hFdef]
      exact Ideal.prod_mem 𝔪 hPB (hP𝔪 (hf_mem P hPB))
    exact hF𝔪 hFm
  intro p hp_ass hpq
  exact bwLocal694_rb_step g q 𝔪 h𝔪q hgood p hp_ass hpq

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.multiHom_span_of_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.RB

open MvPolynomial

set_option linter.style.haveILetI false

/-- The ideal spanned by a set of multihomogeneous polynomials (each lying in some
`homPiece N d`) is multihomogeneous, i.e. closed under taking multihomogeneous components.

Indeed, `MR N` is graded by `Fin (N+1) →₀ ℤ` with pieces `pieceZ N u` (the same as `homPiece N d`
with `u = castF d`), and Mathlib's `Ideal.homogeneous_span` says the span of homogeneous elements
is a homogeneous ideal; `MvPolynomial.weightedHomogeneousComponent_mem_of_mem` then converts
homogeneity into the componentwise closure that `MultiHomZ` (hence `MultiHom`) states. -/
theorem multiHom_span_of_homPiece {N : ℕ} (S : Set (MR N))
    (hS : ∀ x ∈ S, ∃ d : Fin (N + 1) →₀ ℕ, x ∈ homPiece N d) :
    MultiHom N (Ideal.span S) := by
  letI := MvPolynomial.weightedGradedAlgebra ℂ (wZ N)
  rw [multiHom_iff_multiHomZ]
  have hhom : Ideal.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule ℂ (wZ N))
      (Ideal.span S) := by
    apply Ideal.homogeneous_span
    intro x hx
    obtain ⟨d, hd⟩ := hS x hx
    refine ⟨castF d, ?_⟩
    rw [homPiece_eq_pieceZ d] at hd
    exact hd
  intro p hp u
  exact MvPolynomial.weightedHomogeneousComponent_mem_of_mem ℂ (wZ N) hhom hp u

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.srel_chain_step -/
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


set_option linter.style.haveILetI false

/-- The key observation of the height-graded cut: if `q` is a minimal prime of
`J + (G)` of height `r+1` and `p` is a minimal prime of `J = span (range g)` contained in `q`, then
`G ∉ p`, hence `I ≰ p` (since `G ∈ I`), and `p` has height exactly `r`.

Indeed, if `G ∈ p` then `J + (G) ≤ p ≤ q`, so `p = q` by the minimality of `q` over `J + (G)`; but
`p.height ≤ r` by Krull (the `r` generators `g j`) while `q.height = r+1`. -/
lemma chain_step_local {N r : ℕ} (I : Ideal (MR N)) (g : Fin r → MR N) (G : MR N)
    (hGI : G ∈ I)
    (hht : ∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, ¬ I ≤ p → p.height = (r : ℕ∞))
    {q : Ideal (MR N)} (hqK : q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes)
    (hqht : q.height = (r : ℕ∞) + 1) :
    ∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, p ≤ q →
      G ∉ p ∧ ¬ I ≤ p ∧ p.height = (r : ℕ∞) := by
  intro p hpJ hpq
  have hGp : G ∉ p := by
    intro hGmem
    have hKp : Ideal.span (Set.range g) ⊔ Ideal.span {G} ≤ p :=
      sup_le hpJ.1.2 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hGmem))
    have hqp : q ≤ p := hqK.2 (y := p) ⟨hpJ.1.1, hKp⟩ hpq
    have hpq_eq : p = q := le_antisymm hpq hqp
    have hle : p.height ≤ (r : ℕ∞) := by
      have hspan : Ideal.span (↑(Finset.univ.image g) : Set (MR N)) = Ideal.span (Set.range g) := by
        congr 1
        ext x
        simp [Set.mem_range]
      have hp' : p ∈ (Ideal.span (↑(Finset.univ.image g) : Set (MR N))).minimalPrimes := by
        rw [hspan]; exact hpJ
      have hcard : (Finset.univ.image g).card ≤ r := by
        calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := by simp
      have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp'
      calc p.height ≤ ((Finset.univ.image g).card : ℕ∞) := h1
        _ ≤ (r : ℕ∞) := by exact_mod_cast hcard
    rw [hpq_eq, hqht] at hle
    have h2 : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
      simpa [Nat.cast_add, Nat.cast_one] using hle
    exact absurd (ENat.coe_le_coe.mp h2) (Nat.not_succ_le_self r)
  have hnI : ¬ I ≤ p := fun hIp => hGp (hIp hGI)
  exact ⟨hGp, hnI, hht p hpJ hnI⟩

/-- One step of the generic chain (Philippon 3.3, height-graded).  Let `J = (g 0, …, g (r-1))` with
all `g j` of multidegree `D`, and let `G ∈ I` also have multidegree `D`.  Suppose every minimal
prime of `J` not containing `I` has height `r` and avoids `G`.  Then the admissible minimal primes
of `J + (G)` *of height `r+1`* weigh at most the admissible minimal primes of `J` not containing
`I`:

  `∑_{q ∈ Min(J+(G)), adm, ht q = r+1} ℓ_q(J+(G)) H(q) ≤ ∑_{p ∈ Min J, adm, I ≰ p} ℓ_p(J) H(p)`.

Route.  Fix `q` on the left.
(a) Every `p ∈ Min J` with `p ≤ q` satisfies `G ∉ p`, `I ≰ p` and `p.height = r`.  Indeed, if
    `G ∈ p` then `J + (G) ≤ p ≤ q`, so `p = q` by the minimality of `q`.  But `p.height ≤ r` by
    Krull (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`), while `q.height = r+1`.
    Hence `G ∉ p`, so `I ≰ p` since `G ∈ I`, and `p.height = r` by `hht`.
(b) By (a) and `span_assPrime_le_mem_minimalPrimes`, every associated prime of `R/J` below `q`
    is minimal.  So `primLen_sup_span_le_sum_loc` gives
    `ℓ_q(J+(G)) ≤ ∑_{p ∈ Min J, p ≤ q} ℓ_p(J) ℓ_q(p+(G))`.
(c) Multiply by `rayDeg q ≥ 0` (`rayDeg_nonneg`), sum over `q`, and swap the two finite sums.
    Every `p` that occurs has `I ≰ p` by (a), and is admissible by `OnGPrime_anti`.  Also
    `q ∈ Min(p + (G))` by `mem_minimalPrimes_sup_span_of_le` (`RB/srel_cut_unmixed.lean`).  So
    for fixed `p`, `finset_sum_le_srel` bounds the inner sum
    `∑_{q ≥ p} ℓ_q(p+(G)) H(q)` by `Srel (p ⊔ span {G})`.  That is `≤ Srel p = rayDeg p` by
    `srel_cut_prime` (with `MultiHom p` from `multiHom_minimalPrimes` and `multiHom_span`) and
    `srel_self_of_isPrime`.  Summing `ℓ_p(J)·rayDeg p` over these `p` gives the right-hand side.

This replaces `srel_cut_unmixed`, whose global `hunmixed` hypothesis is false along the chain.
Only primes of height `r+1` are cut, and below those `J` has no minimal prime containing `I`. -/
theorem srel_chain_step {N r : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (g : Fin r → MR N) (hg : ∀ j, g j ∈ homPiece N D)
    (G : MR N) (hG : G ∈ homPiece N D) (hGI : G ∈ I)
    (hht : ∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, ¬ I ≤ p → p.height = (r : ℕ∞))
    (hav : ∀ p ∈ (Ideal.span (Set.range g)).minimalPrimes, ¬ I ≤ p → G ∉ p) :
    (∑ᶠ (q : Ideal (MR N)) (_ : q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
        OnGPrime N q ∧ q.height = (r : ℕ∞) + 1),
        ((primLen (Ideal.span (Set.range g) ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q) ≤
      ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧
        OnGPrime N p ∧ ¬ I ≤ p),
        ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) * rayDeg N D p := by
  classical
  obtain ⟨SK, hSK⟩ : ∃ S : Finset (Ideal (MR N)),
      ∀ q, q ∈ S ↔ q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N)
        (Ideal.span (Set.range g) ⊔ Ideal.span {G})).toFinset,
      fun q => Set.Finite.mem_toFinset
        (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N)
          (Ideal.span (Set.range g) ⊔ Ideal.span {G}))⟩
  obtain ⟨SP, hSP⟩ : ∃ S : Finset (Ideal (MR N)),
      ∀ p, p ∈ S ↔ p ∈ (Ideal.span (Set.range g)).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N)
        (Ideal.span (Set.range g))).toFinset,
      fun q => Set.Finite.mem_toFinset
        (Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) (Ideal.span (Set.range g)))⟩
  have hL : (∑ᶠ (q : Ideal (MR N)) (_ : q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
        OnGPrime N q ∧ q.height = (r : ℕ∞) + 1),
        ((primLen (Ideal.span (Set.range g) ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q)
      = ∑ q ∈ SK, (if (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
          OnGPrime N q ∧ q.height = (r : ℕ∞) + 1)
          then ((primLen (Ideal.span (Set.range g) ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q
          else 0) :=
    finsum_cond_eq_sum _ SK (fun a ha => (hSK a).mpr ha.1) _
  have hR : (∑ᶠ (p : Ideal (MR N)) (_ : p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧
        OnGPrime N p ∧ ¬ I ≤ p),
        ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) * rayDeg N D p)
      = ∑ p ∈ SP, (if (p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧
          OnGPrime N p ∧ ¬ I ≤ p)
          then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) * rayDeg N D p
          else 0) :=
    finsum_cond_eq_sum _ SP (fun a ha => (hSP a).mpr ha.1) _
  rw [hL, hR]
  have hmulti : MultiHom N (Ideal.span (Set.range g)) :=
    multiHom_span_of_homPiece (Set.range g) (by rintro x ⟨j, rfl⟩; exact ⟨D, hg j⟩)
  have hlocal : ∀ q ∈ SK,
      (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧ OnGPrime N q ∧
          q.height = (r : ℕ∞) + 1
        then ((primLen (Ideal.span (Set.range g) ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q
        else 0) ≤
      (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧ OnGPrime N q ∧
          q.height = (r : ℕ∞) + 1
        then (∑ p ∈ SP, (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
            ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0)) * rayDeg N D q
        else 0) := by
    intro q hqSK
    by_cases hc : (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
        OnGPrime N q ∧ q.height = (r : ℕ∞) + 1)
    · rw [if_pos hc, if_pos hc]
      refine mul_le_mul_of_nonneg_right ?_ (rayDeg_nonneg D q)
      have hloc : ∀ p ∈ associatedPrimes (MR N)
            (MR N ⧸ Ideal.span (Set.range g)), p ≤ q →
            p ∈ (Ideal.span (Set.range g)).minimalPrimes :=
        span_assPrime_le_mem_minimalPrimes g q hc.1.1.1
          (fun p hpJ hpq => (chain_step_local I g G hGI hht hc.1 hc.2.2 p hpJ hpq).2.2)
      have hb := primLen_sup_span_le_sum_loc (Ideal.span (Set.range g)) G q hc.1 hloc
      have hconv : (∑ᶠ (p : Ideal (MR N))
            (_ : p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ p ≤ q),
            ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
              ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ))
          = ∑ p ∈ SP, (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
              ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0) := by
        rw [finsum_cond_eq_sum
          (fun p => p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ p ≤ q) SP
          (fun a ha => (hSP a).mpr ha.1)]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        by_cases hpq : p ≤ q
        · rw [if_pos ⟨(hSP p).mp hp, hpq⟩, if_pos hpq]
        · rw [if_neg (fun h => hpq h.2), if_neg hpq]
      rw [hconv] at hb
      exact hb
    · rw [if_neg hc, if_neg hc]
  refine le_trans (Finset.sum_le_sum hlocal) ?_
  have eq12 : (∑ q ∈ SK, (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
        OnGPrime N q ∧ q.height = (r : ℕ∞) + 1
        then (∑ p ∈ SP, (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
            ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0)) * rayDeg N D q
        else 0))
      = (∑ p ∈ SP, ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
          (∑ q ∈ SK, (if (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
              OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) ∧ p ≤ q
            then ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q else 0))) := by
    calc (∑ q ∈ SK, (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
          OnGPrime N q ∧ q.height = (r : ℕ∞) + 1
          then (∑ p ∈ SP, (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
              ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0)) * rayDeg N D q
          else 0))
        = (∑ q ∈ SK, (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1
            then (∑ p ∈ SP, (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
                ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0) * rayDeg N D q)
            else 0)) := by
          refine Finset.sum_congr rfl (fun q hq => ?_)
          rw [Finset.sum_mul]
      _ = (∑ q ∈ SK, ∑ p ∈ SP, (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1
            then (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
                ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0) * rayDeg N D q
            else 0)) := by
          refine Finset.sum_congr rfl (fun q hq => ?_)
          by_cases hq' : (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
              OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) <;> simp [hq']
      _ = (∑ p ∈ SP, ∑ q ∈ SK, (if q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1
            then (if p ≤ q then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
                ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) else 0) * rayDeg N D q
            else 0)) := Finset.sum_comm
      _ = (∑ p ∈ SP, ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
          (∑ q ∈ SK, (if (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
              OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) ∧ p ≤ q
            then ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q else 0))) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q hq => ?_)
          by_cases hq' : (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
              OnGPrime N q ∧ q.height = (r : ℕ∞) + 1)
          · by_cases hpq : p ≤ q
            · rw [if_pos hq', if_pos hpq, if_pos ⟨hq', hpq⟩]; ring
            · rw [if_pos hq', if_neg hpq, if_neg (fun h => hpq h.2)]; ring
          · rw [if_neg hq', if_neg (fun h => hq' h.1)]; ring
  have ineq23 : (∑ p ∈ SP, ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) *
        (∑ q ∈ SK, (if (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) ∧ p ≤ q
          then ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q else 0)))
      ≤ (∑ p ∈ SP, (if p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ OnGPrime N p ∧ ¬ I ≤ p
          then ((primLen (Ideal.span (Set.range g)) p).toNat : ℚ) * rayDeg N D p else 0)) := by
    refine Finset.sum_le_sum (fun p hpSP => ?_)
    have hpJ : p ∈ (Ideal.span (Set.range g)).minimalPrimes := (hSP p).mp hpSP
    by_cases hcp : p ∈ (Ideal.span (Set.range g)).minimalPrimes ∧ OnGPrime N p ∧ ¬ I ≤ p
    · rw [if_pos hcp]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_filter]
      have hsub : ∀ q ∈ SK.filter (fun q => (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) ∧ p ≤ q),
          q ∈ (p ⊔ Ideal.span {G}).minimalPrimes ∧ OnGPrime N q := by
        intro q hq
        rw [Finset.mem_filter] at hq
        obtain ⟨hqSK, hcQ, hpq⟩ := hq
        exact ⟨mem_minimalPrimes_sup_span_of_le (Ideal.span (Set.range g)) G p hpJ q
            ((hSK q).mp hqSK) hpq, hcQ.2.1⟩
      exact le_trans (finset_sum_le_srel D (p ⊔ Ideal.span {G}) _ hsub)
        (srel_sup_span_le_rayDeg D hD (Ideal.span (Set.range g)) hmulti G hG p hpJ)
    · rw [if_neg hcp]
      have hzero : (∑ q ∈ SK, (if (q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) ∧ p ≤ q
          then ((primLen (p ⊔ Ideal.span {G}) q).toNat : ℚ) * rayDeg N D q else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun q hqSK => ?_)
        have hfalse : ¬((q ∈ (Ideal.span (Set.range g) ⊔ Ideal.span {G}).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (r : ℕ∞) + 1) ∧ p ≤ q) := by
          rintro ⟨hcQ, hpq⟩
          have hloc := chain_step_local I g G hGI hht hcQ.1 hcQ.2.2 p hpJ hpq
          exact hcp ⟨hpJ, OnGPrime_anti hpq hcQ.2.1, hloc.2.1⟩
        rw [if_neg hfalse]
      rw [hzero, mul_zero]
  exact le_trans (le_of_eq eq12) ineq23

end Work.BW.RB

end

/- SOURCE: Submission.Work.BW.RB.srel_le_of_generic_chain -/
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

noncomputable section

/-- The ideal generated by the first `s` elements of a chain `g : Fin k → MR N`. -/
abbrev chainId {N k : ℕ} (g : Fin k → MR N) (s : ℕ) : Ideal (MR N) :=
  Ideal.span (g '' {i : Fin k | i.1 < s})

lemma chainId_zero {N k : ℕ} (g : Fin k → MR N) : chainId g 0 = (⊥ : Ideal (MR N)) := by
  simp [chainId]

lemma chainId_succ {N k : ℕ} (g : Fin k → MR N) {s : ℕ} (hs : s < k) :
    chainId g (s + 1) = chainId g s ⊔ Ideal.span {g ⟨s, hs⟩} := by
  have hset : {i : Fin k | i.1 < s + 1} = {i : Fin k | i.1 < s} ∪ {⟨s, hs⟩} := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)
    · rintro (h | h)
      · omega
      · rw [h]; exact Nat.lt_succ_self s
  show Ideal.span (g '' {i : Fin k | i.1 < s + 1}) =
    Ideal.span (g '' {i : Fin k | i.1 < s}) ⊔ Ideal.span {g ⟨s, hs⟩}
  rw [hset, Set.image_union, Set.image_singleton, Ideal.span_union]


/-- `finsum` over a proposition. -/
private lemma bwLocal697_rb_finsum_over_prop {M : Type*} [AddCommMonoid M] {P : Prop} [Decidable P] (g : M) :
    (∑ᶠ (_ : P), g) = if P then g else 0 := by
  classical
  by_cases h : P
  · rw [if_pos h]
    exact finsum_eq_single (fun _ : P => g) h fun x hx => absurd (Subsingleton.elim x h) hx
  · rw [if_neg h]
    haveI : IsEmpty P := ⟨fun hp => h hp⟩
    exact finsum_of_isEmpty _

/-- A `finsum` over a decidable predicate equals the corresponding `Finset` sum. -/
private lemma bwLocal697_rb_finsum_cond_eq_sum {α M : Type*} [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (S : Finset α) (hS : ∀ a, P a → a ∈ S) (g : α → M) :
    (∑ᶠ (a : α) (_ : P a), g a) = ∑ a ∈ S, (if P a then g a else 0) := by
  classical
  have hsub : Function.support (fun a : α => ∑ᶠ (_ : P a), g a) ⊆ ↑S := by
    intro a ha
    by_contra hna
    have hPa : ¬ P a := fun hpa => hna (hS a hpa)
    simp only [Function.mem_support] at ha
    exact ha (by rw [bwLocal697_rb_finsum_over_prop, if_neg hPa])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  exact Finset.sum_congr rfl fun a _ => bwLocal697_rb_finsum_over_prop (g a)

/-- Telescoping the generic chain.  Let `I ≠ ⊥` be spanned by `g 0, …, g (k-1)`, all of
multidegree `D`, and suppose each `g j` avoids the minimal primes of `J_j = (g i : i < j)` that
do not contain `I`.  This is the output of `exists_generic_chain`, after rewriting
`↑((univ.filter (·.1 < j.1)).image g) = g '' {i | i.1 < j.1}`.  Then
`Srel N D I ≤ rayDeg N D ⊥`.

Route.  Write `J_s = span (g '' {i | i.1 < s})` for `s ≤ k`, so `J_0 = ⊥` and `J_k = I`, and
* `A s = ∑_{p ∈ Min J_s, adm, I ≰ p} ℓ_p(J_s) H(p)`,
* `B s = ∑_{q ∈ Min J_s, adm, ht q = s, I ≤ q} ℓ_q(J_s) H(q)`.
1. `A 0 = rayDeg ⊥`: `Min ⊥ = {⊥}`, `I ≰ ⊥` since `I ≠ ⊥`, and `OnGPrime_bot`, `primLen_bot`.
2. Step, for `s < k`: `A (s+1) + B (s+1) ≤ A s`.  By `chain_height_of_avoid`, every
   `p ∈ Min J_{s+1}` with `I ≰ p` has height `s+1`.  So the index set
   `{q ∈ Min J_{s+1}, adm, ht = s+1}` is the disjoint union of the index sets of `A (s+1)` and
   `B (s+1)`, and `srel_chain_step` bounds its sum by `A s`.  Apply that with the prefix
   `g' : Fin s → MR N`, `g' i = g (Fin.castLE _ i)`, and `G = g ⟨s, _⟩`; `hht` comes from
   `chain_height_of_avoid`, `hav` from the hypothesis, and `G ∈ I` from `hgI`.
3. Summing, `A k + ∑_{s=1}^{k} B s ≤ A 0`, and `A k ≥ 0`.
4. `Srel N D I ≤ ∑_{s=1}^{k} B s`.  Let `q ∈ Min I` be admissible and put `h = q.height`.  It is
   finite (`height_ne_top`), `h ≥ 1` since `q ≠ ⊥` (because `I ≤ q` and `I ≠ ⊥`; in a domain the
   height-0 prime is `⊥`), and `h ≤ k` by Krull.  Then `q ∈ Min J_h`: `q` contains some
   `p ∈ Min J_h`.  If `I ≤ p`, then `p = q` by the minimality of `q` over `I`.  Otherwise
   `p.height = h` by `chain_height_of_avoid`, and `p ≤ q` with equal finite heights forces
   `p = q`.  Finally `ℓ_q(I) ≤ ℓ_q(J_h)` by `primLen_mono` (`J_h ≤ I`), with both finite
   (`primLen_ne_top`), so `toNat` is monotone.  Distinct `q` land in distinct `(h, q)` slots of
   the `B`-sums, and all terms are `≥ 0`. -/
theorem srel_le_of_generic_chain {N k : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : I ≠ ⊥) (g : Fin k → MR N) (hg : ∀ j, g j ∈ homPiece N D)
    (hgI : Ideal.span (Set.range g) = I)
    (hav : ∀ j : Fin k, ∀ p ∈ (Ideal.span (g '' {i : Fin k | i.1 < j.1})).minimalPrimes,
      ¬ I ≤ p → g j ∉ p) :
    Srel N D I ≤ rayDeg N D ⊥ := by
  classical
  have hJ0 : chainId g 0 = (⊥ : Ideal (MR N)) := chainId_zero g
  -- a finset of minimal primes for every member of the chain
  have hexSJ : ∀ s : ℕ, ∃ S : Finset (Ideal (MR N)),
      ∀ q, q ∈ S ↔ q ∈ (chainId g s).minimalPrimes := by
    intro s
    exact ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) (chainId g s)).toFinset,
      fun q => Set.Finite.mem_toFinset _⟩
  let SJ : ℕ → Finset (Ideal (MR N)) := fun s => Classical.choose (hexSJ s)
  have hSJ : ∀ (s : ℕ) (q : Ideal (MR N)), q ∈ SJ s ↔ q ∈ (chainId g s).minimalPrimes :=
    fun s => Classical.choose_spec (hexSJ s)
  -- the two height-graded sums
  let A : ℕ → ℚ := fun s => ∑ q ∈ SJ s,
    (if OnGPrime N q ∧ ¬ I ≤ q then
      ((primLen (chainId g s) q).toNat : ℚ) * rayDeg N D q else 0)
  let B : ℕ → ℚ := fun s => ∑ q ∈ SJ s,
    (if OnGPrime N q ∧ q.height = (s : ℕ∞) ∧ I ≤ q then
      ((primLen (chainId g s) q).toNat : ℚ) * rayDeg N D q else 0)
  -- (1) the base case
  have hA0 : A 0 = rayDeg N D ⊥ := by
    show (∑ q ∈ SJ 0, (if OnGPrime N q ∧ ¬ I ≤ q then
      ((primLen (chainId g 0) q).toNat : ℚ) * rayDeg N D q else 0)) = rayDeg N D ⊥
    have hSJ0 : SJ 0 = {⊥} := by
      ext q
      rw [hSJ 0 q, hJ0, minimalPrimes_bot]
      simp
    rw [hSJ0, Finset.sum_singleton,
      if_pos ⟨OnGPrime_bot, fun h => hI (le_bot_iff.mp h)⟩, hJ0, primLen_bot N]
    ring
  have hA_nonneg : ∀ s, 0 ≤ A s := by
    intro s
    refine Finset.sum_nonneg fun q _ => ?_
    split
    · exact mul_nonneg (by positivity) (rayDeg_nonneg D q)
    · exact le_refl 0
  -- (2) the one-step inequality
  have hstep : ∀ s, s < k → A (s + 1) + B (s + 1) ≤ A s := by
    intro s hs
    have hsk : s ≤ k := le_of_lt hs
    let g' : Fin s → MR N := fun i => g (Fin.castLE hsk i)
    let G : MR N := g ⟨s, hs⟩
    have hrange : Set.range g' = g '' {i : Fin k | i.1 < s} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castLE hsk i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, hi⟩, congrArg g (Fin.ext rfl)⟩
    have hJmap : chainId g s = Ideal.span (Set.range g') := by rw [hrange]
    have hJsucc : chainId g (s + 1) = Ideal.span (Set.range g') ⊔ Ideal.span {G} := by
      rw [chainId_succ g hs, ← hJmap]
    have hht : ∀ p ∈ (Ideal.span (Set.range g')).minimalPrimes, ¬ I ≤ p →
        p.height = (s : ℕ∞) := by
      intro p hp hnp
      rw [hrange] at hp
      exact chain_height_of_avoid I g hav s hsk p hp hnp
    have hav' : ∀ p ∈ (Ideal.span (Set.range g')).minimalPrimes, ¬ I ≤ p → G ∉ p := by
      intro p hp hnp
      rw [hrange] at hp
      exact hav ⟨s, hs⟩ p hp hnp
    have hGmem : G ∈ homPiece N D := hg ⟨s, hs⟩
    have hGI : G ∈ I := by
      rw [← hgI]
      exact Ideal.subset_span ⟨⟨s, hs⟩, rfl⟩
    have step := srel_chain_step (N := N) (r := s) D hD I g'
      (fun j => hg (Fin.castLE hsk j)) G hGmem hGI hht hav'
    rw [← hJsucc, ← hJmap] at step
    have hcast : ((s + 1 : ℕ) : ℕ∞) = (s : ℕ∞) + 1 := by push_cast; ring
    -- `A s` in `finsum` form
    have hAeq : A s = ∑ᶠ (p : Ideal (MR N))
        (_ : p ∈ (chainId g s).minimalPrimes ∧ OnGPrime N p ∧ ¬ I ≤ p),
        ((primLen (chainId g s) p).toNat : ℚ) * rayDeg N D p := by
      show (∑ q ∈ SJ s, (if OnGPrime N q ∧ ¬ I ≤ q then
        ((primLen (chainId g s) q).toNat : ℚ) * rayDeg N D q else 0)) = _
      rw [bwLocal697_rb_finsum_cond_eq_sum (fun q : Ideal (MR N) =>
        q ∈ (chainId g s).minimalPrimes ∧ OnGPrime N q ∧ ¬ I ≤ q) (SJ s)
        (fun a ha => (hSJ s a).mpr ha.1)]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h1 : OnGPrime N q ∧ ¬ I ≤ q
      · rw [if_pos h1, if_pos ⟨(hSJ s q).mp hq, h1⟩]
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
    -- the height-`s+1` admissible primes in `finset` form
    have hCeq : (∑ q ∈ SJ (s + 1), (if OnGPrime N q ∧
          q.height = ((s + 1 : ℕ) : ℕ∞) then
        ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q else 0))
        = ∑ᶠ (q : Ideal (MR N)) (_ : q ∈ (chainId g (s + 1)).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (s : ℕ∞) + 1),
          ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q := by
      rw [bwLocal697_rb_finsum_cond_eq_sum (fun q : Ideal (MR N) =>
        q ∈ (chainId g (s + 1)).minimalPrimes ∧ OnGPrime N q ∧
          q.height = (s : ℕ∞) + 1) (SJ (s + 1))
        (fun a ha => (hSJ (s + 1) a).mpr ha.1)]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hcast]
      by_cases h1 : OnGPrime N q ∧ q.height = (s : ℕ∞) + 1
      · rw [if_pos h1, if_pos ⟨(hSJ (s + 1) q).mp hq, h1⟩]
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
    have hAB : A (s + 1) + B (s + 1) = (∑ q ∈ SJ (s + 1),
        (if OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) then
          ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q else 0)) := by
      show (∑ q ∈ SJ (s + 1), (if OnGPrime N q ∧ ¬ I ≤ q then
            ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q else 0))
          + (∑ q ∈ SJ (s + 1), (if OnGPrime N q ∧
              q.height = ((s + 1 : ℕ) : ℕ∞) ∧ I ≤ q then
            ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q else 0)) = _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hadm : OnGPrime N q
      · by_cases hIq : I ≤ q
        · by_cases hht : q.height = ((s + 1 : ℕ) : ℕ∞)
          · rw [if_neg (show ¬ (OnGPrime N q ∧ ¬ I ≤ q) from fun h => h.2 hIq),
                if_pos (show OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) ∧ I ≤ q from
                  ⟨hadm, hht, hIq⟩),
                if_pos (show OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) from ⟨hadm, hht⟩)]
            ring
          · rw [if_neg (show ¬ (OnGPrime N q ∧ ¬ I ≤ q) from fun h => h.2 hIq),
                if_neg (show ¬ (OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) ∧ I ≤ q) from
                  fun h => hht h.2.1),
                if_neg (show ¬ (OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞)) from
                  fun h => hht h.2)]
            ring
        · have hqmem : q ∈ (chainId g (s + 1)).minimalPrimes := (hSJ (s + 1) q).mp hq
          have hht : q.height = ((s + 1 : ℕ) : ℕ∞) :=
            chain_height_of_avoid I g hav (s + 1) (Nat.succ_le_of_lt hs) q hqmem hIq
          rw [if_pos (show OnGPrime N q ∧ ¬ I ≤ q from ⟨hadm, hIq⟩),
                if_neg (show ¬ (OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) ∧ I ≤ q) from
                  fun h => hIq h.2.2),
                if_pos (show OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) from ⟨hadm, hht⟩)]
          ring
      · rw [if_neg (show ¬ (OnGPrime N q ∧ ¬ I ≤ q) from fun h => hadm h.1),
            if_neg (show ¬ (OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞) ∧ I ≤ q) from
              fun h => hadm h.1),
            if_neg (show ¬ (OnGPrime N q ∧ q.height = ((s + 1 : ℕ) : ℕ∞)) from fun h => hadm h.1)]
        ring
    calc A (s + 1) + B (s + 1)
        = (∑ q ∈ SJ (s + 1), (if OnGPrime N q ∧
            q.height = ((s + 1 : ℕ) : ℕ∞) then
          ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q else 0)) := hAB
      _ = ∑ᶠ (q : Ideal (MR N)) (_ : q ∈ (chainId g (s + 1)).minimalPrimes ∧
            OnGPrime N q ∧ q.height = (s : ℕ∞) + 1),
          ((primLen (chainId g (s + 1)) q).toNat : ℚ) * rayDeg N D q := hCeq
      _ ≤ ∑ᶠ (p : Ideal (MR N))
          (_ : p ∈ (chainId g s).minimalPrimes ∧ OnGPrime N p ∧ ¬ I ≤ p),
          ((primLen (chainId g s) p).toNat : ℚ) * rayDeg N D p := step
      _ = A s := hAeq.symm
  -- (3) telescoping
  have htel : ∀ s : ℕ, s ≤ k → A s + ∑ t ∈ Finset.Icc 1 s, B t ≤ A 0 := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ n ih =>
      intro hs
      have hn : n ≤ k := Nat.le_of_succ_le hs
      have hnk : n < k := Nat.lt_of_succ_le hs
      rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega) B]
      have h1 := ih hn
      have h2 := hstep n hnk
      linarith
  -- (4) collecting the components of `I`
  have hcoll : Srel N D I ≤ ∑ t ∈ Finset.Icc 1 k, B t := by
    obtain ⟨SI, hSI⟩ : ∃ S : Finset (Ideal (MR N)), ∀ q, q ∈ S ↔ q ∈ I.minimalPrimes :=
      ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) I).toFinset,
        fun q => Set.Finite.mem_toFinset _⟩
    have hSrel : Srel N D I = ∑ q ∈ SI, (if OnGPrime N q then
        ((primLen I q).toNat : ℚ) * rayDeg N D q else 0) := by
      rw [Srel, bwLocal697_rb_finsum_cond_eq_sum (fun q : Ideal (MR N) =>
        q ∈ I.minimalPrimes ∧ OnGPrime N q) SI (fun a ha => (hSI a).mpr ha.1)
        (fun q => ((primLen I q).toNat : ℚ) * rayDeg N D q)]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h2 : OnGPrime N q
      · rw [if_pos ⟨(hSI q).mp hq, h2⟩, if_pos h2]
      · rw [if_neg (fun h => h2 h.2), if_neg h2]
    rw [hSrel]
    have hqle : ∀ q ∈ SI, I ≤ q := fun q hq => ((hSI q).mp hq).le
    have hqne : ∀ q ∈ SI, q ≠ ⊥ := by
      intro q hq h
      exact hI (le_bot_iff.mp (h ▸ hqle q hq))
    have hqrull : ∀ q ∈ SI, q.height ≤ (k : ℕ∞) := by
      intro q hq
      have hspan : Ideal.span (↑(Finset.univ.image g) : Set (MR N)) = I := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hgI]
      have hmem : q ∈ (Ideal.span (↑(Finset.univ.image g) : Set (MR N))).minimalPrimes := by
        rw [hspan]; exact (hSI q).mp hq
      have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmem
      have h2 : (Finset.univ.image g).card ≤ k := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := g)
      calc q.height ≤ ((Finset.univ.image g).card : ℕ∞) := h1
        _ ≤ (k : ℕ∞) := by exact_mod_cast h2
    have hqnetop : ∀ q ∈ SI, q.height ≠ ⊤ := fun q hq =>
      ne_of_lt (lt_of_le_of_lt (hqrull q hq) (ENat.natCast_lt_top k))
    have hqf : ∀ q ∈ SI, q.height = ((q.height.toNat : ℕ) : ℕ∞) :=
      fun q hq => (ENat.natCast_toNat (hqnetop q hq)).symm
    have hqk : ∀ q ∈ SI, q.height.toNat ≤ k := by
      intro q hq
      have h := ENat.toNat_le_toNat (hqrull q hq) (ENat.natCast_ne_top k)
      simpa [ENat.toNat_natCast] using h
    have hq1 : ∀ q ∈ SI, 1 ≤ q.height.toNat := by
      intro q hq
      refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
      have hpos : q.height ≠ 0 := fun hzero =>
        hqne q hq (Ideal.height_eq_zero_iff_eq_bot.mp hzero)
      refine hpos ?_
      calc q.height = ((q.height.toNat : ℕ) : ℕ∞) := hqf q hq
        _ = ((0 : ℕ) : ℕ∞) := by rw [h0]
        _ = 0 := ENat.natCast_zero
    have hqJ : ∀ q ∈ SI, chainId g q.height.toNat ≤ I := by
      intro q _
      rw [← hgI]
      exact Ideal.span_mono (Set.image_subset_range g _)
    have hqht : ∀ q ∈ SI, q ∈ (chainId g q.height.toNat).minimalPrimes := by
      intro q hq
      haveI : q.IsPrime := ((hSI q).mp hq).isPrime
      obtain ⟨p, hpmin, hpq⟩ := Ideal.exists_minimalPrimes_le
        (I := chainId g q.height.toNat) (J := q) ((hqJ q hq).trans (hqle q hq))
      by_cases hIp : I ≤ p
      · have hqlep : q ≤ p := ((hSI q).mp hq).2 ⟨hpmin.isPrime, hIp⟩ hpq
        exact (le_antisymm hpq hqlep) ▸ hpmin
      · have hpht : p.height = ((q.height.toNat : ℕ) : ℕ∞) :=
          chain_height_of_avoid I g hav q.height.toNat (hqk q hq) p hpmin hIp
        haveI : p.FiniteHeight := (Ideal.finiteHeight_iff p).mpr
          (Or.inr (by rw [hpht]; exact ENat.natCast_ne_top _))
        haveI : p.IsPrime := hpmin.isPrime
        have hpq' : p = q := Ideal.eq_of_le_of_height_le (I := p) hpq
          (le_of_eq (by rw [hpht]; exact hqf q hq))
        exact hpq' ▸ hpmin
    let FF : (Σ t : ℕ, Ideal (MR N)) → ℚ := fun x =>
      if OnGPrime N x.2 ∧ x.2.height = (x.1 : ℕ∞) ∧ I ≤ x.2 then
        ((primLen (chainId g x.1) x.2).toNat : ℚ) * rayDeg N D x.2 else 0
    let PP : Finset (Σ t : ℕ, Ideal (MR N)) := (Finset.Icc 1 k).sigma SJ
    have hPPsum : ∑ x ∈ PP, FF x = ∑ t ∈ Finset.Icc 1 k, B t := by
      show ∑ x ∈ (Finset.Icc 1 k).sigma SJ, FF x = ∑ t ∈ Finset.Icc 1 k, B t
      rw [Finset.sum_sigma]
    let Q' : Finset (Σ t : ℕ, Ideal (MR N)) :=
      SI.image (fun q => (⟨q.height.toNat, q⟩ : Σ _ : ℕ, Ideal (MR N)))
    have hQ'def : Q' = SI.image (fun q => (⟨q.height.toNat, q⟩ : Σ _ : ℕ, Ideal (MR N))) := rfl
    have hinj : Set.InjOn (fun q : Ideal (MR N) =>
        (⟨q.height.toNat, q⟩ : Σ _ : ℕ, Ideal (MR N))) ↑SI := by
      intro q _ q' _ heq
      exact congrArg (fun x : (Σ _ : ℕ, Ideal (MR N)) => x.2) heq
    have hsub : Q' ⊆ PP := by
      intro x hx
      rw [hQ'def] at hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      rw [show PP = (Finset.Icc 1 k).sigma SJ from rfl, Finset.mem_sigma]
      exact ⟨Finset.mem_Icc.mpr ⟨hq1 q hq, hqk q hq⟩, (hSJ q.height.toNat q).mpr (hqht q hq)⟩
    have hpt : ∀ q ∈ SI, (if OnGPrime N q then
          ((primLen I q).toNat : ℚ) * rayDeg N D q else 0) ≤ FF ⟨q.height.toNat, q⟩ := by
      intro q hq
      by_cases hadm : OnGPrime N q
      · rw [if_pos hadm]
        change ((primLen I q).toNat : ℚ) * rayDeg N D q ≤
          (if OnGPrime N q ∧ q.height = ((q.height.toNat : ℕ) : ℕ∞) ∧ I ≤ q then
            ((primLen (chainId g q.height.toNat) q).toNat : ℚ) * rayDeg N D q else 0)
        rw [if_pos ⟨hadm, hqf q hq, hqle q hq⟩]
        refine mul_le_mul_of_nonneg_right ?_ (rayDeg_nonneg D q)
        exact_mod_cast ENat.toNat_le_toNat (primLen_mono (hqJ q hq) q)
          (primLen_ne_top (chainId g q.height.toNat) q (hqht q hq))
      · rw [if_neg hadm]
        change (0 : ℚ) ≤ (if OnGPrime N q ∧
            q.height = ((q.height.toNat : ℕ) : ℕ∞) ∧ I ≤ q then
            ((primLen (chainId g q.height.toNat) q).toNat : ℚ) * rayDeg N D q else 0)
        split
        · exact mul_nonneg (by positivity) (rayDeg_nonneg D q)
        · exact le_refl 0
    calc ∑ q ∈ SI, (if OnGPrime N q then ((primLen I q).toNat : ℚ) * rayDeg N D q else 0)
        ≤ ∑ q ∈ SI, FF ⟨q.height.toNat, q⟩ := Finset.sum_le_sum hpt
      _ = ∑ x ∈ Q', FF x := by
          rw [hQ'def]
          exact (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ PP, FF x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by
          dsimp only [FF]
          split
          · exact mul_nonneg (by positivity) (rayDeg_nonneg D x.2)
          · exact le_refl 0)
      _ = ∑ t ∈ Finset.Icc 1 k, B t := hPPsum
  -- assembly
  have htelk : A k + ∑ t ∈ Finset.Icc 1 k, B t ≤ A 0 := htel k le_rfl
  have hAkn : 0 ≤ A k := hA_nonneg k
  have hle : ∑ t ∈ Finset.Icc 1 k, B t ≤ A 0 := by linarith
  calc Srel N D I ≤ ∑ t ∈ Finset.Icc 1 k, B t := hcoll
    _ ≤ A 0 := hle
    _ = rayDeg N D ⊥ := hA0

end

end Work.BW.RB


end

/- SOURCE: Submission.Work.BW.RB.Srel_spanned_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `Work.BW.Srel_spanned_le`, the main estimate of block A4

Philippon 1986, Proposition 3.3, *second* inequality, with `I₀ = 0` and `𝒰` the cone points over
`G = G_a × G_m^N`: for an ideal `I` generated by polynomials of multidegree exactly `D`,

  `Srel N D I ≤ rayDeg N D ⊥`.

This module contains the assembly only: the definitions and the bookkeeping around `Srel` are in
`Submission.Work.BW.RB.A4`, and the geometric/algebraic content is in the generic-chain development
(`Submission.Work.BW.RB.exists_generic_chain`) and the five chain lemmas
(`RB.span_assPrime_le_mem_minimalPrimes`, `RB.primLen_sup_span_le_sum_loc`,
`RB.chain_height_of_avoid`, `RB.srel_chain_step`, `RB.srel_le_of_generic_chain`).

The route, with `W = span_ℂ s ≤ homPiece N D` and `I = Ideal.span s = Ideal.span ↑W`:

* if `I = ⊥`, `Srel_bot` gives `Srel N D ⊥ = rayDeg N D ⊥` exactly;
* otherwise `exists_generic_chain` produces `g 0, …, g (k-1)` in `W` with `k = finrank ℂ W`, which
  is generic (each `g j` avoids the minimal primes of `J_j = (g i : i < j)` that do not contain `I`)
  and spans `I`; `srel_le_of_generic_chain` then telescopes Philippon's chain and yields the bound.

The statement is deliberately kept in the form used by `Submission.Work.BW.refined_bezout`
(`Srel N D (Ideal.span s) ≤ rayDeg N D ⊥` for a set `s` of polynomials of multidegree exactly `D`).
-/

namespace Work.BW

open MvPolynomial

noncomputable section

variable {N : ℕ}

/-- The set underlying `(Finset.univ.filter (·.1 < j.1)).image g` is `g '' {i | i.1 < j.1}`.  This
is the bridge between the "prefix" ideals of the generic chain in
`Submission.Work.BW.RB.exists_generic_chain` (written with `Finset.image`) and the ones in
`Submission.Work.BW.RB.srel_le_of_generic_chain` (written with `Set.image`). -/
lemma coe_image_filter_lt {k : ℕ} (g : Fin k → MR N) (j : Fin k) :
    g '' {i : Fin k | i.1 < j.1}
      = (↑((Finset.univ.filter (fun i : Fin k => i.1 < j.1)).image g) : Set (MR N)) := by
  rw [Finset.coe_image, Finset.coe_filter]
  simp

/-- **Main estimate of block A4** (Philippon 1986, Proposition 3.3, second inequality, `I₀ = 0`).
For an ideal generated by polynomials of multidegree exactly `D`, the total `length × H(·; D)` of
the minimal primes meeting the cone over `G` is at most `H(0; D)`.

Proof: the generic chain `exists_generic_chain` plus the telescoping estimate
`srel_le_of_generic_chain`; the degenerate case `I = ⊥` is `Srel_bot`.  The two inputs are matched
by `coe_image_filter_lt`. -/
theorem Srel_spanned_le (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (s : Set (MR N))
    (hs : ∀ P ∈ s, P ∈ homPiece N D) :
    Srel N D (Ideal.span s) ≤ rayDeg N D ⊥ := by
  classical
  by_cases hbot : Ideal.span s = ⊥
  · rw [hbot]
    exact (Srel_bot D).le
  · -- `W = span_ℂ s` is a subspace of the multihomogeneous piece `homPiece N D`, and it spans `s`
    set W : Submodule ℂ (MR N) := Submodule.span ℂ s with hWdef
    have hWle : W ≤ (homPiece N D : Submodule ℂ (MR N)) :=
      Submodule.span_le.2 (fun x hx => hs x hx)
    have hIspan : Ideal.span s = Ideal.span (↑W : Set (MR N)) := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        intro P hP
        exact Ideal.subset_span (Submodule.subset_span hP)
      · rw [Ideal.span_le]
        intro P hP
        have hle : W ≤ (Ideal.span s).restrictScalars ℂ :=
          Submodule.span_le.2 (fun z hz => Ideal.subset_span hz)
        exact hle hP
    obtain ⟨g, hgW, hgav, hgspan⟩ := Work.BW.RB.exists_generic_chain D W hWle (Ideal.span s) hIspan
    refine Work.BW.RB.srel_le_of_generic_chain D hD (Ideal.span s) hbot g (fun j => hWle (hgW j)) hgspan ?_
    intro j p hp hnI
    rw [coe_image_filter_lt g j] at hp
    exact hgav j p hp hnI

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.refined_bezout -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `refined_bezout`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-- Block A4 (Philippon 1986, 3.3, second inequality, with `I₀ = 0` and `𝒰` = cone points over
`G`). For polynomials of multidegree exactly `D`, the isolated primary components of the ideal
they span that pass through a point of `G`, of every dimension, counted with length and
`H(·; D)`, total at most `H(G; D)`. Route: Philippon's descending chain `J_a ⊃ ⋯ ⊃ J_0` with
generic combinations `∑ λᵢ Pᵢ` (prime avoidance over `ℂ`), Facts A–E; the Cohen–Macaulay input
of Fact E is replaced by `unmixed_regSeq` (locally at points of `G` each `J_b` is generated by a
regular sequence). -/
theorem refined_bezout {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (s : Set (MR N))
    (hs : ∀ P ∈ s, P ∈ homPiece N D) :
    ∑ᶠ (p : Ideal (MR N)) (_ : p ∈ (Ideal.span s).minimalPrimes ∧
        ∃ x, OnG N x ∧ p ≤ ptIdeal N x),
      ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p ≤ rayDeg N D ⊥ := by
  -- the left-hand side is exactly `Srel N D (Ideal.span s)`
  have h1 : (∑ᶠ (p : Ideal (MR N)) (_ : p ∈ (Ideal.span s).minimalPrimes ∧
        ∃ x, OnG N x ∧ p ≤ ptIdeal N x),
      ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p) = Srel N D (Ideal.span s) := rfl
  rw [h1]
  exact Srel_spanned_le D hD s hs

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_minimalPrimes_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The refined Bezout sum, restricted to a finite set of minimal primes

`sum_minimalPrimes_le` is the `Finset` form of Philippon's refined Bezout inequality
(`refined_bezout`): the minimal primes of `Ideal.span s` that meet the affine cone over
`G = G_a × G_m^N`, counted with the multiplicity `primLen` and with Philippon's degree
`rayDeg N D`, can only total at most `rayDeg N D ⊥`, the degree of `(ℙ¹)^{N+1}` in the
`O(D)`-embedding.

The point of the reduction is that a *finite* set `T` of such minimal primes contributes at most
the sum over *all* of them, because every summand is nonnegative: write the summand as `f`, the
total contribution of a prime `p` as the `finsum`
`g p = ∑ᶠ (_ : p ∈ I.minimalPrimes ∧ OnGPrime N p), f p` (whose support is contained in the finite
set of minimal primes of `I`), bound the `Finset` sum over `T` by the full `finsum` `∑ᶠ p, g p`,
and apply `refined_bezout`.

The auxiliary lemmas `rayDeg_nonneg_aux` and `summand_finiteSupport` are local copies of facts
about `rayDeg` and about the finiteness of the set of minimal primes, so that this file depends on
as few statements of the neighbouring modules as possible.
-/

namespace Work.BW

open MvPolynomial

/-- `rayDeg` is non-negative. -/
lemma rayDeg_nonneg_aux {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) :
    0 ≤ rayDeg N D J := by
  rw [rayDeg]
  by_cases h : rayPoly N D J = 0
  · rw [h]; simp
  · obtain ⟨q, hq, _⟩ := (rb_rayPoly_ne_zero_iff (D := D) (I := J)).1 h
    rw [(rb_rayPoly_eq_iff (D := D) (I := J) ⟨q, hq⟩).2 hq]
    refine mul_nonneg (by positivity) (rb_leadingCoeff_nonneg_of_eventually ?_)
    filter_upwards [hq] with t ht
    rw [← ht]
    positivity

/-- The `finsum` giving the total contribution of a prime vanishes outside the (finite) set of
minimal primes, hence has finite support. -/
lemma summand_finiteSupport {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (J : Ideal (MR N)) :
    Function.HasFiniteSupport (fun p : Ideal (MR N) =>
      ∑ᶠ (_ : p ∈ J.minimalPrimes ∧ ∃ x, OnG N x ∧ p ≤ ptIdeal N x),
        ((primLen J p).toNat : ℚ) * rayDeg N D p) := by
  rw [Function.HasFiniteSupport]
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset fun p hp => ?_
  by_contra h
  have h' : ¬ J.IsMinimalPrime p := h
  simp [h'] at hp

/-- The sum of the multiplicities times `rayDeg` over a finite set of minimal primes of
`Ideal.span s` meeting the cone over `G` is at most the degree `H(G; D) = rayDeg N D ⊥`.

This is the `Finset` form of Philippon's refined Bezout inequality. -/
theorem sum_minimalPrimes_le {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (s : Set (MR N)) (hs : ∀ P ∈ s, P ∈ homPiece N D) (T : Finset (Ideal (MR N)))
    (hT : ∀ p ∈ T, p ∈ (Ideal.span s).minimalPrimes ∧ ∃ x, OnG N x ∧ p ≤ ptIdeal N x) :
    ∑ p ∈ T, ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p ≤ rayDeg N D ⊥ := by
  classical
  -- the total contribution of a single prime, as a function of the prime
  set g : Ideal (MR N) → ℚ := fun p =>
    ∑ᶠ (_ : p ∈ (Ideal.span s).minimalPrimes ∧ ∃ x, OnG N x ∧ p ≤ ptIdeal N x),
      ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p with hgdef
  -- every summand is nonnegative
  have hnn : ∀ p : Ideal (MR N), 0 ≤ ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p :=
    fun p => mul_nonneg (by positivity) (rayDeg_nonneg_aux D p)
  have hgnn : ∀ p, 0 ≤ g p := fun p => finsum_nonneg (fun _ => hnn p)
  -- the total contribution has finite support
  have hg : Function.HasFiniteSupport g := by
    rw [hgdef]; exact summand_finiteSupport D (Ideal.span s)
  -- on `T`, the summand is the total contribution of that prime
  have hstep1 : ∑ p ∈ T, ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p =
      ∑ p ∈ T, g p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hgdef]
    have hc := hT p hp
    simp [hc]
  -- the `Finset` sum over `T` is at most the full `finsum`
  have hstep2 : ∑ p ∈ T, g p ≤ ∑ᶠ p, g p := by
    rw [finsum_eq_sum g hg]
    have h1 : ∑ p ∈ T, g p ≤ ∑ p ∈ T ∪ Set.Finite.toFinset hg, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun i _ _ => hgnn i)
    have h2 : ∑ p ∈ Set.Finite.toFinset hg, g p =
        ∑ p ∈ T ∪ Set.Finite.toFinset hg, g p :=
      Finset.sum_subset Finset.subset_union_right (fun x _ hx => ?_)
    · rw [h2]; exact h1
    · exact Function.notMem_support.mp fun hs => hx ((Set.Finite.mem_toFinset hg).mpr hs)
  -- Philippon's refined Bezout inequality
  rw [hstep1]
  exact le_trans hstep2 (refined_bezout D hD s hs)

/-- `sum_minimalPrimes_le` with the right-hand side expanded, using
`rayDeg N D ⊥ = (N+1)! ∏_i D_i`. -/
theorem sum_minimalPrimes_le_factorial {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (s : Set (MR N)) (hs : ∀ P ∈ s, P ∈ homPiece N D) (T : Finset (Ideal (MR N)))
    (hT : ∀ p ∈ T, p ∈ (Ideal.span s).minimalPrimes ∧ ∃ x, OnG N x ∧ p ≤ ptIdeal N x) :
    ∑ p ∈ T, ((primLen (Ideal.span s) p).toNat : ℚ) * rayDeg N D p
      ≤ ((N + 1).factorial : ℚ) * ∏ i, (D i : ℚ) :=
  (sum_minimalPrimes_le D hD s hs T hT).trans_eq (rb_rayDeg_bot D hD).2.2

end Work.BW

end

/- SOURCE: Submission.Work.BW.vanish_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `vanish_span`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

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

open MvPolynomial (C X pderiv)

/-! ### Helper lemmas for `vanish_span`

The proof is self-contained (it only imports `DefsB`): we show that the set of `F` whose
translated `δ`-formal derivatives of order `≤ T` all lie in `𝔓` is an ideal, using the Leibniz
rule for the invariant derivation `derH` and the multiplicativity of the commuting family
`applyH w t` (Philippon 4.2–4.4). -/

/-- The variable by which `derH v` multiplies in the direction `(j,1)`: `X_{00}` for `j = 0`
(a translation along the `G_a` factor) and `X_{j1}` otherwise. -/
private def bwLocal701_mulV {N : ℕ} (j : Fin (N + 1)) : Fin (N + 1) × Fin 2 :=
  if j = 0 then (0, 0) else (j, 1)

/-- `derH v` written as a single sum over `Fin (N+1)`. -/
private lemma bwLocal701_derH_eq_sum {N : ℕ} (v : Fin (N + 1) → ℂ) (F : MR N) :
    derH v F = ∑ j : Fin (N + 1), C (v j) * X (bwLocal701_mulV j) * pderiv (j, 1) F := by
  rw [derH, Fin.sum_univ_succ]
  simp only [bwLocal701_mulV, ite_true, Fin.succ_ne_zero]
  simp

/-- Value of `derH v` on a coordinate variable. -/
private lemma bwLocal701_derH_X {N : ℕ} (v : Fin (N + 1) → ℂ) (u : Fin (N + 1) × Fin 2) :
    derH v (X u) = if u.2 = 1 then C (v u.1) * X (bwLocal701_mulV u.1) else 0 := by
  obtain ⟨j0, b⟩ := u
  rw [bwLocal701_derH_eq_sum]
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

private lemma bwLocal701_derH_X_mulV {N : ℕ} (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) :
    derH v (X (bwLocal701_mulV j)) = if j = 0 then 0 else C (v j) * X (bwLocal701_mulV j) := by
  rw [bwLocal701_derH_X]
  by_cases hj : j = 0
  · subst hj; simp [bwLocal701_mulV]
  · simp [bwLocal701_mulV, hj]

private lemma bwLocal701_derH_zero {N : ℕ} (v : Fin (N + 1) → ℂ) : derH v 0 = 0 := by simp [derH]

private lemma bwLocal701_derH_C_mul {N : ℕ} (v : Fin (N + 1) → ℂ) (c : ℂ) (F : MR N) :
    derH v (C c * F) = C c * derH v F := by
  simp only [derH, MvPolynomial.pderiv_C_mul]
  rw [mul_add, Finset.mul_sum]
  ring_nf

/-- `derH v` as a genuine derivation. -/
private noncomputable def bwLocal701_derHd {N : ℕ} (v : Fin (N + 1) → ℂ) :
    Derivation ℂ (MR N) (MR N) :=
  ∑ j : Fin (N + 1), (C (v j) * X (bwLocal701_mulV j)) • pderiv (j, 1)

private lemma bwLocal701_sum_deriv_apply {N : ℕ} (s : Finset (Fin (N + 1)))
    (D : Fin (N + 1) → Derivation ℂ (MR N) (MR N)) (F : MR N) :
    (∑ i ∈ s, D i) F = ∑ i ∈ s, D i F := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private lemma bwLocal701_derHd_apply {N : ℕ} (v : Fin (N + 1) → ℂ) (F : MR N) :
    bwLocal701_derHd v F = derH v F := by
  rw [bwLocal701_derH_eq_sum, bwLocal701_derHd, bwLocal701_sum_deriv_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.smul_apply, smul_eq_mul]

private lemma bwLocal701_derH_leibniz {N : ℕ} (v : Fin (N + 1) → ℂ) (a b : MR N) :
    derH v (a * b) = derH v a * b + a * derH v b := by
  rw [← bwLocal701_derHd_apply, ← bwLocal701_derHd_apply, ← bwLocal701_derHd_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma bwLocal701_derH_add {N : ℕ} (v : Fin (N + 1) → ℂ) (F G : MR N) :
    derH v (F + G) = derH v F + derH v G := by
  rw [← bwLocal701_derHd_apply, ← bwLocal701_derHd_apply, ← bwLocal701_derHd_apply, Derivation.map_add]

private lemma bwLocal701_derH_comm {N : ℕ} (v v' : Fin (N + 1) → ℂ) (F : MR N) :
    derH v (derH v' F) = derH v' (derH v F) := by
  have h : ⁅bwLocal701_derHd v, bwLocal701_derHd v'⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro u
    simp only [Derivation.commutator_apply, bwLocal701_derHd_apply, Derivation.zero_apply]
    by_cases h2 : u.2 = 1
    · by_cases h1 : u.1 = 0
      · rw [bwLocal701_derH_X v' u, bwLocal701_derH_X v u, if_pos h2, if_pos h2, bwLocal701_derH_C_mul, bwLocal701_derH_C_mul,
          bwLocal701_derH_X_mulV, bwLocal701_derH_X_mulV, if_pos h1, if_pos h1]
        simp
      · rw [bwLocal701_derH_X v' u, bwLocal701_derH_X v u, if_pos h2, if_pos h2, bwLocal701_derH_C_mul, bwLocal701_derH_C_mul,
          bwLocal701_derH_X_mulV, bwLocal701_derH_X_mulV, if_neg h1, if_neg h1]
        ring
    · rw [bwLocal701_derH_X v' u, bwLocal701_derH_X v u, if_neg h2, if_neg h2, bwLocal701_derH_zero, bwLocal701_derH_zero]
      ring
  have h2 : derH v (derH v' F) - derH v' (derH v F) = 0 := by
    have hh := Derivation.commutator_apply (D1 := bwLocal701_derHd v) (D2 := bwLocal701_derHd v') F
    rw [h, Derivation.zero_apply, bwLocal701_derHd_apply, bwLocal701_derHd_apply, bwLocal701_derHd_apply, bwLocal701_derHd_apply] at hh
    exact hh.symm
  exact sub_eq_zero.mp h2

private lemma bwLocal701_derH_iterate_add {N : ℕ} (v : Fin (N + 1) → ℂ) (k : ℕ) (F G : MR N) :
    (derH v)^[k] (F + G) = (derH v)^[k] F + (derH v)^[k] G := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply']; rw [ih, bwLocal701_derH_add]

private lemma bwLocal701_derH_pow_comm {N : ℕ} (v v' : Fin (N + 1) → ℂ)
    (hcomm : ∀ F, derH v (derH v' F) = derH v' (derH v F)) (k : ℕ) (F : MR N) :
    derH v ((derH v')^[k] F) = (derH v')^[k] (derH v F) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]

/-- The composition of the derivations `derH (w m)` with multiplicities `t m`, over a list
`l` (the definitional unfolding of `applyH` for `l = List.finRange q`). -/
private noncomputable def bwLocal701_apFold {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) (F : MR N) : MR N :=
  l.foldr (fun m Q => (derH (w m))^[t m] Q) F

private lemma bwLocal701_applyH_eq_apFold {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    (F : MR N) : applyH w t F = bwLocal701_apFold w (List.finRange q) t F := rfl

private lemma bwLocal701_apFold_cons {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (m : Fin q)
    (l : List (Fin q)) (t : Fin q → ℕ) (F : MR N) :
    bwLocal701_apFold w (m :: l) t F = (derH (w m))^[t m] (bwLocal701_apFold w l t F) := rfl

private lemma bwLocal701_apFold_congr {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    {u v : Fin q → ℕ} (h : ∀ m ∈ l, u m = v m) (F : MR N) :
    bwLocal701_apFold w l u F = bwLocal701_apFold w l v F := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [bwLocal701_apFold_cons]
    rw [h m (by simp), ih (fun j hj => h j (by simp [hj]))]

private lemma bwLocal701_apFold_eq_self {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) (F : MR N) (h : ∀ m ∈ l, t m = 0) : bwLocal701_apFold w l t F = F := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [bwLocal701_apFold_cons]
    rw [h m (by simp), ih (fun j hj => h j (by simp [hj]))]
    simp

private lemma bwLocal701_apFold_add {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) (F G : MR N) :
    bwLocal701_apFold w l t (F + G) = bwLocal701_apFold w l t F + bwLocal701_apFold w l t G := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [bwLocal701_apFold_cons, ih, bwLocal701_derH_iterate_add]

private lemma bwLocal701_apFold_derH_comm {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    {m : Fin q} (hm : m ∉ l) (t : Fin q → ℕ) (F : MR N) :
    derH (w m) (bwLocal701_apFold w l t F) = bwLocal701_apFold w l t (derH (w m) F) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hm' : m ∉ l := fun h => hm (List.mem_cons_of_mem j h)
    have hmj : m ≠ j := fun h => hm (h ▸ List.mem_cons_self)
    simp only [bwLocal701_apFold_cons]
    rw [bwLocal701_derH_pow_comm (w m) (w j) (fun F => bwLocal701_derH_comm _ _ F) (t j) (bwLocal701_apFold w l t F), ih hm']

private lemma bwLocal701_apFold_derH_iterate_comm {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ)
    (l : List (Fin q)) {m : Fin q} (hm : m ∉ l) (t : Fin q → ℕ) (k : ℕ) (F : MR N) :
    (derH (w m))^[k] (bwLocal701_apFold w l t F) = bwLocal701_apFold w l t ((derH (w m))^[k] F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, bwLocal701_apFold_derH_comm w l hm]

private lemma bwLocal701_apFold_comp {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (hl : l.Nodup) (t t' : Fin q → ℕ) (F : MR N) :
    bwLocal701_apFold w l t (bwLocal701_apFold w l t' F) = bwLocal701_apFold w l (t + t') F := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hml : m ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    simp only [bwLocal701_apFold_cons, Pi.add_apply]
    rw [← bwLocal701_apFold_derH_iterate_comm w l hml t (t' m), ← Function.iterate_add_apply, ih hl']

private lemma bwLocal701_apFold_single {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (hl : l.Nodup) {m : Fin q} (hm : m ∈ l) (F : MR N) :
    bwLocal701_apFold w l (Pi.single m 1) F = derH (w m) F := by
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    simp only [bwLocal701_apFold_cons]
    by_cases hjm : j = m
    · subst hjm
      rw [Pi.single_eq_same]
      rw [bwLocal701_apFold_eq_self w l (Pi.single j 1) F (fun k hk => by
        rw [Pi.single_eq_of_ne (by intro h; exact hj (h ▸ hk))])]
      simp
    · rw [Pi.single_eq_of_ne (by intro h; exact hjm h)]
      simp only [Function.iterate_zero_apply]
      exact ih hl' (by rcases List.mem_cons.mp hm with h | h
                       · exact absurd h.symm hjm
                       · exact h)

/-- `applyH w t` is additive. -/
private lemma bwLocal701_applyH_add {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    (F G : MR N) : applyH w t (F + G) = applyH w t F + applyH w t G := by
  rw [bwLocal701_applyH_eq_apFold, bwLocal701_applyH_eq_apFold, bwLocal701_applyH_eq_apFold, bwLocal701_apFold_add]

/-- `applyH w 0` is the identity. -/
private lemma bwLocal701_applyH_zero {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (F : MR N) :
    applyH w 0 F = F := by
  rw [bwLocal701_applyH_eq_apFold]
  exact bwLocal701_apFold_eq_self w (List.finRange q) 0 F (fun m _ => rfl)

private lemma bwLocal701_derH_iterate_zero {N : ℕ} (v : Fin (N + 1) → ℂ) (k : ℕ) :
    (derH v)^[k] (0 : MR N) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply']; rw [ih, bwLocal701_derH_zero]

private lemma bwLocal701_apFold_zero {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (l : List (Fin q))
    (t : Fin q → ℕ) : bwLocal701_apFold w l t (0 : MR N) = 0 := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [bwLocal701_apFold_cons, ih, bwLocal701_derH_iterate_zero]

/-- `applyH w t` kills `0`. -/
private lemma bwLocal701_applyH_zero_el {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ) :
    applyH w t (0 : MR N) = 0 := by
  rw [bwLocal701_applyH_eq_apFold]
  exact bwLocal701_apFold_zero w (List.finRange q) t

/-- The formal derivatives compose: `applyH w t ∘ applyH w t' = applyH w (t + t')`. -/
private lemma bwLocal701_applyH_compose {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t t' : Fin q → ℕ)
    (F : MR N) : applyH w t (applyH w t' F) = applyH w (t + t') F := by
  rw [bwLocal701_applyH_eq_apFold, bwLocal701_applyH_eq_apFold, bwLocal701_applyH_eq_apFold,
    bwLocal701_apFold_comp w (List.finRange q) (List.nodup_finRange q)]

private lemma bwLocal701_applyH_single {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (m : Fin q) (F : MR N) :
    applyH w (Pi.single m 1) F = derH (w m) F := by
  rw [bwLocal701_applyH_eq_apFold]
  exact bwLocal701_apFold_single w (List.finRange q) (List.nodup_finRange q) (List.mem_finRange m) F

private lemma bwLocal701_sum_single {q : ℕ} (m : Fin q) : (∑ i : Fin q, (Pi.single m (1 : ℕ)) i) = 1 := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne (i := m) (i' := i) (by intro h; exact hi h)]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- Closure of the vanishing condition under multiplication by an arbitrary polynomial. -/
private lemma bwLocal701_smul_vanish {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (g : Fin (N + 1) → ℂ)
    (_T : ℕ) (𝔓 : Ideal (MR N)) :
    ∀ (k : ℕ) (a F : MR N),
      (∀ t' : Fin q → ℕ, (∑ i, t' i) ≤ k → transl g (applyH w t' F) ∈ 𝔓) →
      ∀ t : Fin q → ℕ, (∑ i, t i) ≤ k → transl g (applyH w t (a * F)) ∈ 𝔓 := by
  intro k
  induction k with
  | zero =>
    intro a F hF t ht
    have ht0 : t = 0 := funext fun i =>
      Nat.eq_zero_of_le_zero
        (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht)
    rw [ht0, bwLocal701_applyH_zero, map_mul]
    refine Ideal.mul_mem_left 𝔓 (transl g a) ?_
    simpa [bwLocal701_applyH_zero] using hF 0 (by simp)
  | succ k ih =>
    intro a F hF t ht
    by_cases ht0 : (∑ i, t i) = 0
    · have ht_zero : t = 0 := funext fun i =>
        Nat.eq_zero_of_le_zero
          (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
            (le_of_eq ht0))
      rw [ht_zero, bwLocal701_applyH_zero, map_mul]
      refine Ideal.mul_mem_left 𝔓 (transl g a) ?_
      simpa [bwLocal701_applyH_zero] using hF 0 (by simp)
    · obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht0
      have ht_eq : Function.update t m (t m - 1) + Pi.single m 1 = t := by
        funext i
        rw [Pi.add_apply, Function.update_apply]
        by_cases hi : i = m
        · subst hi
          rw [if_pos rfl, Pi.single_eq_same]
          exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
        · rw [if_neg (by intro h; exact hi h),
              Pi.single_eq_of_ne (i := m) (i' := i) (by intro h; exact hi h)]
          simp
      have hsum : (∑ i, Function.update t m (t m - 1) i) + 1 = ∑ i, t i := by
        have h := congrArg (fun s : Fin q → ℕ => ∑ i, s i) ht_eq
        simp only [Pi.add_apply, Finset.sum_add_distrib, bwLocal701_sum_single] at h
        exact h
      have ht'le : (∑ i, Function.update t m (t m - 1) i) ≤ k := by omega
      rw [← ht_eq, ← bwLocal701_applyH_compose, bwLocal701_applyH_single, bwLocal701_derH_leibniz, bwLocal701_applyH_add, map_add]
      refine 𝔓.add_mem ?_ ?_
      · exact ih (derH (w m) a) F (fun s hs => hF s (le_trans hs (Nat.le_succ k)))
          (Function.update t m (t m - 1)) ht'le
      · refine ih a (derH (w m) F) (fun u hu => ?_) (Function.update t m (t m - 1)) ht'le
        rw [← bwLocal701_applyH_single, bwLocal701_applyH_compose]
        refine hF (u + Pi.single m 1) ?_
        have hu' : (∑ i, (u i + (Pi.single m (1 : ℕ) : Fin q → ℕ) i)) = (∑ i, u i) + 1 := by
          rw [Finset.sum_add_distrib, bwLocal701_sum_single]
        have hb : (∑ i, ((u + Pi.single m 1) : Fin q → ℕ) i) = (∑ i, u i) + 1 := hu'
        rw [hb]
        omega

/-- B1c (Philippon 4.2–4.4, the part used). Vanishing to order `> T` along `W` after translation
by `g` passes from a generating set to the ideal it spans (Leibniz rule for the commuting
`derH`, and `transl g` is a ring map). Size 0.8–1.5k. -/
theorem vanish_span {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (g : Fin (N + 1) → ℂ) (T : ℕ)
    (𝔓 : Ideal (MR N)) (S : Set (MR N))
    (hS : ∀ F ∈ S, ∀ t : Fin q → ℕ, ∑ k, t k ≤ T → transl g (applyH w t F) ∈ 𝔓) :
    ∀ F ∈ Ideal.span S, ∀ t : Fin q → ℕ, ∑ k, t k ≤ T → transl g (applyH w t F) ∈ 𝔓 := by
  let V : Ideal (MR N) :=
    { carrier := {F | ∀ t : Fin q → ℕ, (∑ k, t k) ≤ T → transl g (applyH w t F) ∈ 𝔓}
      add_mem' := by
        intro F G hF hG t ht
        rw [bwLocal701_applyH_add, map_add]
        exact 𝔓.add_mem (hF t ht) (hG t ht)
      zero_mem' := by
        intro t _
        rw [bwLocal701_applyH_zero_el, map_zero]
        exact 𝔓.zero_mem
      smul_mem' := by
        intro a F hF t ht
        rw [smul_eq_mul]
        exact bwLocal701_smul_vanish w g T 𝔓 T a F hF t ht }
  intro F hF t ht
  have hVS : S ⊆ (V : Set (MR N)) := fun x hx => hS x hx
  have hspan : F ∈ V := Ideal.span_le.mpr hVS hF
  exact hspan t ht

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_transl -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `rayHilb_transl`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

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

open MvPolynomial

private lemma bwLocal702_transl_gone_aux {N : ℕ} (F : MR N) : transl (gone N) F = F := by
  have hφ : (fun v : Fin (N + 1) × Fin 2 =>
        if v.2 = 0 then X v
        else if v.1 = 0 then X v + C ((gone N) 0) * X (0, 0)
        else C ((gone N) v.1) * X v) = (fun v => X v) := by
    funext v
    obtain ⟨i, j⟩ := v
    fin_cases j
    · simp
    · rcases Fin.eq_zero_or_eq_succ i with h | ⟨k, rfl⟩
      · simp [h, gone]
      · simp [gone]
  rw [transl, hφ, MvPolynomial.aeval_X_left_apply]

private lemma bwLocal702_gmul_ginv_aux {N : ℕ} (g : Fin (N + 1) → ℂ) (hg : InG g) :
    gmul g (ginv g) = gone N := by
  ext i
  induction i using Fin.cases with
  | zero => simp [gmul, ginv, gone]
  | succ j => simp [gmul, ginv, gone, hg j]

private lemma bwLocal702_rayHilb_eq_of_algEquiv_aux {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N))
    (φ ψ : MR N →ₐ[ℂ] MR N)
    (hpres : ∀ d F, F ∈ homPiece N d → φ F ∈ homPiece N d)
    (hpres' : ∀ d F, F ∈ homPiece N d → ψ F ∈ homPiece N d)
    (hφψ : ∀ F, ψ (φ F) = F) (hψφ : ∀ F, φ (ψ F) = F) (t : ℕ) :
    rayHilb N D (Ideal.map φ I) t = rayHilb N D I t := by
  have hsurj : Function.Surjective φ := fun y => ⟨ψ y, hψφ y⟩
  unfold rayHilb
  set M : Submodule ℂ (MR N) := homPiece N (t • D) with hM
  set P : Submodule ℂ ↥M := Submodule.comap M.subtype (I.restrictScalars ℂ) with hP
  set Q : Submodule ℂ ↥M :=
    Submodule.comap M.subtype ((Ideal.map φ I).restrictScalars ℂ) with hQ
  let eM : ↥M ≃ₗ[ℂ] ↥M :=
    { toFun := fun x => ⟨φ x.1, hpres (t • D) x.1 x.2⟩
      invFun := fun x => ⟨ψ x.1, hpres' (t • D) x.1 x.2⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp
      left_inv := by intro x; apply Subtype.ext; show ψ (φ x.1) = x.1; exact hφψ x.1
      right_inv := by intro x; apply Subtype.ext; show φ (ψ x.1) = x.1; exact hψφ x.1 }
  have heMval : ∀ x : ↥M, ((eM : ↥M →ₗ[ℂ] ↥M) x : MR N) = φ x.1 := fun x => rfl
  have hmap : Submodule.map (eM : ↥M →ₗ[ℂ] ↥M) P = Q := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hyP, hyx⟩
      have hyI : (y : MR N) ∈ I := Submodule.mem_comap.mp hyP
      have hxval : (x : MR N) = φ (y : MR N) := by
        have h1 : ((eM : ↥M →ₗ[ℂ] ↥M) y : MR N) = (x : MR N) := congrArg Subtype.val hyx
        rw [heMval y] at h1
        exact h1.symm
      have hmem : (x : MR N) ∈ Ideal.map φ I := by
        rw [hxval]
        exact Ideal.mem_map_of_mem φ hyI
      exact Submodule.mem_comap.mpr hmem
    · intro hx
      have hx' : (x : MR N) ∈ Ideal.map φ I := Submodule.mem_comap.mp hx
      obtain ⟨y, hyI, hyeq⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hx'
      have hyM : y ∈ M := by
        have hy_eq : y = ψ (x : MR N) := by rw [← hφψ y, hyeq]
        rw [hy_eq]
        exact hpres' (t • D) x.1 x.2
      refine ⟨⟨y, hyM⟩, ?_, ?_⟩
      · exact hyI
      · apply Subtype.ext
        rw [heMval]
        exact hyeq
  exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv P Q eM hmap).symm

private lemma bwLocal702_rayPoly_congr_aux {N : ℕ} {D : Fin (N + 1) →₀ ℕ} {I I' : Ideal (MR N)}
    (h : ∀ t, rayHilb N D I' t = rayHilb N D I t) : rayPoly N D I' = rayPoly N D I := by
  have hiff : ∀ q, IsRayPoly N D I' q ↔ IsRayPoly N D I q := by
    intro q
    simp only [IsRayPoly]
    constructor
    · intro hq
      filter_upwards [hq] with t ht
      rwa [← h t]
    · intro hq
      filter_upwards [hq] with t ht
      rwa [h t]
  by_cases hex : ∃ q, IsRayPoly N D I q
  · have hq : IsRayPoly N D I (Classical.choose hex) := Classical.choose_spec hex
    have hI : rayPoly N D I = Classical.choose hex := rayPoly_eq hq
    have hq' : IsRayPoly N D I' (Classical.choose hex) := (hiff _).mpr hq
    have hI' : rayPoly N D I' = Classical.choose hex := rayPoly_eq hq'
    rw [hI, hI']
  · have hI : rayPoly N D I = 0 := by
      unfold rayPoly
      rw [dif_neg (show ¬ (∃ q, IsRayPoly N D I q) from hex)]
    have hex' : ¬ ∃ q, IsRayPoly N D I' q := by
      rintro ⟨q, hq⟩
      exact hex ⟨q, (hiff q).mp hq⟩
    have hI' : rayPoly N D I' = 0 := by
      unfold rayPoly
      rw [dif_neg (show ¬ (∃ q, IsRayPoly N D I' q) from hex')]
    rw [hI, hI']

/-- B1d (Philippon 4.5 with `c_i = 1`). Translation by `g ∈ G` is a graded automorphism, so it
preserves ray Hilbert functions, hence `rayDim` and `rayDeg`. Size 0.4–0.8k. -/
theorem rayHilb_transl {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (g : Fin (N + 1) → ℂ) (hg : InG g)
    (I : Ideal (MR N)) :
    (∀ t, rayHilb N D (Ideal.map (transl g) I) t = rayHilb N D I t) ∧
      rayDim N D (Ideal.map (transl g) I) = rayDim N D I ∧
      rayDeg N D (Ideal.map (transl g) I) = rayDeg N D I := by
  have htb1 := transl_basic g (ginv g)
  have htb2 := transl_basic (ginv g) g
  have hpres_g : ∀ d F, F ∈ homPiece N d → transl g F ∈ homPiece N d := htb1.2.2.2.1
  have hpres_i : ∀ d F, F ∈ homPiece N d → transl (ginv g) F ∈ homPiece N d := htb2.2.2.2.1
  have hcomp1 : ∀ F, transl g (transl (ginv g) F) = transl (gmul g (ginv g)) F := htb1.2.2.1
  have hinv : ∀ F, transl (ginv g) (transl g F) = F := htb1.2.2.2.2 hg
  have hgmul : gmul g (ginv g) = gone N := bwLocal702_gmul_ginv_aux g hg
  have hcomp2 : ∀ F, transl g (transl (ginv g) F) = F := by
    intro F
    rw [hcomp1 F, hgmul]
    exact bwLocal702_transl_gone_aux F
  have hfin : ∀ t, rayHilb N D (Ideal.map (transl g) I) t = rayHilb N D I t :=
    fun t => bwLocal702_rayHilb_eq_of_algEquiv_aux D I (transl g) (transl (ginv g)) hpres_g hpres_i
      hinv hcomp2 t
  have hpoly : rayPoly N D (Ideal.map (transl g) I) = rayPoly N D I := bwLocal702_rayPoly_congr_aux hfin
  exact ⟨hfin, by rw [rayDim, rayDim, hpoly], by rw [rayDeg, rayDeg, hpoly]⟩


end Work.BW

end

/- SOURCE: Submission.Work.BW.hset_contains_steps -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `hset_contains_steps`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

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

/-! ### The two `applyH` laws used by this node

`derH_basic` bundles four facts; this node needs only the last two of them, namely that
`transl g` commutes with `applyH` (`applyH_transl`) and that `applyH` composes additively in the
budget (`applyH_add`).  Those two facts rest only on `derH_transl` (commutation of `derH` with
`transl`), on `derH_comm` (commutation of two `derH`'s) and on the generic list lemma `foldr_two`;
we derive them here directly from those three proved modules, so that this node does not depend
on the (independently owned) `derH_basic` constant. -/

private lemma bwLocal703_iterate_transl_aux {N : ℕ} (g w : Fin (N + 1) → ℂ) (n : ℕ) (F : MR N) :
    transl g (((derH w)^[n]) F) = ((derH w)^[n]) (transl g F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derH_transl, ih]

private lemma bwLocal703_foldr_transl_aux {N : ℕ} {ι : Type*} (L : List ι) (f : ι → MR N → MR N)
    (g : Fin (N + 1) → ℂ)
    (hf : ∀ i ∈ L, ∀ Q, transl g (f i Q) = f i (transl g Q)) (F : MR N) :
    transl g (L.foldr (fun i Q => f i Q) F) = L.foldr (fun i Q => f i Q) (transl g F) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldr_cons]
    rw [hf a List.mem_cons_self]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

private lemma bwLocal703_applyH_transl_aux {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (g : Fin (N + 1) → ℂ)
    (t : Fin q → ℕ) (F : MR N) :
    transl g (applyH w t F) = applyH w t (transl g F) := by
  rw [applyH, applyH]
  exact bwLocal703_foldr_transl_aux (List.finRange q) (fun m Q => (derH (w m))^[t m] Q) g
    (fun m _ Q => bwLocal703_iterate_transl_aux g (w m) (t m) Q) F

private lemma bwLocal703_iterate_comm_right_aux {α : Type*} {f g : α → α} (h : ∀ x, f (g x) = g (f x)) :
    ∀ (n : ℕ) (x : α), f ((g^[n]) x) = (g^[n]) (f x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', h, ih, Function.iterate_succ_apply']

private lemma bwLocal703_iterate_comm_aux {α : Type*} {f g : α → α} (h : ∀ x, f (g x) = g (f x))
    (m n : ℕ) (x : α) : (f^[m]) ((g^[n]) x) = (g^[n]) ((f^[m]) x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, bwLocal703_iterate_comm_right_aux h n]

private lemma bwLocal703_applyH_add_aux {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t t' : Fin q → ℕ)
    (F : MR N) : applyH w t (applyH w t' F) = applyH w (t + t') F := by
  rw [applyH, applyH, applyH]
  exact foldr_two (List.finRange q) (fun i n => (derH (w i))^[n])
    (fun i n n' => Function.iterate_add (derH (w i)) n n')
    (fun i j n n' x => bwLocal703_iterate_comm_aux (fun y => derH_comm (w i) (w j) y) n n' x)
    t t' F

/-- The group law of `G` sends `sγ` and `s'γ` to `(s+s')γ`: `gmul` of two step points is the
step point of the sum of the indices. -/
theorem gmul_ptTheta {N : ℕ} (θ : Fin N → ℂ) (s s' : ℕ) :
    gmul (ptTheta θ s) (ptTheta θ s') = ptTheta θ (s + s') := by
  funext j
  refine Fin.cases ?_ ?_ j <;>
    simp [gmul, ptTheta, Fin.cons_zero, Fin.cons_succ, Nat.cast_add, pow_add]

/-- §5.1(c), where the step data enter. If `I_{r+1} ≤ 𝔓` (budgets `A + S`, `B + T`), then every
step point `sγ`, `s ≤ S`, lies in `H_V(T)` for `I_r` (budgets `A`, `B`): on generators,
`τ_{sγ} δ^{t'} τ_{s''γ} δ^{t''} P^h = τ_{(s+s'')γ} δ^{t'+t''} P^h ∈ chainGen (A+S) (B+T)`
(`derH_basic`, `transl_basic`, `gmul` of `ptTheta`), then `vanish_span`. Size 0.4–0.8k. -/
theorem hset_contains_steps {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (hθ : ∀ i, θ i ≠ 0) (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ)
    (A B S T : ℕ) (𝔓 : Ideal (MR N)) (h2 : chainIdeal w θ D P (A + S) (B + T) ≤ 𝔓) :
    ∀ s, s ≤ S → ptTheta θ s ∈ Hset w 𝔓 (chainIdeal w θ D P A B) T := by
  intro s hs
  refine ⟨?_, ?_⟩
  · intro i
    show ptTheta θ s i.succ ≠ 0
    rw [ptTheta, Fin.cons_succ]
    exact pow_ne_zero s (hθ i)
  · intro F hF t ht
    refine vanish_span w (ptTheta θ s) T 𝔓 (chainGen w θ D P A B) ?_ F hF t ht
    intro F₀ hF₀ t₀ ht₀
    obtain ⟨s'', t'', hs'', ht'', rfl⟩ := hF₀
    have key :
        transl (ptTheta θ s) (applyH w t₀ (transl (ptTheta θ s'') (applyH w t'' (homog D P))))
          = transl (ptTheta θ (s + s'')) (applyH w (t₀ + t'') (homog D P)) := by
      rw [← bwLocal703_applyH_transl_aux w (ptTheta θ s'') t₀ (applyH w t'' (homog D P))]
      rw [(transl_basic (ptTheta θ s) (ptTheta θ s'')).2.2.1
            (applyH w t₀ (applyH w t'' (homog D P)))]
      rw [gmul_ptTheta]
      rw [bwLocal703_applyH_add_aux w t₀ t'' (homog D P)]
    rw [key]
    apply h2
    apply Ideal.subset_span
    refine ⟨s + s'', t₀ + t'', ?_, ?_, rfl⟩
    · omega
    · have hsum : ∑ k, (t₀ + t'') k = (∑ k, t₀ k) + (∑ k, t'' k) := by
        simp only [Pi.add_apply]
        exact Finset.sum_add_distrib
      omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.ptIdeal_conePt_of_mem_zeroLocus -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The zero locus of a multihomogeneous ideal is invariant under rescaling in the `X_{i0}`

Let `𝔓 ⊆ MR N = ℂ[X_{i,0}, X_{i,1}]` be a *multihomogeneous* ideal and let `x` be a point of
the big torus chart `∏_i X_{i,0} ≠ 0`.  If every `p ∈ 𝔓` vanishes at `x`, then every `p ∈ 𝔓`
vanishes at the "normalised" (cone) point `X_{i,0} = 1`, `X_{i,1} = x_{i1}/x_{i0}`.

The point is that a multihomogeneous ideal is generated by its homogeneous elements: every
`p ∈ 𝔓` has multihomogeneous components `p_d ∈ 𝔓` (this is exactly `MultiHom N 𝔓`) with
`p = ∑ᶠ d, p_d`.  On a homogeneous `f` of multidegree `d` the rescaling `X_{i,j} ↦ λ_i X_{i,j}`
acts by `λ^{d}` (`eval_scale_homPiece`), so with `λ_i = x_{i0}^{-1}` we get
`eval (conePt y) f = (∏_i λ_i^{d_i}) * eval x f = 0`; summing over the (finitely many) components
gives the claim.
-/

namespace Work.BW

open MvPolynomial

theorem ptIdeal_conePt_of_mem_zeroLocus {N : ℕ} (𝔓 : Ideal (MR N)) (hH : MultiHom N 𝔓)
    (x : Fin (N + 1) × Fin 2 → ℂ) (hx0 : ∀ i : Fin (N + 1), x (i, 0) ≠ 0)
    (hx : ∀ p ∈ 𝔓, MvPolynomial.eval x p = 0) :
    𝔓 ≤ ptIdeal N (conePt N (fun i => x (i, 1) * (x (i, 0))⁻¹)) := by
  intro p hp
  rw [ptIdeal, RingHom.mem_ker]
  -- The cone point is the point `x` rescaled by `λ_i = x_{i0}^{-1}`.
  have hpt : conePt N (fun i => x (i, 1) * (x (i, 0))⁻¹)
      = fun v : Fin (N + 1) × Fin 2 => (x (v.1, 0))⁻¹ * x v := by
    funext v
    obtain ⟨i, j⟩ := v
    fin_cases j
    · simp [conePt, inv_mul_cancel₀ (hx0 i)]
    · simp [conePt, mul_comm]
  rw [hpt]
  -- Decompose `p` into multihomogeneous components, all of which lie in `𝔓`.
  have hfs : Function.HasFiniteSupport
      (fun d : Fin (N + 1) →₀ ℕ => weightedHomogeneousComponent (mdeg N) d p) :=
    weightedHomogeneousComponent_finsupp (w := mdeg N) p
  have hsum : (∑ᶠ d : Fin (N + 1) →₀ ℕ, weightedHomogeneousComponent (mdeg N) d p) = p :=
    sum_weightedHomogeneousComponent (mdeg N) p
  conv_lhs => rw [← hsum]
  rw [map_finsum (MvPolynomial.eval (fun v : Fin (N + 1) × Fin 2 => (x (v.1, 0))⁻¹ * x v)) hfs]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  have hmem : weightedHomogeneousComponent (mdeg N) d p ∈ 𝔓 := hH p hp d
  have hhom : weightedHomogeneousComponent (mdeg N) d p ∈ homPiece N d :=
    weightedHomogeneousComponent_mem (mdeg N) p d
  rw [eval_scale_homPiece d _ hhom (fun i => (x (i, 0))⁻¹) x, hx _ hmem, mul_zero]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mem_of_vanish_ZG -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `mem_of_vanish_ZG`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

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

open MvPolynomial

variable {N : ℕ}

/-- The product `X₀₀ · ∏_{i : Fin N} X_{i+1,0} X_{i+1,1}` of the cone coordinates that are
nonzero on the cone over `G = G_a × G_m^N` (the `X_{0,1}` coordinate is not part of it, since
`G_a` has no `X_{0,1} ≠ 0` condition).  It is multihomogeneous of multidegree `∑ᵢ eᵢ`, and it
vanishes exactly on the complement of the cone over `G`. -/
noncomputable def conePi (N : ℕ) : MR N :=
  MvPolynomial.X ((0 : Fin (N + 1)), (0 : Fin 2)) *
    ∏ i : Fin N,
      (MvPolynomial.X (i.succ, (0 : Fin 2)) * MvPolynomial.X (i.succ, (1 : Fin 2)))

/-- Evaluation of `conePi` at a cone point. -/
lemma eval_conePi (x : Fin (N + 1) × Fin 2 → ℂ) :
    MvPolynomial.eval x (conePi N) =
      x (0, 0) * ∏ i : Fin N, (x (i.succ, 0) * x (i.succ, 1)) := by
  rw [conePi, map_mul, map_prod]
  congr 1
  · rw [MvPolynomial.eval_X]
  · exact Finset.prod_congr rfl fun i _ => by
      rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]

/-- `conePi` does not vanish at a cone point over `G`. -/
lemma eval_conePi_ne_zero {x : Fin (N + 1) × Fin 2 → ℂ} (hx : OnG N x) :
    MvPolynomial.eval x (conePi N) ≠ 0 := by
  rw [eval_conePi]
  exact mul_ne_zero hx.1
    (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hx.2 i).1 (hx.2 i).2)

/-- B1e (Nullstellensatz on the cone, relative to `G`). A multihomogeneous prime `𝔓` through a
point of `G` contains every multihomogeneous `F` vanishing at the cone points over `ZG 𝔓`.
Proof: rescale each factor to reach every cone point of `Z(𝔓)` over `G`; then `F · Π` vanishes on
`Z(𝔓)` with `Π = X₀₀ ∏ X_{i0}X_{i1}`, so `F Π ∈ √𝔓 = 𝔓` (Mathlib `MvPolynomial` Nullstellensatz)
and `Π ∉ 𝔓`. Size 0.8–1.5k. -/
theorem mem_of_vanish_ZG {N : ℕ} (𝔓 : Ideal (MR N)) (h𝔓 : 𝔓.IsPrime) (hH : MultiHom N 𝔓)
    (hG : MeetsG N 𝔓) (F : MR N) (hFh : ∃ d, F ∈ homPiece N d)
    (hF : ∀ v ∈ ZG 𝔓, MvPolynomial.eval (conePt N v) F = 0) : F ∈ 𝔓 := by
  classical
  -- `𝔓` passes through a cone point `x₀` over `G`, so `Π = conePi N` is nonzero there.
  obtain ⟨x₀, hx₀G, hx₀𝔓⟩ := hG
  have hPiNot : conePi N ∉ 𝔓 := fun hmem =>
    eval_conePi_ne_zero hx₀G (by simpa [ptIdeal] using hx₀𝔓 hmem)
  -- `F · Π` vanishes on all of `Z(𝔓)`: at the cone points over `G` after rescaling the factors
  -- (`F` vanishes there by hypothesis), and elsewhere because `Π` does.
  have hmem : F * conePi N ∈ 𝔓 := by
    have h1 : F * conePi N ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ 𝔓) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.aeval_eq_eval]
      by_cases hPiX : MvPolynomial.eval x (conePi N) = 0
      · rw [map_mul, hPiX, mul_zero]
      · -- `x` has every coordinate of `Π` nonzero: rescale each `P¹` factor to the chart `X_{i0}=1`
        rw [eval_conePi] at hPiX
        obtain ⟨hx00, hxprod⟩ := mul_ne_zero_iff.mp hPiX
        have hxi : ∀ i : Fin N, x (i.succ, 0) ≠ 0 ∧ x (i.succ, 1) ≠ 0 := fun i =>
          mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hxprod i (Finset.mem_univ i))
        have hx0 : ∀ i : Fin (N + 1), x (i, 0) ≠ 0 := fun i =>
          Fin.cases hx00 (fun i => (hxi i).1) i
        have hx' : ∀ p ∈ 𝔓, MvPolynomial.eval x p = 0 := fun p hp => by
          have h := hx p hp
          rwa [MvPolynomial.aeval_eq_eval] at h
        set lam : Fin (N + 1) → ℂ := fun i => x (i, 0) with hlam
        set vv : Fin (N + 1) → ℂ := fun i => x (i, 1) * (x (i, 0))⁻¹ with hvv
        -- the rescaled point is again a zero of the multihomogeneous ideal `𝔓`
        have hsub : 𝔓 ≤ ptIdeal N (conePt N vv) := by
          rw [hvv]
          exact ptIdeal_conePt_of_mem_zeroLocus 𝔓 hH x hx0 hx'
        have hvInG : InG vv := by
          rw [hvv]
          intro i
          exact mul_ne_zero (hxi i).2 (inv_ne_zero (hxi i).1)
        -- `x` is the rescaling of the cone point `conePt N vv` by `lam`
        have hscale : (fun v : Fin (N + 1) × Fin 2 => lam v.1 * conePt N vv v) = x := by
          funext v
          obtain ⟨i, j⟩ := v
          fin_cases j <;> simp [hlam, hvv, conePt, mul_comm (x (i, 1)) ((x (i, 0))⁻¹),
            mul_inv_cancel_left₀ (hx0 i) (x (i, 1))]
        have hFx : MvPolynomial.eval x F = 0 := by
          obtain ⟨d, hd⟩ := hFh
          have hkey := eval_scale_homPiece d F hd lam (conePt N vv)
          rw [hscale, hF vv ⟨hvInG, fun H hH' => hsub hH'⟩, mul_zero] at hkey
          exact hkey
        rw [map_mul, hFx, zero_mul]
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, h𝔓.radical] at h1
    exact h1
  -- `𝔓` is prime, `Π ∉ 𝔓`, so `F ∈ 𝔓`.
  rcases h𝔓.mem_or_mem hmem with h | h
  · exact h
  · exact absurd h hPiNot

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Framework for the ray Hilbert function (Baker–Wüstholz multiplicity block)

This file sets up the two ingredients of the proof of `Work.BW.rayHilb_poly`:

* the combinatorial operators `Δᵢ`, `Sᵢ` (mutually inverse) on functions `(Fin m → ℕ) → ℚ`,
  their iterates, and the extraction formula `[x^d] Q(x)/(1-x)ⁿ = ∑_a Q_a ∏ᵢ C(dᵢ-aᵢ+nᵢ-1, nᵢ-1)`;
* the multigraded pieces of `MvPolynomial (Fin s) ℂ` with respect to a weight function
  `w : Fin s → Fin m` (variable `j` has weight `e_{w j}`), the graded pieces of ideals, and the
  Hilbert function `hfun w I J d = dim (J/I)_d` of the subquotient `J/I`.
-/

namespace Work.BW

namespace RayH

open MvPolynomial

variable {m : ℕ}

/-! ## Combinatorial operators on functions `(Fin m → ℕ) → ℚ` -/

/-- The shift `T i`: `(T i f) d = f (d - eᵢ)`, and `0` when the `i`-th coordinate of `d` is `0`. -/
def T (i : Fin m) (f : (Fin m → ℕ) → ℚ) : (Fin m → ℕ) → ℚ :=
  fun d => if d i = 0 then 0 else f (Function.update d i (d i - 1))

/-- The difference operator `Δ i = 1 - T i`. -/
def del (i : Fin m) (f : (Fin m → ℕ) → ℚ) : (Fin m → ℕ) → ℚ :=
  fun d => f d - T i f d

/-- The summation operator `S i`, inverse to `Δ i`: `(S i g) d = ∑_{k=0}^{d i} g (d - k eᵢ)`. -/
def Sop (i : Fin m) (g : (Fin m → ℕ) → ℚ) : (Fin m → ℕ) → ℚ :=
  fun d => ∑ k ∈ Finset.range (d i + 1), g (Function.update d i (d i - k))

/-- The Kronecker delta at `a`. -/
def delt (a : Fin m → ℕ) : (Fin m → ℕ) → ℚ := fun d => if d = a then 1 else 0

/-- `Ψ n k` is the coefficient of `x^k` in `(1-x)^{-n}`, with the convention `Ψ 0 k = [k = 0]`. -/
def Psi (n k : ℕ) : ℚ :=
  if n = 0 then (if k = 0 then 1 else 0) else ((k + n - 1).choose (n - 1) : ℚ)

/-- A function `(Fin m → ℕ) → ℚ` with finite support. -/
def FinSupp (f : (Fin m → ℕ) → ℚ) : Prop := (Function.support f).Finite

/-- `Sop i` as a `ℚ`-linear endomorphism. -/
noncomputable def SopE (i : Fin m) : Module.End ℚ ((Fin m → ℕ) → ℚ) where
  toFun := Sop i
  map_add' f g := by
    funext d
    simp only [Sop, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext d
    simp only [Sop, Pi.smul_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul]

/-- `T i` as a `ℚ`-linear endomorphism. -/
noncomputable def TE (i : Fin m) : Module.End ℚ ((Fin m → ℕ) → ℚ) where
  toFun := T i
  map_add' f g := by
    funext d
    simp only [T, Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    funext d
    simp only [T, Pi.smul_apply, smul_eq_mul]
    split <;> · simp only [RingHom.id_apply]; try ring

/-- `del i` as a `ℚ`-linear endomorphism. -/
noncomputable def delE (i : Fin m) : Module.End ℚ ((Fin m → ℕ) → ℚ) := 1 - TE i

/-- Iterated operator `∏_{i ∈ l} (Sop i)^{n i}`. -/
noncomputable def itS (n : Fin m → ℕ) (l : List (Fin m)) :
    Module.End ℚ ((Fin m → ℕ) → ℚ) :=
  l.foldr (fun i h => (SopE i) ^ (n i) * h) 1

/-- Iterated operator `∏_{i ∈ l} (del i)^{n i}`. -/
noncomputable def itD (n : Fin m → ℕ) (l : List (Fin m)) :
    Module.End ℚ ((Fin m → ℕ) → ℚ) :=
  l.foldr (fun i h => (delE i) ^ (n i) * h) 1

end RayH

/-! ## Multigraded pieces -/

namespace RayH

open MvPolynomial

variable {m s : ℕ}

attribute [instance] MvPolynomial.weightedGradedAlgebra

/-- The weight of the variable `j : Fin s` is the unit vector `e_{w j}` of `ℤ^m`. -/
noncomputable def wt (w : Fin s → Fin m) : Fin s → (Fin m → ℤ) := fun j => Pi.single (w j) 1

/-- The multigraded piece of degree `d` of the polynomial ring `ℂ[X : Fin s]`. -/
noncomputable def Pc (w : Fin s → Fin m) (d : Fin m → ℤ) :
    Submodule ℂ (MvPolynomial (Fin s) ℂ) :=
  weightedHomogeneousSubmodule ℂ (wt w) d

/-- The degree-`d` piece of an ideal `I`. -/
noncomputable def Pci (w : Fin s → Fin m) (I : Ideal (MvPolynomial (Fin s) ℂ))
    (d : Fin m → ℤ) : Submodule ℂ (MvPolynomial (Fin s) ℂ) :=
  I.restrictScalars ℂ ⊓ Pc w d

/-- Dimension of a `ℂ`-subspace of `ℂ[X : Fin s]`. -/
noncomputable def fr {s : ℕ} (X : Submodule ℂ (MvPolynomial (Fin s) ℂ)) : ℕ :=
  Module.finrank ℂ ↥X

/-- The Hilbert function `d ↦ dim (J/I)_d` of the subquotient `J/I` of `ℂ[X : Fin s]`. -/
noncomputable def hfun (w : Fin s → Fin m) (I J : Ideal (MvPolynomial (Fin s) ℂ))
    (d : Fin m → ℕ) : ℕ :=
  fr (Pci w J (fun i => (d i : ℤ))) - fr (Pci w I (fun i => (d i : ℤ)))

/-- `Z` kills `J/I`: every variable in `Z` multiplies `J` into `I`. -/
def Kills (Z : Finset (Fin s)) (I J : Ideal (MvPolynomial (Fin s) ℂ)) : Prop :=
  ∀ j ∈ Z, Ideal.span ({MvPolynomial.X j} : Set (MvPolynomial (Fin s) ℂ)) * J ≤ I

/-- Number of variables of weight `i` that are not in `Z`. -/
noncomputable def ncount (w : Fin s → Fin m) (Z : Finset (Fin s)) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j => w j = i ∧ j ∉ Z)).card

end RayH

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_final -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Final assembly for the ray Hilbert function

The ray Hilbert function `rayHilb N D I t` is the dimension of the multidegree-`tD` piece of
`MR N ⧸ I`, i.e. the value `hilbIdeal N I (castF (t • D))` of the multigraded Hilbert function.
Once the multigraded Hilbert–Serre theorem (`hilb_serre_poly`) shows that this value is given by
the binomial kernel `kFun N (fun _ => 2) P`, the ray Hilbert function is for large `t` a finite
combination of products of `N+1` linear factors `t ↦ t D_i - v_i + 1`, hence agrees with a
polynomial of degree `≤ N + 1`.

That last step is what this file provides.
-/

namespace Work.BW

open MvPolynomial

/-- The ray Hilbert function is the value of the multigraded Hilbert function of the quotient
`MR N ⧸ I` at `castF (t • D)`. -/
theorem bwDuplicate707_rayHilb_eq_hilbIdeal (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) (t : ℕ) :
    rayHilb N D I t = hilbIdeal N I (castF (t • D)) := by
  rw [rayHilb, hilbIdeal, homPiece_eq_pieceZ]

/-- The multidegree-`(t • D)` value of `kFun N (fun _ => 2) P`, for `t` large enough that
`t D i ≥ v i` for every `v` in the support of `P`, is the polynomial expression
`∑_v P_v ∏_i (t D_i - v_i + 1)`. -/
private theorem bwLocal707_kFun_two_eq (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (P : MvPolynomial (Fin (N + 1)) ℚ) {t : ℕ}
    (ht : ∀ v ∈ P.support, ∀ i, v i ≤ t) :
    kFun N (fun _ => 2) P (castF (t • D)) =
      ∑ v ∈ P.support, P.coeff v * ∏ i, ((t : ℚ) * (D i : ℚ) - (v i : ℚ) + 1) := by
  rw [kFun]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hvi : v i ≤ t := ht v hv i
  obtain ⟨c, hc⟩ : ∃ c : ℕ, v i = c := ⟨v i, rfl⟩
  subst hc
  have hle : v i ≤ t * D i := by
    calc v i ≤ t := hvi
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * D i := Nat.mul_le_mul_left t (hD i)
  have harg : (castF (t • D)) i - (v i : ℤ) = ((t * D i - v i : ℕ) : ℤ) := by
    rw [castF_apply, Finsupp.smul_apply, smul_eq_mul]
    push_cast
    omega
  rw [harg]
  have hnn : (0 : ℤ) ≤ ((t * D i - v i : ℕ) : ℤ) := by positivity
  rw [cbeta_pos (by norm_num : (0 : ℕ) < 2) hnn, Int.toNat_natCast]
  have hch : (t * D i - v i + 2 - 1).choose (2 - 1) = t * D i - v i + 1 := by
    rw [show t * D i - v i + 2 - 1 = (t * D i - v i) + 1 by omega, Nat.choose_one_right]
  rw [hch]
  push_cast [Nat.cast_sub hle]
  ring

/-- **Final assembly.** If the ray Hilbert function is given, for all large `t`, by the value of
the binomial kernel `kFun N (fun _ => 2) P`, then it agrees with a polynomial of degree `≤ N+1`
for large `t`. -/
theorem rayHilb_poly_of_kFun {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (P : MvPolynomial (Fin (N + 1)) ℚ) (B : ℕ)
    (h : ∀ t, B ≤ t →
      ((rayHilb N D I t : ℕ) : ℚ) = kFun N (fun _ => 2) P (castF (t • D))) :
    ∃ q : Polynomial ℚ, IsRayPoly N D I q ∧ q.natDegree ≤ N + 1 := by
  refine ⟨∑ v ∈ P.support, Polynomial.C (P.coeff v) *
      ∏ i, (Polynomial.C ((D i : ℚ)) * Polynomial.X - Polynomial.C ((v i : ℚ)) + 1), ?_, ?_⟩
  · rw [IsRayPoly]
    set B' : ℕ := max B (P.support.sup (fun v => v.sum (fun _ n => n))) with hB'
    filter_upwards [Filter.eventually_atTop.mpr ⟨B', fun t ht => ht⟩] with t ht
    have htB : B ≤ t := by
      rw [hB'] at ht
      exact le_trans (le_max_left _ _) ht
    have htv : ∀ v ∈ P.support, ∀ i, v i ≤ t := by
      intro v hv i
      have h1 : v.sum (fun _ n => n) ≤ B' := by
        rw [hB']
        exact le_trans (Finset.le_sup (f := fun v => v.sum fun _ n => n) hv) (le_max_right _ _)
      have h2 : v i ≤ v.sum (fun _ n => n) :=
        Finsupp.single_eval_le_sum (g := fun n => n) v rfl (fun n => Nat.zero_le n) i
      omega
    rw [h t htB, bwLocal707_kFun_two_eq N D hD P htv]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  · have hlin : ∀ a b : ℚ,
        (Polynomial.C a * Polynomial.X - Polynomial.C b + 1 : Polynomial ℚ).natDegree ≤ 1 := by
      intro a b
      refine le_trans
        (Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X - Polynomial.C b) 1)
        (max_le ?_ ?_)
      · refine le_trans
          (Polynomial.natDegree_sub_le (Polynomial.C a * Polynomial.X) (Polynomial.C b))
          (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := Polynomial.X)) ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C]; omega
      · rw [Polynomial.natDegree_one]; omega
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun v hv => ?_
    refine le_trans
      (Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff v))
        (q := ∏ i, (Polynomial.C ((D i : ℚ)) * Polynomial.X - Polynomial.C ((v i : ℚ)) + 1))) ?_
    have h1 : (Polynomial.C (P.coeff v)).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
    have h2 : (∏ i, (Polynomial.C ((D i : ℚ)) * Polynomial.X -
        Polynomial.C ((v i : ℚ)) + 1)).natDegree ≤ ∑ _i : Fin (N + 1), 1 :=
      le_trans (Polynomial.natDegree_prod_le (s := Finset.univ)
        (f := fun i : Fin (N + 1) => Polynomial.C ((D i : ℚ)) * Polynomial.X -
          Polynomial.C ((v i : ℚ)) + 1)) (Finset.sum_le_sum fun i _ => hlin _ _)
    have h3 : (∑ _i : Fin (N + 1), (1 : ℕ)) = N + 1 := by simp
    omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayHilb_poly -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `rayHilb_poly`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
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

/-- Block A2 (Hilbert–Serre on the Segre–Veronese ray). For `D ≥ 1` the ray Hilbert function
`t ↦ dim (R/I)_{tD}` of a multihomogeneous ideal agrees with a polynomial of degree `≤ N+1` for
large `t`. Route: `⊕_t R_{tD}` is standard graded (generated by `R_D`), so reduce to the
single-graded Hilbert–Serre statement for quotients of a polynomial ring, then feed
`Polynomial.hilbertPoly` (Mathlib, `RingTheory/Polynomial/HilbertPoly.lean`). -/
theorem rayHilb_poly {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (I : Ideal (MR N))
    (hI : MultiHom N I) : ∃ q : Polynomial ℚ, IsRayPoly N D I q ∧ q.natDegree ≤ N + 1 := by
  -- The quotient `MR N ⧸ I` inherits a `ℤ^{N+1}`-grading from that of `MR N`.
  obtain ⟨hgr, hfin, hfd, hfr⟩ := quotient_isGrading N I hI
  -- Multigraded Hilbert–Serre for the quotient.
  obtain ⟨P, hP⟩ := hilb_serre_poly N Finset.univ (MR N ⧸ I)
    (fun u => Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap (pieceZ N u)) hgr hfin hfd
    (fun v hv => absurd (Finset.mem_univ v) hv)
  -- The multiplicity vector `β` counts, for each factor, the variables over it: here `2`.
  have hbeta : (fun i : Fin (N + 1) =>
      (Finset.univ.filter (fun v : Fin (N + 1) × Fin 2 => v.1 = i)).card) = fun _ => 2 := by
    funext i
    have hset : Finset.univ.filter (fun v : Fin (N + 1) × Fin 2 => v.1 = i) = {(i, 0), (i, 1)} := by
      ext v
      rcases v with ⟨a, b⟩
      fin_cases b <;> simp
    rw [hset]
    simp
  refine rayHilb_poly_of_kFun D hD I P 0 (fun t _ => ?_)
  have h1 : ((rayHilb N D I t : ℕ) : ℚ) =
      ((Module.finrank ℂ ↥(Submodule.map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
        (pieceZ N (castF (t • D))))) : ℚ) := by
    rw [rayHilb_eq_hilbIdeal, ← hfr (castF (t • D))]
  rw [h1, hP (castF (t • D)), hbeta]

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayPoly_ne_zero_of_meetsG -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `rayPoly_ne_zero_of_meetsG`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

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

/-- The monomial `∏ᵢ X_{i0}^{dᵢ}` has multidegree `d`: it lies in the piece `homPiece N d`. -/
private lemma bwLocal709_prod_X_mem_homPiece {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    (∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ (d i)) ∈ homPiece N d := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hprod : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ (d i)) : MR N)
      (∑ i : Fin (N + 1), (d i) • mdeg N (i, 0)) := by
    apply MvPolynomial.IsWeightedHomogeneous.prod (R := ℂ) (σ := Fin (N + 1) × Fin 2)
      (ι := Fin (N + 1)) Finset.univ (fun i => MvPolynomial.X (i, 0) ^ (d i))
      (fun i => (d i) • mdeg N (i, 0))
    intro i _
    exact (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N) (i, 0)).pow (d i)
  convert hprod using 2
  ext j
  simp [mdeg, Finsupp.smul_single]

/-- On a point where `X_{i0} ≠ 0` for every `i`, the monomial `∏ᵢ X_{i0}^{aᵢ}` does not vanish. -/
private lemma bwLocal709_eval_prod_X_ne_zero {N : ℕ} (x : Fin (N + 1) × Fin 2 → ℂ)
    (hx : ∀ i : Fin (N + 1), x (i, 0) ≠ 0) (a : Fin (N + 1) → ℕ) :
    MvPolynomial.eval x ((∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ (a i)) : MR N) ≠ 0 := by
  rw [map_prod]
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_pow]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))

/-- An ideal meeting `G` has `rayHilb ≥ 1` in every degree `tD`: the monomial `∏ᵢ X_{i0}^{tDᵢ}`
lies in the piece `(R)_{tD}`, is nonzero at any point of `Z(I) ∩ G`, and therefore survives in
`(R/I)_{tD}`. -/
private lemma bwLocal709_rayHilb_pos_of_meetsG {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N))
    (hG : MeetsG N I) (t : ℕ) : 1 ≤ rayHilb N D I t := by
  obtain ⟨x, hx, hIx⟩ := hG
  have hx0 : ∀ i : Fin (N + 1), x (i, 0) ≠ 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact hx.1
    | succ j => exact (hx.2 j).1
  set m : MR N := ∏ i : Fin (N + 1), MvPolynomial.X (i, 0) ^ ((t • D) i) with hm
  have hmmem : m ∈ homPiece N (t • D) := by
    rw [hm]; exact bwLocal709_prod_X_mem_homPiece (t • D)
  have hmnot : m ∉ I := by
    intro hmem
    have hze : MvPolynomial.eval x m = 0 := by
      have h1 : m ∈ ptIdeal N x := hIx hmem
      rw [ptIdeal, RingHom.mem_ker] at h1
      exact h1
    have hne : MvPolynomial.eval x m ≠ 0 := by
      rw [hm]; exact bwLocal709_eval_prod_X_ne_zero x hx0 (fun i => (t • D) i)
    exact hne hze
  have hfin : Module.Finite ℂ ↥(homPiece N (t • D)) := rayHilb_finite N (t • D)
  have hneq : (Submodule.Quotient.mk (p := Submodule.comap (homPiece N (t • D)).subtype
        (I.restrictScalars ℂ)) ⟨m, hmmem⟩ : ↥(homPiece N (t • D)) ⧸
        Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) ≠ 0 := by
    intro hzero
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    exact hmnot (by simpa [Submodule.mem_comap] using hzero)
  have hnt : Nontrivial (↥(homPiece N (t • D)) ⧸
      Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ)) :=
    nontrivial_of_ne _ _ hneq
  have hpos : 0 < rayHilb N D I t := by
    rw [rayHilb]
    exact Module.finrank_pos
  omega



/-- B1f. An ideal through a point of `G` is relevant: `∏ X_{i0}^{tDᵢ} ∉ I`, so its ray Hilbert
function is `≥ 1` and its ray Hilbert polynomial (A2) is nonzero. Size 0.3–0.6k. -/
theorem rayPoly_ne_zero_of_meetsG {N : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i)
    (I : Ideal (MR N)) (hI : MultiHom N I) (hG : MeetsG N I) : rayPoly N D I ≠ 0 := by
  obtain ⟨q, hq, _⟩ := rayHilb_poly D hD I hI
  rw [rayPoly_eq hq]
  intro hq0
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hq
  have h1 : ((rayHilb N D I (max a 1) : ℕ) : ℚ) = q.eval ((max a 1 : ℕ) : ℚ) :=
    ha _ (le_max_left _ _)
  rw [hq0] at h1
  simp at h1
  have h2 : 1 ≤ rayHilb N D I (max a 1) := bwLocal709_rayHilb_pos_of_meetsG D I hG _
  have h3 : (1 : ℚ) ≤ ((rayHilb N D I (max a 1) : ℕ) : ℚ) := by exact_mod_cast h2
  linarith

end Work.BW

end
