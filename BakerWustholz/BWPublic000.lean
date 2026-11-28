/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.SelectiveImports
@[expose] public section
set_option autoImplicit false

/- SOURCE: ChallengeDeps -/
section

/-!
# The Baker–Wüstholz theorem on linear forms in logarithms

Reference: A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*,
J. reine angew. Math. **442** (1993), 19–62. In particular, their "main theorem"
is a refinement of the 1966-68 Baker bound, with the outer exponent on `log B`
essentially `1` rather than `(2n+1)²`.

## Statement conventions

* `α₁, …, αₙ` are nonzero elements of a number field `K`. We work through a
  ring-hom embedding `φ : K →+* ℂ`, and use `Complex.log` (principal branch)
  for the logs of the images.
* `d := Module.finrank ℚ K` is the field degree.
* `h(α) := Height.logHeight₁ α / d` is the **normalized** logarithmic Weil
  height. (Mathlib's `logHeight₁` is the unnormalized product-over-places
  sum; dividing by `d` gives the classical absolute height.)
* `h'(α) := max(h(α), |log φ(α)| / d, 1 / d)` is the **modified height** used
  by Baker–Wüstholz. The extra terms handle the case where `α` is very close
  to 1 (so `h(α)` is small) or where the chosen log determination is large.
* `B := max(|b₁|, …, |bₙ|, 2)` is the maximum coefficient (clamped to 2 so
  `log B > 0`).
* `C(n, d) := 18 · (n + 1)! · n^(n+1) · (32d)^(n+2) · log(2nd)` is the
  Baker–Wüstholz constant.
-/

open Complex

namespace BakerWustholz

/-- The Baker–Wüstholz constant
`C(n, d) = 18 · (n + 1)! · n^{n+1} · (32 d)^{n+2} · log (2nd)`. -/
noncomputable def C (n d : ℕ) : ℝ :=
  18 * (n + 1).factorial * (n : ℝ) ^ (n + 1) *
    (32 * (d : ℝ)) ^ (n + 2) * Real.log (2 * n * d)

/-- The modified height `h'(α) = max(h(α), |log φ(α)| / d, 1 / d)` where
`h(α) := logHeight₁ α / d` is the normalized logarithmic Weil height. -/
noncomputable def modifiedHeight
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (α : K) : ℝ :=
  let d : ℝ := Module.finrank ℚ K
  max (Height.logHeight₁ α / d) (max (‖Complex.log (φ α)‖ / d) (1 / d))

end BakerWustholz


end

/- SOURCE: Submission.Helpers -/
section
namespace Submission.Helpers

end Submission.Helpers

end

/- SOURCE: Submission.Work.BW.Defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Complex

/-! Shared definitions for the Baker–Wüstholz route (BW = Baker–Wüstholz, Crelle 442 (1993)).
Throughout, `K` is a number field, `φ : K →+* ℂ`, `d = Module.finrank ℚ K`, and heights are
**relative** to `K`: `Height.logHeight₁ x` is BW's `h(x)` (= `d ·` absolute height), and
`Height.logHeight x` for a vector is BW's projective `h(x)`. Section numbers are BW's. -/

/-- The linear form `Λ = ∑ bᵢ log φ(αᵢ)` with principal logarithms (as in the challenge). -/
noncomputable def lam {K : Type*} [Field K] {n : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) : ℂ :=
  ∑ i, (b i : ℂ) * Complex.log (φ (α i))

/-- The challenge conclusion for one family `α` (all coefficient vectors `b`, all `B`). -/
def BWHolds {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ) (α : Fin n → K) :
    Prop :=
  ∀ (b : Fin n → ℤ) (B : ℕ), 2 ≤ B → (∀ i, (b i).natAbs ≤ B) → lam φ α b ≠ 0 →
    Real.log ‖lam φ α b‖ ≥
      -(BakerWustholz.C n (Module.finrank ℚ K)
          * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i))

/-- Modified height of `β` for an arbitrary determination `ℓ` of its logarithm (BW §1):
`max(h(β), |ℓ|, 1) / d` with `h` relative. `modifiedHeight φ β = hmod d β (log φ β)`. -/
noncomputable def hmod {K : Type*} [Field K] [NumberField K] (β : K) (ℓ : ℂ) : ℝ :=
  max (Height.logHeight₁ β / (Module.finrank ℚ K : ℝ))
    (max (‖ℓ‖ / (Module.finrank ℚ K : ℝ)) (1 / (Module.finrank ℚ K : ℝ)))

/-- BW's `h'(L)` for a (primitive) integer vector: `max(log max|bᵢ|, 1/d)`. -/
noncomputable def hL {n : ℕ} (b : Fin n → ℤ) (d : ℕ) : ℝ :=
  max (Real.log ((Finset.univ.sup fun i => (b i).natAbs : ℕ) : ℝ)) (1 / (d : ℝ))

/-- The §5 threshold `log C(n,d) - n log d - log(n+d)`. -/
noncomputable def Xbw (n d : ℕ) : ℝ :=
  Real.log (BakerWustholz.C n d) - n * Real.log d - Real.log (n + d)

/-- Kummer condition (BW §9, `p = 2`): no nontrivial product `∏ ηᵢ^{εᵢ}`, `εᵢ ∈ {0,1}`, is a
square in `K`. (Equivalent to `[K(√η₁,…,√η_r):K] = 2^r`.) -/
def KummerCond {K : Type*} [Field K] {r : ℕ} (η : Fin r → K) : Prop :=
  ∀ e : Fin r → Fin 2, e ≠ 0 → ¬ IsSquare (∏ i, η i ^ (e i : ℕ))

/-- `κ(r) = (64nd)^{n-r} (n!/2^{n-1}) min(c/2^v, 1)` (BW (7)). -/
noncomputable def kappa (n d r v : ℕ) (c : ℝ) : ℝ :=
  (64 * n * d : ℝ) ^ (n - r) * ((n.factorial : ℝ) / 2 ^ (n - 1)) * min (c / 2 ^ v) 1

/-- `κ'(r) = (9/4)(n+1) r^{r+1} (64d)^{r+2} log(2rd) max(2^v/c, 1)` (BW §11). -/
noncomputable def kappa' (n d r v : ℕ) (c : ℝ) : ℝ :=
  (9 / 4 : ℝ) * (n + 1) * (r : ℝ) ^ (r + 1) * (64 * d : ℝ) ^ (r + 2) *
    Real.log (2 * r * d) * max (2 ^ v / c) 1

/-- The determination `log α'_j := 2^{-v} L_j(log α₁,…,log αₙ)` (principal `log αᵢ`). -/
noncomputable def lamP {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K) (v : ℕ)
    (L : Fin r → Fin n → ℤ) (j : Fin r) : ℂ :=
  ((2 : ℂ) ^ v)⁻¹ * ∑ i, (L j i : ℂ) * Complex.log (φ (α i))

/-- BW §11 "basic hypothesis" at rank `r`, with explicit witnesses `L, α', σ`. -/
def BH {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (v : ℕ) (c : ℝ) (r : ℕ) (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (σ : Fin r → ℝ) : Prop :=
  LinearIndependent ℚ (fun j i => (L j i : ℚ)) ∧
  (fun i => (b i : ℚ)) ∈ Submodule.span ℚ (Set.range fun j i => (L j i : ℚ)) ∧
  (∀ j, α' j ≠ 0 ∧ Complex.exp (lamP φ α v L j) = φ (α' j)) ∧
  KummerCond α' ∧ (∀ j, 0 < σ j) ∧
  (∀ j, hmod (α' j) (lamP φ α v L j) ≤ σ j) ∧
  (∀ j, ∑ i, |(L j i : ℝ)| * BakerWustholz.modifiedHeight φ (α i) ≤ 2 ^ v * σ j) ∧
  ∏ j, σ j ≤ kappa n (Module.finrank ℚ K) r v c * ∏ i, BakerWustholz.modifiedHeight φ (α i)

/-- Standing assumptions of BW §11 (after the reductions of §5, §6): `k` plays BW's index `n`. -/
def Standing {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (c : ℝ) : Prop :=
  2 ≤ n ∧ (∀ i, α i ≠ 0) ∧ LinearIndependent ℚ (fun i => Complex.log (φ (α i))) ∧
  Finset.univ.gcd b = 1 ∧ b k ≠ 0 ∧
  (∀ j, BakerWustholz.modifiedHeight φ (α j) ≤ BakerWustholz.modifiedHeight φ (α k)) ∧
  Xbw n (Module.finrank ℚ K) ≤ hL b (Module.finrank ℚ K) ∧ Real.exp 1 ≤ c ∧
  Real.log c < n * hL b (Module.finrank ℚ K)

/-- Coefficient vector (in `i : Fin r`) of BW's operator `∂*_j`, `j ≠ k`:
`b_k ∂L_i/∂z_j - b_j ∂L_i/∂z_k`. Also gives `γ_j(λ) = ∑ᵢ derVec b k L j i · λᵢ`. -/
def derVec {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (j : Fin n)
    (i : Fin r) : ℤ :=
  b k * L i j - b j * L i k

/-- `ι` selects `r-1` of the operators `∂*_j` (`j ≠ k`) that are linearly independent (BW §10). -/
def IotaOK {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) : Prop :=
  (∀ m, ι m ≠ k) ∧ LinearIndependent ℚ (fun m i => (derVec b k L (ι m) i : ℚ))

/-! ### BW §13 parameters (functions of `r, d, σ, h'(L), v`). -/

/-- `D = 2 r^r (32d)^{r+1} log(2rd) σ₁⋯σ_r`. -/
noncomputable def pD (r d : ℕ) (σ : Fin r → ℝ) : ℝ :=
  2 * (r : ℝ) ^ r * (32 * d : ℝ) ^ (r + 1) * Real.log (2 * r * d) * ∏ j, σ j

/-- `D₀ = [rD / (2 log(2rd))]`. -/
noncomputable def pD0 (r d : ℕ) (σ : Fin r → ℝ) : ℕ :=
  ⌊(r : ℝ) * pD r d σ / (2 * Real.log (2 * r * d))⌋₊

/-- `D_j = [D / (r d σ_j)]`. -/
noncomputable def pDj (r d : ℕ) (σ : Fin r → ℝ) (j : Fin r) : ℕ :=
  ⌊pD r d σ / ((r : ℝ) * d * σ j)⌋₊

/-- `h = [h'(L) + v log 2]`; `D_{-1} = h - 1`. -/
noncomputable def ph (H : ℝ) (v : ℕ) : ℕ :=
  ⌊H + v * Real.log 2⌋₊

/-- `S = 16 r d h`. -/
def pS (r d h : ℕ) : ℕ := 16 * r * d * h

/-- `T = [11.75 r D]`. -/
noncomputable def pT (r d : ℕ) (σ : Fin r → ℝ) : ℕ :=
  ⌊(11.75 : ℝ) * r * pD r d σ⌋₊

/-- `I = [50 log(2rd)]` (number of Kummer-descent steps, BW §20). -/
noncomputable def pI (r d : ℕ) : ℕ := ⌊50 * Real.log (2 * r * d)⌋₊

/-- `ξ = 1 - 0.536/r` (BW §19). -/
noncomputable def pxi (r : ℕ) : ℝ := 1 - 0.536 / r

/-! ### BW §12 delta functions and the §13 auxiliary values. -/

/-- `Δ(z;k) = (z+1)⋯(z+k)/k!` as a rational polynomial. -/
noncomputable def deltaPoly (k : ℕ) : Polynomial ℚ :=
  ((k.factorial : ℚ)⁻¹) • ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C ((i : ℚ) + 1))

/-- `Δ(z;k)`. -/
noncomputable def Delta (z : ℂ) (k : ℕ) : ℂ := Polynomial.aeval z (deltaPoly k)

/-- `Θ(z;k,l,m) = (1/m!) (d/dz)^m Δ(z;k)^l`. -/
noncomputable def Theta (z : ℂ) (k l m : ℕ) : ℂ :=
  Polynomial.aeval z (Polynomial.hasseDeriv m (deltaPoly k ^ l))

/-- `u(k) = lcm(1,…,k)`. -/
def ulcm (k : ℕ) : ℕ := (Finset.range k).lcm (· + 1)

/-- Index set of the auxiliary polynomial: `λ₋₁ < h`, `λ₀ ≤ D₀`, `λ_j ≤ D_j`. -/
abbrev AuxIdx (r h D0 : ℕ) (Dj : Fin r → ℕ) : Type :=
  Fin h × Fin (D0 + 1) × ((j : Fin r) → Fin (Dj j + 1))

/-- `γ_j(λ) = ∑ᵢ (b_k ∂L_i/∂z_j − b_j ∂L_i/∂z_k) λᵢ` (BW §13), as a complex number. -/
noncomputable def gam {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (j : Fin n) (lm : Fin r → ℕ) : ℂ :=
  ∑ i, ((derVec b k L j i : ℤ) : ℂ) * (lm i : ℂ)

/-- `Q(s, α'^s; t)` (BW §13): value at the integer `s` of the polynomial `Q(Y₀,…,Y_r; t)`
with `t = (t₀, t₁,…,t_{r-1})` split as `t0` and `t : Fin (r-1) → ℕ`. -/
noncomputable def Qval {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ)
    (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (s : ℤ) : ℂ :=
  ∑ lm : AuxIdx r h D0 Dj,
    φ (p lm) * (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) *
      (ulcm h : ℂ) ^ t0 * Theta ((s : ℂ) + (lm.1 : ℕ)) h ((lm.2.1 : ℕ) + 1) t0 *
      ∏ j, φ (α' j) ^ (s * ((lm.2.2 j : ℕ) : ℤ))

/-! ### Derivations on `ℂ[Y₀,…,Y_r]` (variable `0` is `Y₀`, variable `i.succ` is `Y_{i+1}`). -/

/-- The invariant derivation `∑ᵢ cᵢ Yᵢ ∂/∂Yᵢ` on the torus coordinates. -/
noncomputable def eulerDer {r : ℕ} (c : Fin r → ℚ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  ∑ i : Fin r, MvPolynomial.C (c i : ℂ) * MvPolynomial.X i.succ *
    MvPolynomial.pderiv i.succ P

/-- `∂₀^{t0} ∏_m D_m^{t m}` applied to `P`, where `D_m = eulerDer (c m)`. -/
noncomputable def applyDer {r q : ℕ} (c : Fin q → Fin r → ℚ) (t0 : ℕ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) : MvPolynomial (Fin (r + 1)) ℂ :=
  (MvPolynomial.pderiv (0 : Fin (r + 1)))^[t0]
    ((List.finRange q).foldr (fun m Q => (eulerDer (c m))^[t m] Q) P)

/-- The point `(s, e^{s ℓ₁}, …, e^{s ℓ_r})` of `G_a × G_m^r`. -/
noncomputable def ptS {r : ℕ} (ℓ : Fin r → ℂ) (s : ℕ) : Fin (r + 1) → ℂ :=
  Fin.cons (s : ℂ) (fun i => Complex.exp ((s : ℂ) * ℓ i))

/-- A primitive system of integer linear forms: `ℚ`-independent rows whose `ℤ`-span is
saturated in `ℤ^r` (equivalently the maximal minors are coprime). -/
def PrimSys {ρ r : ℕ} (M : Fin ρ → Fin r → ℤ) : Prop :=
  LinearIndependent ℚ (fun j i => (M j i : ℚ)) ∧
  ∀ (x : Fin r → ℤ) (m : ℤ), m ≠ 0 → m • x ∈ Submodule.span ℤ (Set.range M) →
    x ∈ Submodule.span ℤ (Set.range M)

/-- Output of the extrapolation + Kummer descent (BW §20–21): `P = Q^{(I)}(·; 0)` is a nonzero
polynomial in `Y₀,…,Y_r` with `deg_{Y₀} ≤ h(D₀+1)`, `deg_{Y_j} ≤ 2^{-I} D_j`, killed by all
`∂₀^{t₀} ∏ ∂*^{t}` with `t₀+∑t ≤ ξ T^{(I)}` at `(s, α'^s)`, `0 ≤ s ≤ 2 S^{(I)}`, where
`S^{(I)} = ξ^{-rI} S`, `T^{(I)} = ξ^{rI} T`. (Each descent step substitutes `Y_j ↦ Y_j²`,
`Y₀ ↦ Y₀/2`, so the points are again `(s, α'^s)` with `log α'_j` as in `lamP`.) -/
def PolyOut {K : Type*} [Field K] [NumberField K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (σ : Fin r → ℝ) (P : MvPolynomial (Fin (r + 1)) ℂ) : Prop :=
  P ≠ 0 ∧
  (P.degreeOf 0 : ℝ) ≤
    (ph (hL b (Module.finrank ℚ K)) v : ℝ) * ((pD0 r (Module.finrank ℚ K) σ : ℝ) + 1) ∧
  (∀ i : Fin r, (P.degreeOf i.succ : ℝ) ≤
    (pDj r (Module.finrank ℚ K) σ i : ℝ) / 2 ^ pI r (Module.finrank ℚ K)) ∧
  ∀ s : ℕ, (s : ℝ) ≤ 2 * pxi r ^ (-((r * pI r (Module.finrank ℚ K) : ℕ) : ℤ)) *
      (pS r (Module.finrank ℚ K) (ph (hL b (Module.finrank ℚ K)) v) : ℝ) →
    ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤
        pxi r * pxi r ^ (r * pI r (Module.finrank ℚ K)) * (pT r (Module.finrank ℚ K) σ : ℝ) →
      MvPolynomial.eval
        (ptS (fun i => lamP φ α v L i) s)
        (applyDer (fun m i => (derVec b k L (ι m) i : ℚ)) t0 t P) = 0

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_formula_log -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- **Logarithmic product formula for a number field.**
For `x ≠ 0`, the sum of `mult v · log |x|_v` over the infinite places plus the sum of
`log |x|_v` over the (finitely supported) finite places vanishes. This is the logarithm of
`NumberField.prod_abs_eq_one`. -/
theorem prod_formula_log {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0) :
    (∑ v : NumberField.InfinitePlace K, ((v.mult : ℕ) : ℝ) * Real.log (v x)) +
      ∑ᶠ v : NumberField.FinitePlace K, Real.log (v x) = 0 := by
  have hI : ∀ w : NumberField.InfinitePlace K, 0 < w x ^ w.mult :=
    fun w => pow_pos (NumberField.InfinitePlace.pos_iff.mpr hx) _
  have hF : ∀ w : NumberField.FinitePlace K, 0 < w x :=
    fun w => NumberField.FinitePlace.pos_iff.mpr hx
  have hprod : (∏ w : NumberField.InfinitePlace K, w x ^ w.mult) *
      ∏ᶠ w : NumberField.FinitePlace K, w x = 1 := NumberField.prod_abs_eq_one hx
  have hlog := congrArg Real.log hprod
  rw [Real.log_one] at hlog
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (hI w).ne')
      (finprod_ne_zero fun w => (hF w).ne'),
    Real.log_prod (s := Finset.univ)
      (f := fun w : NumberField.InfinitePlace K => (w x) ^ w.mult)
      (fun w _ => (hI w).ne'), Real.log_finprod hF] at hlog
  simpa using hlog

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_prod_zpow_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Subadditivity of `logHeight₁` over a product with integer exponents:
`h(∏ αᵢ^{yᵢ}) ≤ ∑ |yᵢ| · h(αᵢ)`. -/
theorem logHeight_prod_zpow_le {K : Type*} [Field K] [NumberField K] {n : ℕ} (α : Fin n → K)
    (y : Fin n → ℤ) :
    Height.logHeight₁ (∏ i, α i ^ y i) ≤
      ∑ i, ((y i).natAbs : ℝ) * Height.logHeight₁ (α i) := by
  calc Height.logHeight₁ (∏ i, α i ^ y i)
      ≤ ∑ i, Height.logHeight₁ (α i ^ y i) := Height.logHeight₁_prod_le Finset.univ _
    _ = ∑ i, ((y i).natAbs : ℝ) * Height.logHeight₁ (α i) := by
        simp [Height.logHeight₁_zpow]

end Work.BW

end

/- SOURCE: Submission.Work.BW.phi_prod_zpow_exp -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem phi_prod_zpow_exp {K : Type*} [Field K] {n : ℕ} (φ : K →+* ℂ) (α : Fin n → K)
    (hα : ∀ i, α i ≠ 0) (ℓ : Fin n → ℂ) (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i))
    (y : Fin n → ℤ) :
    φ (∏ i, α i ^ y i) = Complex.exp (∑ i, (y i : ℂ) * ℓ i) := by
  have h1 : φ (∏ i, α i ^ y i) = ∏ i, Complex.exp ((y i : ℂ) * ℓ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, ← hℓ i]
    exact (Complex.exp_int_mul (ℓ i) (y i)).symm
  rw [h1, ← Complex.exp_sum]

end Work.BW

end

/- SOURCE: Submission.Work.BW.LiouvilleAux.posLog_sub_one_infinite -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.LiouvilleAux

/-- Auxiliary elementary real inequality: for `x ≥ 0` we have
`log⁺ (x + 1) ≤ log⁺ x + log 2`.

Both sides are compared by writing `log⁺ y = log (max 1 y)` for `y ≥ 0`; then the
claim reduces to `log (x + 1) ≤ log (max 1 x · 2)`, i.e. to the elementary
estimate `x + 1 ≤ 2 · max 1 x`, followed by monotonicity of `log`. -/
theorem posLog_add_one_le (x : ℝ) (hx : 0 ≤ x) :
    Real.posLog (x + 1) ≤ Real.posLog x + Real.log 2 := by
  rw [Real.posLog_eq_log_max_one (by linarith : 0 ≤ x + 1),
      Real.posLog_eq_log_max_one hx,
      max_eq_right (by linarith : (1:ℝ) ≤ x + 1)]
  rw [← Real.log_mul (by positivity : max 1 x ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  apply Real.log_le_log (by linarith : (0:ℝ) < x + 1)
  rcases le_or_gt x 1 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h.le]; linarith

theorem posLog_sub_one_infinite {K : Type*} [Field K] [NumberField K]
    (v : NumberField.InfinitePlace K) (a : K) :
    Real.posLog (v (a - 1)) ≤ Real.posLog (v a) + Real.log 2 := by
  -- Triangle inequality for the absolute value: `v (a - 1) ≤ v a + 1`.
  have hv : v (a - 1) ≤ v a + 1 := by
    have h := AbsoluteValue.sub_le v.1 a 0 1
    rw [sub_zero, zero_sub] at h
    rw [AbsoluteValue.map_neg v.1 1, AbsoluteValue.map_one v.1] at h
    exact h
  -- `v (a - 1) ≥ 0`, so `log⁺` is monotone between `v (a - 1)` and `v a + 1`.
  have hnn : (0:ℝ) ≤ v (a - 1) := AbsoluteValue.nonneg v.1 (a - 1)
  have hmain : Real.posLog (v a + 1) ≤ Real.posLog (v a) + Real.log 2 :=
    posLog_add_one_le (v a) (AbsoluteValue.nonneg v.1 a)
  exact le_trans (Real.posLog_le_posLog (by linarith) hv) hmain

end Work.BW.LiouvilleAux

end

/- SOURCE: Submission.Work.BW.LiouvilleAux.posLog_sub_one_finite -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.LiouvilleAux

/-- For a nonnegative real number `x`, `log⁺ (max x 1) = log⁺ x`. -/
private lemma bwLocal7_posLog_max_one_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.posLog (max x 1) = Real.posLog x := by
  rw [Real.posLog_eq_log_max_one (x := max x 1) (le_trans hx (le_max_left _ _)),
    Real.posLog_eq_log_max_one hx]
  congr 1
  simp [max_comm]

/-- At a finite place `v` of a number field, the nonarchimedean inequality
`v (a - 1) ≤ max (v a) 1` holds; consequently the positive part of the logarithm of
`v (a - 1)` is bounded by that of `v a`, since `log⁺` is monotone and `log⁺ 1 = 0`. -/
theorem posLog_sub_one_finite {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (a : K) :
    Real.posLog (v (a - 1)) ≤ Real.posLog (v a) := by
  have hnonneg : 0 ≤ v a := apply_nonneg v a
  -- `v` is nonarchimedean, so `v (a - 1) = v (a + (-1)) ≤ max (v a) (v (-1)) = max (v a) 1`.
  have hle : v (a - 1) ≤ max (v a) 1 := by
    have h : a - 1 = a + (-1 : K) := by ring
    rw [h]
    refine (NumberField.FinitePlace.add_le v a (-1)).trans ?_
    simp
  calc Real.posLog (v (a - 1))
      ≤ Real.posLog (max (v a) 1) :=
        Real.posLog_le_posLog (by have := apply_nonneg v (a - 1); linarith) hle
    _ = Real.posLog (v a) := bwLocal7_posLog_max_one_eq hnonneg

end Work.BW.LiouvilleAux

end

/- SOURCE: Submission.Work.BW.LiouvilleAux.posLog_hasFiniteSupport -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.LiouvilleAux

/-- For `x ≠ 0` the function `v ↦ log⁺ |x|_v` on the finite places of a number field has
finite support: `log⁺ ‖x‖_v = 0` whenever `‖x‖_v = 1`, and this happens for all but
finitely many finite places by the finiteness of the multiplicative support. -/
theorem posLog_hasFiniteSupport {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    Function.HasFiniteSupport (fun v : NumberField.FinitePlace K => Real.posLog (v x)) := by
  refine (NumberField.FinitePlace.hasFiniteMulSupport hx).subset ?_
  intro v hv
  rw [Function.mulSupport, Set.mem_ofPred_eq]
  intro h
  rw [Function.support, Set.mem_ofPred_eq] at hv
  exact hv (by rw [h, Real.posLog, Real.log_one, max_self])

end Work.BW.LiouvilleAux

end

/- SOURCE: Submission.Work.BW.LiouvilleAux.sum_mult_erase -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.LiouvilleAux

/-- The sum of the multiplicities of the infinite places of a number field `K`, taken over all
places except a fixed place `v₀`, equals `[K : ℚ] - v₀.mult`. This is the "erase one place"
form of `NumberField.InfinitePlace.sum_mult_eq`. -/
theorem sum_mult_erase {K : Type*} [Field K] [NumberField K] [DecidableEq (NumberField.InfinitePlace K)]
    (v₀ : NumberField.InfinitePlace K) :
    (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ)) =
      (Module.finrank ℚ K : ℝ) - (v₀.mult : ℝ) := by
  have hsum : (∑ x : NumberField.InfinitePlace K, (x.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
  have h := Finset.add_sum_erase Finset.univ (fun v : NumberField.InfinitePlace K => (v.mult : ℝ))
    (Finset.mem_univ v₀)
  rw [hsum] at h
  linarith

end Work.BW.LiouvilleAux

end

/- SOURCE: Submission.Work.BW.LiouvilleAux.finsum_log_le_posLog -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.LiouvilleAux

open NumberField

theorem finsum_log_le_posLog {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ᶠ v : NumberField.FinitePlace K, Real.log (v x) ≤
      ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v x) := by
  have h := NumberField.FinitePlace.hasFiniteMulSupport (K := K) hx
  have hf : Function.HasFiniteSupport (fun v : NumberField.FinitePlace K => Real.log (v x)) := by
    refine h.subset ?_
    intro v hv
    simp only [Function.mem_mulSupport, Function.mem_support] at hv ⊢
    intro h1
    exact hv (by rw [h1, Real.log_one])
  have hg : Function.HasFiniteSupport (fun v : NumberField.FinitePlace K => Real.posLog (v x)) := by
    refine h.subset ?_
    intro v hv
    simp only [Function.mem_mulSupport, Function.mem_support] at hv ⊢
    intro h1
    exact hv (by simp [Real.posLog, h1])
  exact finsum_le_finsum' hf hg (fun v => by simp [Real.posLog])

end Work.BW.LiouvilleAux

end

/- SOURCE: Submission.Work.BW.LiouvilleAux.product_formula_isolate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.LiouvilleAux

/-- **Isolated term of the logarithmic product formula.**
The product formula `∑_v mult(v) log|x|_v + ∑_{v finite} log|x|_v = 0` solved for
the contribution of a single infinite place `v₀`.  This is the form in which the
product formula is used to bound the archimedean contribution of `x` at `v₀` by
the contributions at all other places. -/
theorem product_formula_isolate {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    (v₀ : NumberField.InfinitePlace K) {x : K} (hx : x ≠ 0) :
    (v₀.mult : ℝ) * Real.log (v₀ x) =
      -((∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.log (v x)) +
        ∑ᶠ v : NumberField.FinitePlace K, Real.log (v x)) := by
  -- The global product formula, in logarithmic form.
  have h := Work.BW.prod_formula_log hx
  -- Split off the `v₀` term from the sum over all infinite places.
  have hsplit : (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.log (v x)) +
      (v₀.mult : ℝ) * Real.log (v₀ x)
      = ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v x) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ v₀)
  linarith

end Work.BW.LiouvilleAux

end

/- SOURCE: Submission.Work.BW.liouville_place -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The Liouville bound at a single place

This file isolates the "local" step of BW's Liouville-type estimate (BW, p. 25–26, the
estimates (4)–(7) of the proof of their Lemma 3): for `a : K` with `a ≠ 1` and an embedding
`φ : K →+* ℂ` with associated infinite place `v₀`, one has

  `mult(v₀) · log |φ (a-1)| ≥ -(h(a) + (d - mult(v₀)) · log 2)`,  `d = [K : ℚ]`.

The proof is the standard one: the logarithmic product formula expresses the term at `v₀`
as minus the contributions of all other places; each of those is bounded above by the
corresponding `log⁺`-term, which loses `log 2` at every archimedean place (and nothing at
nonarchimedean places). Summing gives `h(a-1) - mult(v₀) log⁺|a-1|_{v₀} ≤ h(a) + (d - mult v₀) log 2`.

The intermediate estimates are provided by the modules under
`Submission.Work.BW.LiouvilleAux`.
-/

namespace Work.BW

open NumberField

/-- **Local height bound for `a - 1`.** For `a ≠ 0, 1` and an infinite place `v₀`, the sum of
the (weighted) `log⁺`-contributions of `a - 1` over all places other than `v₀` is at most
`h(a) + (d - mult v₀) log 2`. This is the "step 4–6" content of BW's Lemma 3, before the
product formula is used to isolate the term at `v₀`. -/
theorem local_height_bound {K : Type*} [Field K] [NumberField K] [DecidableEq (InfinitePlace K)]
    (v₀ : InfinitePlace K) (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.posLog (v (a - 1))) +
      ∑ᶠ v : FinitePlace K, Real.posLog (v (a - 1)) ≤
      Height.logHeight₁ a + ((Module.finrank ℚ K : ℝ) - (v₀.mult : ℝ)) * Real.log 2 := by
  have hx1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  rw [NumberField.logHeight₁_eq a]
  -- Archimedean part: bound each term at a place `v ≠ v₀`.
  have hA : (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.posLog (v (a - 1)))
      ≤ (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v a)) +
        ((Module.finrank ℚ K : ℝ) - (v₀.mult : ℝ)) * Real.log 2 := by
    have hpt : ∀ v ∈ Finset.univ.erase v₀,
        (v.mult : ℝ) * Real.posLog (v (a - 1)) ≤
          (v.mult : ℝ) * Real.posLog (v a) + (v.mult : ℝ) * Real.log 2 := by
      intro v _
      have h := LiouvilleAux.posLog_sub_one_infinite v a
      have hm : (0:ℝ) ≤ (v.mult : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left h hm
      linarith [h2]
    calc (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.posLog (v (a - 1)))
        ≤ ∑ v ∈ Finset.univ.erase v₀,
            ((v.mult : ℝ) * Real.posLog (v a) + (v.mult : ℝ) * Real.log 2) :=
          Finset.sum_le_sum hpt
      _ = (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.posLog (v a)) +
            ((Module.finrank ℚ K : ℝ) - (v₀.mult : ℝ)) * Real.log 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, LiouvilleAux.sum_mult_erase v₀]
      _ ≤ (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v a)) +
            ((Module.finrank ℚ K : ℝ) - (v₀.mult : ℝ)) * Real.log 2 := by
          have hsub : ∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.posLog (v a)
              ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
          linarith
  -- Nonarchimedean part: no loss.
  have hB : (∑ᶠ v : FinitePlace K, Real.posLog (v (a - 1)))
      ≤ (∑ᶠ v : FinitePlace K, Real.posLog (v a)) :=
    finsum_le_finsum' (LiouvilleAux.posLog_hasFiniteSupport (a - 1) hx1)
      (LiouvilleAux.posLog_hasFiniteSupport a ha0)
      (fun v => LiouvilleAux.posLog_sub_one_finite v a)
  linarith

/-- **Liouville bound at a single place.** For `a ≠ 1` in a number field `K` and `φ : K →+* ℂ`
with associated infinite place `v₀`,
`mult(v₀) · log |φ (a-1)| ≥ -(h(a) + (d - mult v₀) log 2)`, where `h = Height.logHeight₁` is
the relative logarithmic height and `d = [K : ℚ]`. -/
theorem liouville_place {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (a : K) (ha : a ≠ 1) :
    ((NumberField.InfinitePlace.mk φ).mult : ℝ) * Real.log ‖φ (a - 1)‖ ≥
      -(Height.logHeight₁ a +
        ((Module.finrank ℚ K : ℝ) - ((NumberField.InfinitePlace.mk φ).mult : ℝ)) * Real.log 2) := by
  classical
  rcases eq_or_ne a 0 with h0 | ha0
  · -- `a = 0`: then `φ (a - 1) = -1` and `h(0) = 0`, so the claim reduces to `mult v₀ ≤ d`.
    subst h0
    have hphi : φ (0 - 1) = -1 := by rw [zero_sub, map_neg, map_one]
    rw [hphi, norm_neg, norm_one, Real.log_one, mul_zero, Height.logHeight₁_zero]
    have hm : ((NumberField.InfinitePlace.mk φ).mult : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      have h : (NumberField.InfinitePlace.mk φ).mult ≤ Module.finrank ℚ K := by
        rw [← InfinitePlace.sum_mult_eq]
        exact Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ _)
      exact_mod_cast h
    have hlog2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (0:ℝ) ≤
        ((Module.finrank ℚ K : ℝ) - ((NumberField.InfinitePlace.mk φ).mult : ℝ)) * Real.log 2 :=
      mul_nonneg (by linarith) hlog2
    linarith
  · -- `a ≠ 0`: use the product formula to isolate the term at `v₀`, then bound the rest.
    set v₀ := NumberField.InfinitePlace.mk φ with hv₀
    have hx0 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    have hlogeq : Real.log (v₀ (a - 1)) = Real.log ‖φ (a - 1)‖ := by
      rw [hv₀, InfinitePlace.apply]
    rw [← hlogeq]
    have hiso := LiouvilleAux.product_formula_isolate v₀ hx0
    have hlb := local_height_bound v₀ a ha0 ha
    -- `log ≤ log⁺` termwise on the archimedean places `≠ v₀`.
    have hA : (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.log (v (a - 1)))
        ≤ ∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.posLog (v (a - 1)) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (by simp [Real.posLog]) (Nat.cast_nonneg _)
    have hB := LiouvilleAux.finsum_log_le_posLog hx0
    have hAB : (∑ v ∈ Finset.univ.erase v₀, (v.mult : ℝ) * Real.log (v (a - 1))) +
        (∑ᶠ v : FinitePlace K, Real.log (v (a - 1))) ≤
        Height.logHeight₁ a + ((Module.finrank ℚ K : ℝ) - (v₀.mult : ℝ)) * Real.log 2 :=
      le_trans (add_le_add hA hB) hlb
    rw [hiso]
    linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.liouville_logForm -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# liouville_logForm — BW L3 (p. 25–26), ~400–800 lines, low risk

**Claim.** Take nonzero `αᵢ ∈ K`, arbitrary logarithms `ℓᵢ` (`exp ℓᵢ = φ αᵢ`), and `y ∈ ℤⁿ` with
`Λ = ∑ yᵢℓᵢ ≠ 0`. Then `log|Λ| ≥ -∑|yᵢ| h(αᵢ) - d log 2`, where `h = logHeight₁` is the relative height.

**Proof (BW p. 25).**
1. If `|Λ| ≥ log 2`, then `log|Λ| ≥ log log 2 > -log 2 ≥ -d log 2`.
2. Otherwise let `a = ∏ αᵢ^{yᵢ}` (zpow), so `φ a = exp Λ`.
   * If `a = 1`, then `Λ ∈ 2πiℤ \ {0}` and `|Λ| ≥ 2π`, a contradiction. So `a' = a - 1 ≠ 0`.
3. `|φ a'| = |e^Λ - 1| ≤ |Λ| e^{|Λ|}`.
4. Let `v₀` be the place of `φ`. The product formula (`NumberField.prod_abs_eq_one`) gives
   `mult(v₀)·log|φa'| = -∑_{v≠v₀} log|a'|_v ≥ -∑_{v≠v₀} log⁺|a'|_v`.
5. Bound `log⁺|a'|_v` by `log⁺|a|_v` at finite places, and by `log⁺|a|_v + mult(v)·log 2` at
   infinite places.
6. The bound from step 5 is at most `h(a) + (d - mult v₀) log 2`, and
   `h(a) ≤ ∑|yᵢ|h(αᵢ)` (`logHeight₁_zpow`, `logHeight₁_mul_le`).
7. Divide by `mult v₀ ≥ 1` and combine with step 3.
-/

namespace Work.BW

open Complex

/-- BW L3 (Liouville estimate), for arbitrary determinations `ℓᵢ` of `log φ(αᵢ)`:
`log|Λ| ≥ -∑ |yᵢ| h(αᵢ) - d log 2` with `h` the relative height. -/
theorem liouville_logForm {K : Type*} [Field K] [NumberField K] {n : ℕ} (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = φ (α i)) (y : Fin n → ℤ)
    (hΛ : ∑ i, (y i : ℂ) * ℓ i ≠ 0) :
    Real.log ‖∑ i, (y i : ℂ) * ℓ i‖ ≥
      -(∑ i, ((y i).natAbs : ℝ) * Height.logHeight₁ (α i))
        - (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  classical
  set Λ : ℂ := ∑ i, (y i : ℂ) * ℓ i with hΛdef
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hddef
  set H : ℝ := ∑ i, ((y i).natAbs : ℝ) * Height.logHeight₁ (α i) with hHdef
  have hΛne : Λ ≠ 0 := by rw [hΛdef]; exact hΛ
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hddef]
    have h : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast h
  have hd0 : (0 : ℝ) ≤ d := le_trans zero_le_one hd1
  have hH0 : 0 ≤ H := by
    rw [hHdef]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt (Real.log 2) ‖Λ‖ with hbig | hsmall
  · -- Case 1: `log 2 ≤ ‖Λ‖`
    have h1 : Real.log (Real.log 2) ≤ Real.log ‖Λ‖ := Real.log_le_log hlog2 hbig
    have h2 : -Real.log 2 ≤ Real.log (Real.log 2) := by
      have h3 : Real.log ((1 : ℝ) / 2) ≤ Real.log (Real.log 2) :=
        Real.log_le_log (by norm_num) (by linarith [Real.log_two_gt_d9])
      rw [one_div, Real.log_inv] at h3
      exact h3
    have h4 : -d * Real.log 2 ≤ -Real.log 2 := by nlinarith
    linarith
  · -- Case 2: `‖Λ‖ < log 2`
    have hlog2lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hnorm1 : ‖Λ‖ < 1 := lt_trans hsmall hlog2lt1
    let a : K := ∏ i, α i ^ y i
    have hφa : φ a = Complex.exp Λ := by
      change φ (∏ i, α i ^ y i) = Complex.exp Λ
      rw [hΛdef]
      exact phi_prod_zpow_exp φ α hα ℓ hℓ y
    -- `a ≠ 1`
    have hexp_ne : Complex.exp Λ - 1 ≠ 0 := by
      intro h
      have hexp1 : Complex.exp Λ = 1 := sub_eq_zero.mp h
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hΛne (by rw [hk]; simp)
      have hknorm : ‖Λ‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk]
        have h1 : (2 : ℂ) * (Real.pi : ℂ) * I = ((2 * Real.pi : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [h1, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_intCast, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk0
      have h2 : (6 : ℝ) ≤ ‖Λ‖ := by rw [hknorm]; nlinarith [Real.pi_gt_three]
      linarith [Real.log_two_lt_d9]
    have hane1 : a ≠ 1 := by
      intro h
      rw [h, map_one] at hφa
      exact hexp_ne (by rw [← hφa, sub_self])
    -- the local Liouville estimate
    have hHa : Height.logHeight₁ a ≤ H := by
      change Height.logHeight₁ (∏ i, α i ^ y i) ≤ H
      rw [hHdef]
      exact logHeight_prod_zpow_le α y
    have hHa0 : 0 ≤ Height.logHeight₁ a := Height.zero_le_logHeight₁ a
    set m : ℝ := ((NumberField.InfinitePlace.mk φ).mult : ℝ) with hmdef
    have hm1 : (1 : ℝ) ≤ m := by
      rw [hmdef]
      have hpos : 0 < (NumberField.InfinitePlace.mk φ).mult :=
        NumberField.InfinitePlace.mult_pos
      have : 1 ≤ (NumberField.InfinitePlace.mk φ).mult := by omega
      exact_mod_cast this
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
    have hmd : m ≤ d := by
      rw [hmdef, hddef]
      have hsum : (NumberField.InfinitePlace.mk φ).mult ≤ Module.finrank ℚ K := by
        have h1 : (NumberField.InfinitePlace.mk φ).mult ≤
            ∑ v : NumberField.InfinitePlace K, v.mult :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
        rwa [NumberField.InfinitePlace.sum_mult_eq] at h1
      exact_mod_cast hsum
    have hLI : m * Real.log ‖φ (a - 1)‖ ≥
        -(Height.logHeight₁ a + (d - m) * Real.log 2) := by
      have h := liouville_place φ a hane1
      rw [← hmdef, ← hddef] at h
      exact h
    have hK1 : Real.log ‖φ (a - 1)‖ ≥ -(H + (d - 1) * Real.log 2) := by
      have hA : Height.logHeight₁ a + (d - m) * Real.log 2 ≤
          (H + (d - 1) * Real.log 2) * m := by
        have h1 : Height.logHeight₁ a ≤ H * m := by nlinarith [hHa, hH0, hm1]
        have hdm : d - m ≤ (d - 1) * m := by nlinarith [hmd, hm1]
        have h2 : (d - m) * Real.log 2 ≤ ((d - 1) * m) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hdm (le_of_lt hlog2)
        have h3 : (H + (d - 1) * Real.log 2) * m = H * m + ((d - 1) * m) * Real.log 2 := by
          ring
        linarith
      have h2 : -(H + (d - 1) * Real.log 2) * m ≤ Real.log ‖φ (a - 1)‖ * m := by
        linarith
      exact le_of_mul_le_mul_right h2 hm0
    -- the exponential bound
    have hnorm_le : ‖Complex.exp Λ - 1‖ ≤ 2 * ‖Λ‖ :=
      Complex.norm_exp_sub_one_le (le_of_lt hnorm1)
    have hK2 : Real.log ‖Λ‖ ≥ Real.log ‖φ (a - 1)‖ - Real.log 2 := by
      have hsub : φ (a - 1) = Complex.exp Λ - 1 := by rw [map_sub, hφa, map_one]
      have h1 : Real.log ‖φ (a - 1)‖ ≤ Real.log (2 * ‖Λ‖) := by
        rw [hsub]
        exact Real.log_le_log (norm_pos_iff.mpr hexp_ne) hnorm_le
      have h2 : Real.log (2 * ‖Λ‖) = Real.log 2 + Real.log ‖Λ‖ :=
        Real.log_mul (by norm_num) (ne_of_gt (norm_pos_iff.mpr hΛne))
      linarith
    linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.mahlerMeasure_minpoly_le_logHeight1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Mahler measure of a minimal polynomial vs. the Weil height

For an algebraic integer `β` in a number field `K`, the Mahler measure of its minimal
polynomial (viewed over `ℂ`) is at most `exp (logHeight₁ β)` where `Height.logHeight₁` is the
unnormalised (relative to `K`) logarithmic height.

The proof decomposes the height into its archimedean and non-archimedean parts.

* The archimedean part `∑_v mult(v) · log⁺|β|_v` equals the sum `∑_φ log⁺‖φ β‖` over all
  complex embeddings `φ : K →+* ℂ` (grouping embeddings by infinite place).
* Each embedding value `φ β` is a root of `minpoly ℚ β`, and every root of `minpoly ℤ β` over
  `ℂ` occurs as `φ β` for some embedding; hence the Mahler measure of the (monic, separable)
  minimal polynomial — whose logarithmic form is the sum of `log⁺‖·‖` over its roots — is
  bounded by the embedding sum.
* The non-archimedean part is nonnegative, so it can be dropped.
-/

open Polynomial NumberField Finset Real

namespace Work.BW

/-- The logarithmic Mahler measure of `(minpoly ℤ β).map ℂ` is the sum of `log⁺ ‖r‖` over its
(distinct) roots (the minimal polynomial is monic). -/
private lemma bwLocal14_log_mahlerMeasure_minpoly_map_eq_sum_roots {K : Type*} [Field K] [NumberField K]
    (β : K) (hint : IsIntegral ℤ β) :
    Real.log (((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure)
      = (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun a => log⁺ ‖a‖)).sum := by
  rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
  have hmonic : ((minpoly ℤ β).map (Int.castRingHom ℂ)).Monic := (minpoly.monic hint).map _
  rw [hmonic.leadingCoeff]
  simp

/-- The archimedean part of the height, expressed as a sum over the complex embeddings. -/
private lemma bwLocal14_sum_infinitePlace_eq_sum_embeddings {K : Type*} [Field K] [NumberField K] (β : K) :
    ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v β)
      = ∑ φ : K →+* ℂ, log⁺ ‖φ β‖ := by
  classical
  rw [show (∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v β))
      = ∑ w ∈ (univ : Finset (InfinitePlace K)),
          ∑ φ ∈ (univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
            log⁺ ((InfinitePlace.mk φ) β) from ?_]
  · rw [sum_fiberwise_of_maps_to (s := (univ : Finset (K →+* ℂ)))
      (t := (univ : Finset (InfinitePlace K))) (g := fun φ => InfinitePlace.mk φ)]
    · apply Finset.sum_congr rfl
      intro φ _
      rw [InfinitePlace.apply]
    · intro φ _
      simp
  · apply Finset.sum_congr rfl
    intro w _
    rw [show (∑ φ ∈ (univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
        log⁺ ((InfinitePlace.mk φ) β))
        = ∑ _φ ∈ (univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
            log⁺ (w β) by
      apply Finset.sum_congr rfl
      intro φ hφ
      rw [(Finset.mem_filter.mp hφ).2]]
    rw [Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

/-- The archimedean part of the height is at most the full height. -/
private lemma bwLocal14_sum_infinitePlace_le_logHeight₁ {K : Type*} [Field K] [NumberField K] (β : K) :
    ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v β) ≤ Height.logHeight₁ β := by
  rw [NumberField.logHeight₁_eq]
  have h := finsum_nonneg (f := fun v : FinitePlace K => log⁺ (v β)) (fun _ => posLog_nonneg)
  linarith

/-- The Mahler measure of the minimal polynomial of `β`, viewed over `ℂ`, is bounded by the sum
of `log⁺ ‖φ β‖` over the complex embeddings of `K`. -/
private lemma bwLocal14_log_mahlerMeasure_le_sum_embeddings {K : Type*} [Field K] [NumberField K] (β : K)
    (hint : IsIntegral ℤ β) :
    Real.log (((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure)
      ≤ ∑ φ : K →+* ℂ, log⁺ ‖φ β‖ := by
  classical
  have hnodup : ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.Nodup := by
    apply Polynomial.nodup_roots
    rw [show (minpoly ℤ β).map (Int.castRingHom ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, Polynomial.map_map]; congr 1]
    exact (separable_map (algebraMap ℚ ℂ)).mpr (IsSeparable.of_integral ℚ β)
  set U := (univ : Finset (K →+* ℂ)).image (fun φ => φ β) with hU
  have hsub : ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.toFinset ⊆ U := by
    intro r hr
    rw [hU, Finset.mem_image]
    rw [Multiset.mem_toFinset, mem_roots'] at hr
    obtain ⟨_, hroot⟩ := hr
    rw [IsRoot.def] at hroot
    rw [show (minpoly ℤ β).map (Int.castRingHom ℂ) = (minpoly ℤ β).map (algebraMap ℤ ℂ) by
        rw [algebraMap_int_eq]] at hroot
    rw [eval_map_algebraMap] at hroot
    have hre : r ∈ (minpoly ℚ β).rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      refine ⟨?_, ?_⟩
      · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
        exact ((minpoly.monic hint).map _).ne_zero
      · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, aeval_map_algebraMap]
        exact hroot
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ β] at hre
    obtain ⟨φ, hφ⟩ := hre
    exact ⟨φ, Finset.mem_univ _, hφ⟩
  calc Real.log (((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure)
      = (((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.map (fun a => log⁺ ‖a‖)).sum :=
        bwLocal14_log_mahlerMeasure_minpoly_map_eq_sum_roots β hint
    _ ≤ ∑ r ∈ ((minpoly ℤ β).map (Int.castRingHom ℂ)).roots.toFinset, log⁺ ‖r‖ := by
        rw [Finset.sum_multiset_map_count]
        apply Finset.sum_le_sum
        intro r hr
        rw [Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp hr), one_smul]
    _ ≤ ∑ r ∈ U, log⁺ ‖r‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => posLog_nonneg)
    _ ≤ ∑ φ : K →+* ℂ, log⁺ ‖φ β‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (K →+* ℂ))) (t := U)
          (g := fun φ => φ β) (f := fun φ => log⁺ ‖φ β‖)
          (fun φ _ => Finset.mem_image.mpr ⟨φ, Finset.mem_univ _, rfl⟩)]
        apply Finset.sum_le_sum
        intro r hr
        have h1 : 1 ≤ ((univ : Finset (K →+* ℂ)).filter (fun φ => φ β = r)).card := by
          obtain ⟨φ, -, hφ⟩ := Finset.mem_image.mp hr
          exact Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩
        have h2 : ∑ φ ∈ (univ : Finset (K →+* ℂ)).filter (fun φ => φ β = r), log⁺ ‖φ β‖
            = ∑ φ ∈ (univ : Finset (K →+* ℂ)).filter (fun φ => φ β = r), log⁺ ‖r‖ :=
          Finset.sum_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2])
        rw [h2, Finset.sum_const, nsmul_eq_mul]
        have hcard : (1:ℝ) ≤ (((univ : Finset (K →+* ℂ)).filter (fun φ => φ β = r)).card : ℝ) := by
          exact_mod_cast h1
        simpa using mul_le_mul_of_nonneg_right hcard (posLog_nonneg (x := ‖r‖))

/-- The Mahler measure of the minimal polynomial of an algebraic integer `β` in a number field `K`,
viewed over `ℂ`, is at most `exp (logHeight₁ β)`. Equivalently `log M(β) ≤ h(β)` where
`Height.logHeight₁` is the unnormalised (relative) height of `β` over `K`.

This is the standard identity: for `β` of degree `δ = [ℚ(β):ℚ]` and `[K:ℚ] = d` one has
`logHeight₁ β = (d/δ) · log M(β)`; here we only need the inequality `log M(β) ≤ logHeight₁ β`. -/
theorem mahlerMeasure_minpoly_le_logHeight1 {K : Type*} [Field K] [NumberField K] (β : K)
    (hint : IsIntegral ℤ β) :
    Real.log (((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure) ≤ Height.logHeight₁ β := by
  calc Real.log (((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure)
      ≤ ∑ φ : K →+* ℂ, log⁺ ‖φ β‖ := bwLocal14_log_mahlerMeasure_le_sum_embeddings β hint
    _ = ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v β) :=
        (bwLocal14_sum_infinitePlace_eq_sum_embeddings β).symm
    _ ≤ Height.logHeight₁ β := bwLocal14_sum_infinitePlace_le_logHeight₁ β

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_add_one_le_max_prime -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem card_add_one_le_max_prime (s : Finset ℕ) (hne : s.Nonempty) (hs : ∀ p ∈ s, p.Prime) :
    s.card + 1 ≤ s.max' hne := by
  have h2 : 2 ≤ s.max' hne := (hs _ (Finset.max'_mem s hne)).two_le
  have hsub : s ⊆ Finset.Icc 2 (s.max' hne) := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(hs p hp).two_le, Finset.le_max' s p hp⟩
  have hcard : s.card ≤ (s.max' hne) - 1 := by
    calc s.card ≤ (Finset.Icc 2 (s.max' hne)).card := Finset.card_le_card hsub
      _ = (s.max' hne) + 1 - 2 := Nat.card_Icc 2 _
      _ = (s.max' hne) - 1 := by omega
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.one_div_le_one_sub_inv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem one_div_le_one_sub_inv (k : ℕ) {x : ℝ} (hx : (k : ℝ) + 2 ≤ x) :
    1 / ((k : ℝ) + 2) ≤ (1 - x⁻¹) * (1 / ((k : ℝ) + 1)) := by
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have hinv : x⁻¹ ≤ 1 / ((k:ℝ) + 2) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hk2 hx
  have h1 : 1 - 1/((k:ℝ)+2) ≤ 1 - x⁻¹ := by linarith
  have h2 : (1 - 1/((k:ℝ)+2)) * (1/((k:ℝ)+1)) = 1/((k:ℝ)+2) := by
    field_simp
    ring
  have h3 : (1 - 1/((k:ℝ)+2)) * (1/((k:ℝ)+1)) ≤ (1 - x⁻¹) * (1/((k:ℝ)+1)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith [h2 ▸ h3]

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_one_sub_inv_prime_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Main induction: for a finset of `k` primes the product of `1 - 1/p` is at least
`1/(k+1)`.  Peel off the largest prime `p`; the remaining `k` primes contribute
`≥ 1/(k+1)` by induction, and `p ≥ k + 2` (a finset of distinct primes all `≥ 2`
with maximum `p` has at most `p - 1` elements), so the extra factor `1 - 1/p`
keeps us above `1/(k+2)`. -/
private lemma bwLocal17_main : ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ p ∈ s, p.Prime) →
    1 / ((k : ℝ) + 1) ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  intro k
  induction k with
  | zero =>
    intro s hcard hs
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro s hcard hs
    have hne : s.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    set p := s.max' hne with hp_def
    have hp_mem : p ∈ s := by rw [hp_def]; exact Finset.max'_mem s hne
    have hmax : ∀ q ∈ s, q ≤ p := by
      intro q hq; rw [hp_def]; exact Finset.le_max' s q hq
    have hpprime : p.Prime := hs p hp_mem
    have hbound : k + 2 ≤ p := by
      have hb := card_add_one_le_max_prime s hne hs
      rw [hcard, ← hp_def] at hb
      omega
    have ht_card : (s.erase p).card = k := by
      rw [Finset.card_erase_of_mem hp_mem, hcard]
      omega
    have ht_prime : ∀ q ∈ s.erase p, q.Prime := fun q hq => hs q (Finset.mem_of_mem_erase hq)
    have hIH : 1 / ((k : ℝ) + 1) ≤ ∏ q ∈ s.erase p, (1 - (q : ℝ)⁻¹) :=
      ih (s.erase p) ht_card ht_prime
    have hprod : ∏ q ∈ s, (1 - (q : ℝ)⁻¹)
        = (1 - (p : ℝ)⁻¹) * ∏ q ∈ s.erase p, (1 - (q : ℝ)⁻¹) :=
      (Finset.mul_prod_erase s (fun q => (1 - (q : ℝ)⁻¹)) hp_mem).symm
    have hfp : 0 ≤ 1 - (p : ℝ)⁻¹ := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.one_lt.le
      have := inv_le_one_of_one_le₀ h1
      linarith
    rw [hprod]
    calc 1 / ((((k + 1 : ℕ)) : ℝ) + 1) = 1 / ((k : ℝ) + 2) := by push_cast; ring
      _ ≤ (1 - (p : ℝ)⁻¹) * (1 / ((k : ℝ) + 1)) :=
            one_div_le_one_sub_inv k (by exact_mod_cast hbound)
      _ ≤ (1 - (p : ℝ)⁻¹) * ∏ q ∈ s.erase p, (1 - (q : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hIH hfp

theorem prod_one_sub_inv_prime_ge (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 / ((s.card : ℝ) + 1) ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) :=
  bwLocal17_main s.card s rfl hs

end Work.BW

end

/- SOURCE: Submission.Work.BW.primeFactors_card_le_logb -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The number of distinct prime divisors of `k ≥ 1` is at most `log₂ k`.

Proof: the product of the distinct prime factors of `k` divides `k`
(`Nat.prod_primeFactors_dvd`), each factor is `≥ 2`, so `2 ^ ω ≤ k` with
`ω = k.primeFactors.card`; applying the monotone `Real.logb 2` and
`Real.logb_pow`/`Real.logb_self_eq_one` gives the claim. -/
theorem primeFactors_card_le_logb (k : ℕ) (hk : 0 < k) :
    (k.primeFactors.card : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  -- `2 ^ ω ≤ ∏ p ∈ k.primeFactors, p ≤ k` in ℕ
  have h2card : 2 ^ k.primeFactors.card ≤ k := by
    have hprod : ∏ p ∈ k.primeFactors, (2 : ℕ) ≤ ∏ p ∈ k.primeFactors, p := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.mem_primeFactors.mp hp).1.two_le
    rw [Finset.prod_const] at hprod
    exact le_trans hprod (Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k))
  have hcast : (2 : ℝ) ^ k.primeFactors.card ≤ (k : ℝ) := by exact_mod_cast h2card
  have hlogb : Real.logb 2 ((2 : ℝ) ^ k.primeFactors.card) = (k.primeFactors.card : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hmono := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
    (by positivity : (0 : ℝ) < 2 ^ k.primeFactors.card) hcast
  rwa [hlogb] at hmono

end Work.BW

end

/- SOURCE: Submission.Work.BW.totient_mul_logb_add_one_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Elementary bound `k ≤ φ(k)·(log₂ k + 1)` for `k ≥ 1`.

Route (no Chebyshev/Mertens needed).  From `Nat.totient_eq_mul_prod_factors` (over ℚ) one has
`k/φ(k) = ∏_{p ∈ k.primeFactors} p/(p-1)`, i.e. `φ(k)/k = ∏_{p ∈ k.primeFactors} (1 - 1/p)`.
Key sub-fact: for any finset `s` of primes, `∏_{p∈s} (1 - 1/p) ≥ 1/(|s|+1)` (lemma
`prod_one_sub_inv_prime_ge`).  Finally `ω := k.primeFactors.card ≤ Real.logb 2 k` (lemma
`primeFactors_card_le_logb`) because `∏_{p ∈ k.primeFactors} p` divides `k` and is `≥ 2^ω`.
Then `φ(k)·(log₂ k + 1) ≥ k·(log₂ k + 1)/(ω+1) ≥ k·(ω+1)/(ω+1) = k`.  Edge case `k = 1`

is covered uniformly. -/
theorem totient_mul_logb_add_one_ge (k : ℕ) (hk : 0 < k) :
    (k : ℝ) ≤ (Nat.totient k : ℝ) * (Real.logb 2 (k : ℝ) + 1) := by
  -- Euler's product formula, pushed from ℚ to ℝ.
  have hφ : (Nat.totient k : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors k
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] at h'
    exact h'
  -- the key product lower bound for the prime factors of `k`
  have hP : 1 / ((k.primeFactors.card : ℝ) + 1)
      ≤ ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) :=
    prod_one_sub_inv_prime_ge k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  -- ω(k) ≤ log₂ k
  have hL : (k.primeFactors.card : ℝ) ≤ Real.logb 2 (k : ℝ) := primeFactors_card_le_logb k hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hc : (0 : ℝ) < (k.primeFactors.card : ℝ) + 1 := by positivity
  have hL1 : (k.primeFactors.card : ℝ) + 1 ≤ Real.logb 2 (k : ℝ) + 1 := by linarith
  have hposL : (0 : ℝ) < Real.logb 2 (k : ℝ) + 1 := by linarith
  have h1 : (1 : ℝ) ≤ (Real.logb 2 (k : ℝ) + 1) / ((k.primeFactors.card : ℝ) + 1) := by
    rw [le_div_iff₀ hc]; linarith
  have h2 : (Real.logb 2 (k : ℝ) + 1) / ((k.primeFactors.card : ℝ) + 1)
      ≤ (∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)) * (Real.logb 2 (k : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_right hP (le_of_lt hposL)
    simpa [div_eq_inv_mul] using h
  have key : (1 : ℝ) ≤ (∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)) * (Real.logb 2 (k : ℝ) + 1) :=
    le_trans h1 h2
  rw [hφ]
  nlinarith [key, hkR]

end Work.BW

end

/- SOURCE: Submission.Work.BW.logb_order_bound_numeric -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Numeric inequality `log₂(120π·d·log(6d)) + 1 < 120π·log(6d)` for `d ≥ 1`.

Route.  Put `t := Real.log (6*d)`, so `t ≥ 1` (`Real.exp_one_lt_three`, `Real.pi_gt_three`).
`Real.logb` is `Real.log _ / Real.log 2` and `Real.log 2 > 1/2`, so `Real.logb 2 L ≤ 2 * Real.log L`
for `L > 0`.  Split `Real.log L = Real.log (120*π) + Real.log d + Real.log t` and bound the three
terms: `Real.log (120*π) < 10` (`120*π < 1024 = 2^10 < Real.exp 10`, `Real.exp_one_gt_two`),
`Real.log d ≤ t` (as `d ≤ 6*d`), `Real.log t ≤ t - 1 ≤ t` (`Real.log_le_sub_one_of_pos`).
Hence `Real.logb 2 L + 1 < 2*(10 + 2*t) + 1 = 21 + 4*t`, while `120*π*t > 360*t ≥ 21 + 4*t`
because `Real.pi_gt_three` and `t ≥ 1`. -/
theorem logb_order_bound_numeric (d : ℝ) (hd : 1 ≤ d) :
    Real.logb 2 (120 * Real.pi * d * Real.log (6 * d)) + 1
      < 120 * Real.pi * Real.log (6 * d) := by
  have hdpos : 0 < d := by linarith
  -- `t := Real.log (6*d) > 1`, because `6*d ≥ 6 > 3 > Real.exp 1`.
  have ht1 : 1 < Real.log (6 * d) := by
    have h6 : Real.exp 1 < 6 * d := by
      have := Real.exp_one_lt_three
      nlinarith
    have := Real.log_lt_log (Real.exp_pos 1) h6
    rwa [Real.log_exp] at this
  have htpos : 0 < Real.log (6 * d) := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  -- exact splitting of `log L`
  have hlogL : Real.log (120 * Real.pi * d * Real.log (6 * d))
      = Real.log (120 * Real.pi) + Real.log d + Real.log (Real.log (6 * d)) := by
    rw [Real.log_mul (by positivity) (ne_of_gt htpos),
        Real.log_mul (by positivity) (ne_of_gt hdpos)]
  -- `log (120π) < 10`, since `120π < 480 < 1024 = 2^10 < exp 10`.
  have h120 : Real.log (120 * Real.pi) < 10 := by
    have hexp10 : (1024 : ℝ) < Real.exp 10 := by
      have h2 : (2:ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hp : (2:ℝ)^10 < (Real.exp 1)^10 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp ⊢
      exact hp
    rw [Real.log_lt_iff_lt_exp (by positivity : (0:ℝ) < 120 * Real.pi)]
    linarith [Real.pi_lt_four, hexp10]
  -- `log L < 10 + 2*t`
  have hlogL_ub : Real.log (120 * Real.pi * d * Real.log (6 * d))
      < 10 + 2 * Real.log (6 * d) := by
    rw [hlogL]
    have h1 := Real.log_le_sub_one_of_pos htpos
    have h2 : Real.log d ≤ Real.log (6 * d) := Real.log_le_log hdpos (by linarith)
    linarith
  -- `21 + 4*t < 120π*t`
  have hbig : 21 + 4 * Real.log (6 * d) < 120 * Real.pi * Real.log (6 * d) := by
    have hp := Real.pi_gt_three
    have ht := le_of_lt ht1
    nlinarith
  have hft : 2 * Real.log (120 * Real.pi * d * Real.log (6 * d)) + 1
      < 120 * Real.pi * Real.log (6 * d) := by linarith
  have hLgt1 : 1 < 120 * Real.pi * d * Real.log (6 * d) := by
    have hp := Real.pi_gt_three
    nlinarith [hd, ht1]
  have hlogLpos : 0 < Real.log (120 * Real.pi * d * Real.log (6 * d)) := Real.log_pos hLgt1
  -- `log L / log 2 < 2 * log L`
  have hdiv : Real.log (120 * Real.pi * d * Real.log (6 * d)) / Real.log 2
      < 2 * Real.log (120 * Real.pi * d * Real.log (6 * d)) := by
    rw [div_lt_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith [hlog2, hlogLpos]
  simp only [Real.logb]
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.div_logb2_add_one_mono -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Monotonicity of `x ↦ x / (log₂ x + 1)` on `[Real.exp 1, ∞)`. -/
theorem div_logb2_add_one_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / (Real.logb 2 x + 1) ≤ y / (Real.logb 2 y + 1) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hy1 : (1 : ℝ) ≤ y := le_trans hx1 hxy
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- antitone step: `log y / y ≤ log x / x`
  have hanti : Real.log y / y ≤ Real.log x / x :=
    Real.log_div_self_antitoneOn hx (le_trans hx hxy) hxy
  have hlog : Real.log y * x ≤ Real.log x * y :=
    (div_le_div_iff₀ hypos hxpos).mp hanti
  have h2 : x * Real.log 2 ≤ y * Real.log 2 :=
    mul_le_mul_of_nonneg_right hxy (le_of_lt hlog2pos)
  have hsum : x * (Real.log y + Real.log 2) ≤ y * (Real.log x + Real.log 2) := by
    nlinarith [hlog, h2]
  -- rewrite `Real.log z + Real.log 2 = Real.log 2 * (Real.logb 2 z + 1)`
  have e1 : Real.log y + Real.log 2 = Real.log 2 * (Real.logb 2 y + 1) := by
    rw [← Real.log_div_log (x := y)]
    field_simp
  have e2 : Real.log x + Real.log 2 = Real.log 2 * (Real.logb 2 x + 1) := by
    rw [← Real.log_div_log (x := x)]
    field_simp
  rw [e1, e2] at hsum
  have hmul : Real.log 2 * (x * (Real.logb 2 y + 1))
      ≤ Real.log 2 * (y * (Real.logb 2 x + 1)) := by
    nlinarith [hsum]
  have hmain : x * (Real.logb 2 y + 1) ≤ y * (Real.logb 2 x + 1) :=
    le_of_mul_le_mul_left hmul hlog2pos
  have hxden : 0 < Real.logb 2 x + 1 := by
    have : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
    linarith
  have hyden : 0 < Real.logb 2 y + 1 := by
    have : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy1
    linarith
  rw [div_le_div_iff₀ hxden hyden]
  exact hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.isPrimitiveRoot_order_lt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace Work.BW

/-- The order of a root of unity in a number field is bounded polynomially in the degree:
a primitive `k`-th root of unity `β` in `K` satisfies `k < 120 π d log(6d)`, `d = [K : ℚ]`.

From `φ(k) = [ℚ(ζ_k):ℚ] ≤ d` (`Polynomial.cyclotomic_eq_minpoly`, `natDegree_cyclotomic`) and the
elementary bound `k ≤ φ(k) · (log₂ k + 1)`. -/
theorem isPrimitiveRoot_order_lt {K : Type*} [Field K] [NumberField K] (β : K) (k : ℕ)
    (hk : 0 < k) (hβ : IsPrimitiveRoot β k) :
    (k : ℝ) < 120 * Real.pi * (Module.finrank ℚ K : ℝ) *
      Real.log (6 * (Module.finrank ℚ K : ℝ)) := by
  -- `d = [K : ℚ]`
  set d : ℕ := Module.finrank ℚ K with hd
  -- Step 1: `φ(k) = [ℚ(β):ℚ] ≤ d`.
  have htot' : Nat.totient k ≤ Module.finrank ℚ K := by
    have hmin : minpoly ℚ β = cyclotomic k ℚ := (Polynomial.cyclotomic_eq_minpoly_rat hβ hk).symm
    have hdeg : (minpoly ℚ β).natDegree = Nat.totient k := by
      rw [hmin, Polynomial.natDegree_cyclotomic]
    have hle : (minpoly ℚ β).natDegree ≤ Module.finrank ℚ K := minpoly.natDegree_le β
    exact hdeg ▸ hle
  have htot : (Nat.totient k : ℕ) ≤ d := by simpa [← hd] using htot'
  have htotR : (Nat.totient k : ℝ) ≤ (d : ℝ) := by exact_mod_cast htot
  -- Step 2: `k ≤ φ(k) · (log₂ k + 1) ≤ d · (log₂ k + 1)`.
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg (by norm_num) hk1
  have hkpos : 0 < Real.logb 2 (k : ℝ) + 1 := by linarith
  have hmain : (k : ℝ) ≤ (d : ℝ) * (Real.logb 2 (k : ℝ) + 1) :=
    le_trans (totient_mul_logb_add_one_ge k hk)
      (mul_le_mul_of_nonneg_right htotR (by linarith))
  -- `d ≥ 1`.
  have hd0 : 0 < d := by rw [hd]; exact Module.finrank_pos (R := ℚ) (M := K)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
  -- `L := 120 π d log(6d)` is `≥ exp 1`.
  set L : ℝ := 120 * Real.pi * (d : ℝ) * Real.log (6 * (d : ℝ)) with hLdef
  have h6d : (0 : ℝ) < 6 * (d : ℝ) := by linarith
  have hlog6d : (1 : ℝ) ≤ Real.log (6 * (d : ℝ)) := by
    rw [Real.le_log_iff_exp_le h6d]
    linarith [Real.exp_one_lt_three]
  have hbig : (360 : ℝ) ≤ L := by
    rw [hLdef]
    have hπ : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hπ3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hA : (3 : ℝ) ≤ Real.pi * (d : ℝ) := by
      have hh := mul_le_mul hπ3 hd1 (by norm_num : (0 : ℝ) ≤ 1) hπ
      linarith [hh]
    have hB : (3 : ℝ) ≤ Real.pi * (d : ℝ) * Real.log (6 * (d : ℝ)) := by
      have hh := mul_le_mul hA hlog6d (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith : (0 : ℝ) ≤ Real.pi * (d : ℝ))
      linarith [hh]
    nlinarith [hB]
  have hexp1L : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_three, hbig]
  have h1L : (1 : ℝ) ≤ L := le_trans (Real.one_le_exp (by norm_num)) hexp1L
  have hL0 : (0 : ℝ) ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) h1L
  have hLpos : 0 < Real.logb 2 L + 1 := by linarith
  -- Step 3: `x ↦ x/(log₂ x + 1)` is monotone on `[exp 1, ∞)`, so `k ≥ L` is impossible.
  have hdiv_k : (k : ℝ) / (Real.logb 2 (k : ℝ) + 1) ≤ (d : ℝ) := by
    rw [div_le_iff₀ hkpos]; exact hmain
  have hthis : Real.logb 2 L + 1 < 120 * Real.pi * Real.log (6 * (d : ℝ)) := by
    rw [hLdef]; exact logb_order_bound_numeric (d : ℝ) hd1
  have hd_lt : (d : ℝ) < L / (Real.logb 2 L + 1) := by
    have hmul : (d : ℝ) * (Real.logb 2 L + 1)
        < (d : ℝ) * (120 * Real.pi * Real.log (6 * (d : ℝ))) :=
      mul_lt_mul_of_pos_left hthis (by linarith)
    have hR : (d : ℝ) * (120 * Real.pi * Real.log (6 * (d : ℝ))) = L := by
      rw [hLdef]; ring
    rw [hR] at hmul
    rw [lt_div_iff₀ hLpos]
    exact hmul
  by_contra hcon
  have hcon' : L ≤ (k : ℝ) := le_of_not_gt hcon
  have hmono := div_logb2_add_one_mono hexp1L hcon'
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.roots_facts -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- Elementary facts about the multiset of complex roots of a monic irreducible integer
polynomial of degree `> 1`: no root is `0`, the product of the roots is `(-1)^n P(0)`, and for
every `k ≥ 1` the product `∏_z (z^k - 1)` is a rational integer (it equals the resultant of `P`
and `X^k - 1`). -/
theorem roots_facts (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree) :
    (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, z ≠ 0)
    ∧ ((P.map (Int.castRingHom ℂ)).roots).prod
        = ((-1 : ℂ) ^ P.natDegree) * (P.coeff 0 : ℂ)
    ∧ (∀ k : ℕ, 1 ≤ k → ∃ m : ℤ,
        ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k - 1)).prod = (m : ℂ))
    ∧ P.coeff 0 ≠ 0 := by
  classical
  have hmonic : (P.map (Int.castRingHom ℂ)).Monic := hP.map _
  have hsplits : (P.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hn : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P
  -- The constant coefficient does not vanish: otherwise `X ∣ P` and, `P` being irreducible,
  -- `P` would be associate to `X`, hence of degree `1`.
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h0
    have hXnu : ¬ IsUnit (Polynomial.X : Polynomial ℤ) := by
      intro hu
      have hd : (Polynomial.X : Polynomial ℤ) ∣ (1 : Polynomial ℤ) := hu.dvd
      have hle := Polynomial.natDegree_le_of_dvd hd (one_ne_zero)
      rw [Polynomial.natDegree_X, Polynomial.natDegree_one] at hle
      omega
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
    rcases hirr.isUnit_or_isUnit hQ with hXu | hQu
    · exact hXnu hXu
    · have hQd : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQu
      have hPd : P.natDegree = 1 := by
        rw [hQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hQu.ne_zero,
          Polynomial.natDegree_X, hQd]
      omega
  -- No root of the image of `P` in `ℂ[X]` is zero, again by the non-vanishing of the constant
  -- coefficient.
  have hroot : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, z ≠ 0 := by
    intro z hz hz0
    subst hz0
    have hzr : (P.map (Int.castRingHom ℂ)).IsRoot 0 :=
      (Polynomial.mem_roots hmonic.ne_zero).mp hz
    have hc : (P.map (Int.castRingHom ℂ)).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.IsRoot.def.mp hzr
    rw [Polynomial.coeff_map] at hc
    exact hc0 (Int.cast_eq_zero.mp hc)
  -- Vieta: for a monic split polynomial, `coeff 0 = (-1)^n * ∏ roots`.
  have hprod : ((P.map (Int.castRingHom ℂ)).roots).prod
      = ((-1 : ℂ) ^ P.natDegree) * (P.coeff 0 : ℂ) := by
    have h2 := hsplits.coeff_zero_eq_prod_roots_of_monic hmonic
    rw [Polynomial.coeff_map, hn] at h2
    simp only [Int.coe_castRingHom] at h2
    have hsign : (-1 : ℂ) ^ P.natDegree * (-1 : ℂ) ^ P.natDegree = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨P.natDegree, by ring⟩
    rw [h2, ← mul_assoc, hsign, one_mul]
  -- The product `∏_z (z^k - 1)` is the resultant `Res(P, X^k - 1)`, an integer.
  have hint : ∀ k : ℕ, 1 ≤ k → ∃ m : ℤ,
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k - 1)).prod = (m : ℂ) := by
    intro k _
    let R : Polynomial ℤ := Polynomial.X ^ k - 1
    have hRmap : R.map (Int.castRingHom ℂ) = (Polynomial.X : Polynomial ℂ) ^ k - 1 := by
      simp [R]
    refine ⟨P.resultant R (P.map (Int.castRingHom ℂ)).natDegree
      ((R.map (Int.castRingHom ℂ)).natDegree), ?_⟩
    have hres : (P.map (Int.castRingHom ℂ)).resultant (R.map (Int.castRingHom ℂ))
        = ((P.resultant R (P.map (Int.castRingHom ℂ)).natDegree
            ((R.map (Int.castRingHom ℂ)).natDegree) : ℤ) : ℂ) := by
      simpa using Polynomial.resultant_map_map P R (P.map (Int.castRingHom ℂ)).natDegree
        ((R.map (Int.castRingHom ℂ)).natDegree) (Int.castRingHom ℂ)
    rw [← hres, Polynomial.resultant_eq_prod_eval (P.map (Int.castRingHom ℂ))
      (R.map (Int.castRingHom ℂ)) _ le_rfl hsplits, hmonic.leadingCoeff, one_pow, one_mul]
    have heval : ∀ z : ℂ, (R.map (Int.castRingHom ℂ)).eval z = z ^ k - 1 := by
      intro z
      rw [hRmap]
      simp
    have hmap : ((P.map (Int.castRingHom ℂ)).roots).map (fun z => z ^ k - 1)
        = ((P.map (Int.castRingHom ℂ)).roots).map
            (fun x => Polynomial.eval x (R.map (Int.castRingHom ℂ))) :=
      Multiset.map_congr rfl (fun z _ => (heval z).symm)
    rw [hmap]
  exact ⟨hroot, hprod, hint, hc0⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.bm_base -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-! ## Base layer for the Blanksby–Montgomery assembly

This module collects the elementary facts about a monic irreducible `P ∈ ℤ[X]` of degree `> 1`
that the main averaging argument uses, together with the geometric Lemma 4 of
Blanksby–Montgomery and the multiset bookkeeping.

It is deliberately stated in terms of a plain multiset `R`, so that it can be used both for the
root multiset `(P.map (Int.castRingHom ℂ)).roots` and for the `ℂ`-image of `P`.
-/

/-- For a monic integer polynomial the Mahler measure of its image in `ℂ[X]` is the product of
`max 1 ‖z‖` over the complex roots `z`. -/
lemma mahlerMeasure_map_int_eq (P : ℤ[X]) (hP : P.Monic) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure
      = ((P.map (Int.castRingHom ℂ)).roots.map (fun z => max 1 ‖z‖)).prod := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, hP.leadingCoeff, map_one,
    norm_one, one_mul]

/-- A root of a monic irreducible integer polynomial of degree `> 1` is nonzero. -/
lemma root_ne_zero_of_natDegree_gt_one (P : ℤ[X]) (hmon : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree) {α : ℂ} (hα : (P.map (Int.castRingHom ℂ)).IsRoot α) : α ≠ 0 := by
  intro h
  have hcoeff : P.coeff 0 = 0 := by
    have h1 : (P.map (Int.castRingHom ℂ)).coeff 0 = 0 := by
      rw [IsRoot.def, h] at hα
      rwa [← coeff_zero_eq_eval_zero] at hα
    have h2 : ((P.coeff 0 : ℤ) : ℂ) = 0 := by simpa [coeff_map] using h1
    exact_mod_cast h2
  obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hcoeff
  have hQne : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hmon.ne_zero hQ
  have hdegQ : P.natDegree = 1 + Q.natDegree := by
    rw [hQ, natDegree_mul X_ne_zero hQne, natDegree_X]
  rcases hirr.isUnit_or_isUnit hQ with hunit | hunit
  · exact not_isUnit_X hunit
  · have := natDegree_eq_zero_of_isUnit hunit
    omega

/-- A real inequality underlying the geometric lemma. -/
private lemma bwLocal24_annulus_aux {ρ r c : ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1) (hr : ρ ≤ r)
    (hr' : r ≤ ρ⁻¹) (hc : c ≤ 1) : (r - ρ⁻¹) * (r + ρ⁻¹ - 2 * c) ≤ 0 := by
  have h1 : r - ρ⁻¹ ≤ 0 := by linarith
  have h2 : 0 ≤ r + ρ⁻¹ - 2 * c := by
    have h2' : 2 ≤ ρ + ρ⁻¹ := by
      have : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hρ0)
      nlinarith [sq_nonneg (ρ - 1), hρ0, inv_pos.mpr hρ0]
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg h1 h2

/-- **The geometric lemma of Blanksby–Montgomery** (their Lemma 4): for `0 < ρ ≤ 1` and
`ρ ≤ ‖z‖ ≤ ρ⁻¹` one has `‖z - 1‖ ≤ ρ⁻¹ * ‖ρ * (z / ‖z‖) - 1‖`. -/
lemma norm_sub_one_le_of_annulus {z : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hz : ρ ≤ ‖z‖) (hz' : ‖z‖ ≤ ρ⁻¹) :
    ‖z - 1‖ ≤ ρ⁻¹ * ‖(ρ : ℂ) * (z / (‖z‖ : ℂ)) - 1‖ := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hρ0 hz
  set u : ℂ := z / (‖z‖ : ℂ) with hu
  have hz0 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hzpos)
  have huz : (‖z‖ : ℂ) * u = z := by
    rw [hu]; exact mul_div_cancel₀ z hz0
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos,
      div_self (ne_of_gt hzpos)]
  have hcsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by rw [hun]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith [h]
  have hu_re_le : u.re ≤ 1 := by nlinarith [hcsq, sq_nonneg u.im]
  have hkey := bwLocal24_annulus_aux hρ0 hρ1 hz hz' hu_re_le
  have hρinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hρ0)
  have hzre : z.re = ‖z‖ * u.re := by
    conv_lhs => rw [← huz]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hzim : z.im = ‖z‖ * u.im := by
    conv_lhs => rw [← huz]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have e1 : ‖z - 1‖ ^ 2 = (‖z‖ * u.re - 1) ^ 2 + (‖z‖ * u.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hzre, hzim]
    ring
  have e2 : ‖(ρ : ℂ) * u - 1‖ ^ 2 = (ρ * u.re - 1) ^ 2 + (ρ * u.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hsq : ‖z - 1‖ ^ 2 ≤ (ρ⁻¹ * ‖(ρ : ℂ) * u - 1‖) ^ 2 := by
    rw [e1]
    have hrr : (ρ⁻¹ * ‖(ρ : ℂ) * u - 1‖) ^ 2
        = ρ⁻¹ ^ 2 * ((ρ * u.re - 1) ^ 2 + (ρ * u.im) ^ 2) := by
      rw [mul_pow, e2]
    rw [hrr]
    have hL : (‖z‖ * u.re - 1) ^ 2 + (‖z‖ * u.im) ^ 2 = ‖z‖ ^ 2 - 2 * ‖z‖ * u.re + 1 := by
      have h : (‖z‖ * u.re - 1) ^ 2 + (‖z‖ * u.im) ^ 2
          = ‖z‖ ^ 2 * (u.re ^ 2 + u.im ^ 2) - 2 * ‖z‖ * u.re + 1 := by ring
      rw [h, hcsq]; ring
    have hR : ρ⁻¹ ^ 2 * ((ρ * u.re - 1) ^ 2 + (ρ * u.im) ^ 2)
        = ρ⁻¹ ^ 2 * (ρ ^ 2 - 2 * ρ * u.re + 1) := by
      have h : (ρ * u.re - 1) ^ 2 + (ρ * u.im) ^ 2
          = ρ ^ 2 * (u.re ^ 2 + u.im ^ 2) - 2 * ρ * u.re + 1 := by ring
      rw [h, hcsq]; ring
    rw [hL, hR]
    have hp2 : ρ⁻¹ ^ 2 * ρ ^ 2 = 1 := by
      rw [← mul_pow, mul_comm ρ⁻¹ ρ, hρinv, one_pow]
    have hid : ρ⁻¹ ^ 2 * (ρ ^ 2 - 2 * ρ * u.re + 1) - (‖z‖ ^ 2 - 2 * ‖z‖ * u.re + 1)
        = (ρ⁻¹ - ‖z‖) * (ρ⁻¹ + ‖z‖ - 2 * u.re) := by nlinarith [hp2]
    have hpos : 0 ≤ (ρ⁻¹ - ‖z‖) * (ρ⁻¹ + ‖z‖ - 2 * u.re) := by nlinarith [hkey]
    linarith [hid, hpos]
  have h3 : 0 ≤ ρ⁻¹ * ‖(ρ : ℂ) * u - 1‖ := by positivity
  have h4 := (sq_le_sq.mp hsq)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg h3] at h4

/-- The modulus of the constant coefficient of a monic integer polynomial is at most the Mahler
measure of its image in `ℂ[X]` (via Mignotte's coefficient bound, Mathlib's
`norm_coeff_le_choose_mul_mahlerMeasure`). -/
lemma abs_coeff_zero_le_mahler (P : Polynomial ℤ) (hP : P.Monic) (hdeg : 1 < P.natDegree) :
    |((P.coeff 0 : ℤ) : ℝ)| ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h := norm_coeff_le_choose_mul_mahlerMeasure 0 (P.map (Int.castRingHom ℂ))
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  have hc : (P.map (Int.castRingHom ℂ)).coeff 0 = ((P.coeff 0 : ℤ) : ℂ) := by
    rw [Polynomial.coeff_map]
    rfl
  rwa [hc, Complex.norm_intCast] at h

/-- The Mahler measure of a nonzero polynomial over `ℂ` is at least `1`. -/
lemma one_le_mahler (P : Polynomial ℤ) (hP : P.Monic) :
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [mahlerMeasure_map_int_eq P hP]
  exact one_le_prod_max_one_norm_roots _

/-- A monic irreducible integer polynomial of degree `> 1` whose Mahler measure is at most
`1 + 1/(52 n log 6n)` has constant coefficient `±1`. -/
lemma coeff_zero_eq_one_or_neg_one (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree)
    (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      1 + 1 / (52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ)))) :
    P.coeff 0 = 1 ∨ P.coeff 0 = -1 := by
  obtain ⟨-, -, -, hc0⟩ := roots_facts P hP hirr hdeg
  have hn2 : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg
  have hlog : 0 < Real.log (6 * (P.natDegree : ℝ)) := by
    apply Real.log_pos
    nlinarith
  have hlog' : (22 : ℝ) / 13 ≤ Real.log (6 * (P.natDegree : ℝ)) := by
    have h11 : (0 : ℝ) ≤ 6 * (P.natDegree : ℝ) - 1 := by nlinarith
    have h := Real.le_log_one_add_of_nonneg h11
    have e1 : (1 : ℝ) + (6 * (P.natDegree : ℝ) - 1) = 6 * (P.natDegree : ℝ) := by ring
    rw [e1] at h
    have e2 : 6 * (P.natDegree : ℝ) - 1 + 2 = 6 * (P.natDegree : ℝ) + 1 := by ring
    rw [e2] at h
    have hmono : (22 : ℝ) / 13
        ≤ 2 * (6 * (P.natDegree : ℝ) - 1) / (6 * (P.natDegree : ℝ) + 1) := by
      rw [le_div_iff₀ (by nlinarith)]
      nlinarith
    linarith
  have hbig : 1 < 52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ)) := by nlinarith
  have hlt : |((P.coeff 0 : ℤ) : ℝ)| < 2 := by
    have h1 := abs_coeff_zero_le_mahler P hP hdeg
    have h2 : 1 / (52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ))) < 1 := by
      rw [div_lt_one (by positivity)]
      exact hbig
    linarith
  have hle1 : P.coeff 0 ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have h2 : (2 : ℤ) ≤ P.coeff 0 := by omega
    have h3 : (2 : ℝ) ≤ ((P.coeff 0 : ℤ) : ℝ) := by exact_mod_cast h2
    have h4 : |((P.coeff 0 : ℤ) : ℝ)| = ((P.coeff 0 : ℤ) : ℝ) := abs_of_pos (by linarith)
    linarith [h4]
  have hge1 : -1 ≤ P.coeff 0 := by
    by_contra hcon
    push_neg at hcon
    have h2 : P.coeff 0 ≤ -2 := by omega
    have h3 : ((P.coeff 0 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h2
    have h4 : |((P.coeff 0 : ℤ) : ℝ)| = -((P.coeff 0 : ℤ) : ℝ) := abs_of_neg (by linarith)
    linarith [h4]
  omega

/-- `w / ‖w‖ = exp(w.arg · I)` for `w ≠ 0`. -/
lemma div_norm_eq_exp_arg (w : ℂ) (hw : w ≠ 0) :
    w / ((‖w‖ : ℝ) : ℂ) = Complex.exp ((w.arg : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  have h' : ((‖w‖ : ℝ) : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    simpa using h
  have hne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
    exact_mod_cast (ne_of_gt hpos)
  rw [div_eq_iff hne, mul_comm]
  exact h'.symm

/-- **Geometric step** (Blanksby–Montgomery's Lemma 4, in the form used here).  For a nonzero `w`
of modulus `≤ 1`, a level `ε ∈ (0,1]` with `ε ≤ ‖w‖^K`, and `1 ≤ k ≤ K`,
`‖w^k - 1‖ ≤ ε⁻¹ ‖ε·(w/‖w‖)^k - 1‖`. -/
lemma norm_pow_sub_one_le_of_trunc (w : ℂ) (hw : 0 < ‖w‖) (hw1 : ‖w‖ ≤ 1) {K k : ℕ}
    (hk : k ≤ K) (hk1 : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεK : ε ≤ ‖w‖ ^ K) :
    ‖w ^ k - 1‖ ≤ ε⁻¹ * ‖(ε : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) ^ k - 1‖ := by
  have hle : ε ≤ ‖w ^ k‖ := by
    rw [norm_pow]
    exact hεK.trans (pow_le_pow_of_le_one (norm_nonneg w) hw1 hk)
  have hone : ‖w‖ ^ k ≤ 1 := by
    simpa using pow_le_pow_of_le_one (norm_nonneg w) hw1 (Nat.zero_le k)
  have hann : ‖w ^ k‖ ≤ ε⁻¹ := by
    rw [norm_pow]
    exact hone.trans ((one_le_inv₀ hε0).mpr hε1)
  have h := norm_sub_one_le_of_annulus hε0 hε1 hle hann
  have hz : ((w ^ k) / ((‖w ^ k‖ : ℝ) : ℂ)) = (w / ((‖w‖ : ℝ) : ℂ)) ^ k := by
    rw [norm_pow, div_pow]
    norm_cast
  rwa [hz] at h

/-- `1` and `-1` are never roots of a monic irreducible integer polynomial of degree `> 1`. -/
lemma not_isRoot_one_or_neg_one (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree) {z : ℂ} (hz : (P.map (Int.castRingHom ℂ)).IsRoot z)
    (hzz : z * z = 1) : False := by
  have hzz' : z = 1 ∨ z = -1 := by
    have h : (z - 1) * (z + 1) = 0 := by linear_combination hzz
    rcases mul_eq_zero.mp h with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact add_eq_zero_iff_eq_neg.mp h
  have hne : P.natDegree ≠ 1 := by omega
  rcases hzz' with h | h
  · subst h
    have hz1 : (P.map (Int.castRingHom ℂ)).IsRoot ((1 : ℤ) : ℂ) := by simpa using hz
    exact hirr.not_isRoot_of_natDegree_ne_one hne
      (hz1.of_map (Int.castRingHom ℂ).injective_int)
  · subst h
    have hz' : (P.map (Int.castRingHom ℂ)).IsRoot ((-1 : ℤ) : ℂ) := by simpa using hz
    exact hirr.not_isRoot_of_natDegree_ne_one hne
      (hz'.of_map (Int.castRingHom ℂ).injective_int)

/-- Roots of a monic irreducible polynomial of degree `> 1` are never their own inverses. -/
lemma root_inv_ne_self (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree) {z : ℂ} (hz : (P.map (Int.castRingHom ℂ)).IsRoot z) :
    z⁻¹ ≠ z := by
  intro h
  have hz0 : z ≠ 0 := root_ne_zero_of_natDegree_gt_one P hP hirr hdeg hz
  have h1 : z * z = 1 := by
    have h2 : z⁻¹ * z = z * z := congrArg (fun w => w * z) h
    rw [inv_mul_cancel₀ hz0] at h2
    exact h2.symm
  exact not_isRoot_one_or_neg_one P hP hirr hdeg hz h1

/-- The product identity produced by the pair decomposition. -/
lemma prod_pow_sub_one_eq (R : Multiset ℂ) {N : ℕ} (w : Fin N → ℂ) (k : ℕ)
    (hR : R = (Finset.univ : Finset (Fin N)).val.map w
            + (Finset.univ : Finset (Fin N)).val.map (fun j => (w j)⁻¹)) :
    (R.map (fun z => z ^ k - 1)).prod
      = (∏ j : Fin N, ((w j) ^ k - 1)) * (∏ j : Fin N, (((w j)⁻¹) ^ k - 1)) := by
  subst hR
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map,
    Finset.prod_eq_multiset_prod, Function.comp_apply]

/-- With the pair decomposition of an inversion-closed root multiset, the product of the norms of
the chosen representatives is the reciprocal of the Mahler measure. -/
lemma prod_norm_eq_inv_mahler (P : Polynomial ℤ) (hP : P.Monic) {N : ℕ} {w : Fin N → ℂ}
    (hw1 : ∀ j, ‖w j‖ ≤ 1) (hw0 : ∀ j, w j ≠ 0)
    (hR : (P.map (Int.castRingHom ℂ)).roots
            = (Finset.univ : Finset (Fin N)).val.map w
              + (Finset.univ : Finset (Fin N)).val.map (fun j => (w j)⁻¹)) :
    (∏ j : Fin N, ‖w j‖)⁻¹ = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [mahlerMeasure_map_int_eq P hP, hR, Multiset.map_add, Multiset.prod_add]
  have h1 : (Multiset.map (fun z => max 1 ‖z‖)
        ((Finset.univ : Finset (Fin N)).val.map w)).prod = 1 := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    exact Finset.prod_eq_one fun j _ => max_eq_left (hw1 j)
  have h2 : (Multiset.map (fun z => max 1 ‖z‖)
        ((Finset.univ : Finset (Fin N)).val.map (fun j => (w j)⁻¹))).prod
      = (∏ j : Fin N, ‖w j‖)⁻¹ := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.comp_apply, norm_inv,
      max_eq_right ((one_le_inv₀ (norm_pos_iff.mpr (hw0 j))).mpr (hw1 j))]
  rw [h1, h2, one_mul]

/-! ## Multiset bookkeeping -/

/-- A multiset with no zeroes and with `z⁻¹ ∈ R` for every `z ∈ R` is invariant under
`z ↦ z⁻¹`.  (Multiplicities matter: the multiset `{a,a,a⁻¹}` with `a ≠ a⁻¹` satisfies the
pointwise condition but is not invariant, so the hypothesis `R.Nodup` is needed.) -/
lemma multiset_map_inv_eq_self (R : Multiset ℂ) (h0 : ∀ z ∈ R, z ≠ 0) (hnodup : R.Nodup)
    (hinv : ∀ z ∈ R, z⁻¹ ∈ R) : R.map (fun z => z⁻¹) = R := by
  classical
  have hnodup_map : (R.map (fun z => z⁻¹)).Nodup :=
    hnodup.map_on (fun x hx y hy hxy => by
      have hx0 : x ≠ 0 := h0 x hx
      calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
        _ = (y⁻¹)⁻¹ := by rw [hxy]
        _ = y := inv_inv y)
  refine (Multiset.Nodup.ext hnodup_map hnodup).mpr fun a => ⟨?_, ?_⟩
  · intro ha
    obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp ha
    rw [← hba]
    exact hinv b hb
  · intro ha
    exact Multiset.mem_map.mpr ⟨a⁻¹, hinv a ha, inv_inv a⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.mahlerDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for the Blanksby–Montgomery argument

The Fourier-analytic proof of `Work.BW.mahlerMeasure_lehmer_bound` averages
`σ k = ∑_j log ‖1 - ε_j · exp (2 π i k θ_j)‖` over `k ≤ K` with the Fejér weights
`w k = 1 - k/(K+1)`, with the two analytic inputs
* `logMoment_le` : `∑_k w k * σ k ≤ 1/2 * ∑_j log (1/(1-ε_j))`, and
* `logMoment_sq_ge_lin` : `∑_k w k * (σ k)^2 ≥ (K+1)/4 * ∑_j ε_j^2 - (∑_j ε_j) * ∑_j log(1/(1-ε_j))`.

The parameters of the argument (Blanksby–Montgomery, §3, with `A = 48/5`, `B = 54/5`) are
`ρ' = 1 - 1/(12 N)` (so that `R = 1/(1-ρ') = 12 N` exactly), `K = ⌊B N log R⌋`, and
`ε_j = min ρ' (‖z_j‖^K)` where `z_j` is the member of the `j`-th inverse pair of roots of
modulus `≤ 1`.
-/

namespace Work.BW

open scoped BigOperators

/-- The dilogarithm `dilog x = ∑_{m ≥ 1} x^m / m^2`. -/
noncomputable def dilog (x : ℝ) : ℝ := ∑' m : ℕ, x^(m+1) / ((m:ℝ)+1)^2

/-- The parameter `A = 48/5` of the averaging argument. -/
noncomputable def A0 : ℝ := 48/5

/-- The parameter `B = 54/5` of the averaging argument. -/
noncomputable def B0 : ℝ := 54/5

/-- `ρ' = 1 - 1/(12 N)`; this makes `R = 1/(1-ρ') = 12 N`. -/
noncomputable def rhoP (N : ℕ) : ℝ := 1 - 1/(12*(N:ℝ))

/-- The averaging range `K = ⌊B N log (12 N)⌋`. -/
noncomputable def KK (N : ℕ) : ℕ := ⌊B0 * (N:ℝ) * Real.log (12*(N:ℝ))⌋₊

/-- The upper bound `log (1/(1-ε))` for `log (1/(1-ε_j))`, where `ε ≥ exp(-1/A)`. -/
noncomputable def c0 : ℝ := Real.log (1/(1 - Real.exp (-(1/A0))))

/-- The upper bound `log (1+ρ')` for `log (1+ε_j)`. -/
noncomputable def ellP (N : ℕ) : ℝ := Real.log (1 + rhoP N)

end Work.BW

end

/- SOURCE: Submission.Work.BW.mahler_num_exp -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Upper bound for `exp (5/24)` from the second-order Taylor expansion:
`exp (5/24) ≤ 1 + 5/24 + (5/24)^2 * 3/(2! * 2) = 953/768`. -/
theorem exp_five_twentyfourths_le : Real.exp ((5:ℝ)/24) ≤ 953/768 := by
  have h := Real.exp_bound' (x := (5/24:ℝ)) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- Lower bound for `exp (-(5/24))`: since `exp (5/24) ≤ 953/768`, taking
reciprocals gives `exp (-(5/24)) = (exp (5/24))⁻¹ ≥ 768/953 ≥ 4/5`. -/
theorem exp_neg_five_twentyfourths_ge : (4:ℝ)/5 ≤ Real.exp (-(5/24)) := by
  rw [Real.exp_neg]
  have hpos : (0:ℝ) < Real.exp (5/24) := Real.exp_pos _
  have hinv : (953/768:ℝ)⁻¹ ≤ (Real.exp (5/24))⁻¹ := inv_anti₀ hpos exp_five_twentyfourths_le
  have hnum : ((953/768:ℝ)⁻¹) = 768/953 := by norm_num
  rw [hnum] at hinv
  linarith

/-- Upper bound for `exp (-(5/48))`: `exp (5/48) ≥ 1 + 5/48 = 53/48`, so
`exp (-(5/48)) = (exp (5/48))⁻¹ ≤ 48/53 ≤ 23/24`. -/
theorem exp_neg_five_fortyeighths_le : Real.exp (-(5/48)) ≤ 23/24 := by
  rw [Real.exp_neg]
  have hle : (5/48:ℝ) + 1 ≤ Real.exp (5/48) := Real.add_one_le_exp _
  have hpos : (0:ℝ) < (5/48:ℝ) + 1 := by norm_num
  have hinv : (Real.exp (5/48))⁻¹ ≤ ((5/48:ℝ) + 1)⁻¹ := inv_anti₀ hpos hle
  have hnum : (((5/48:ℝ) + 1)⁻¹) = 48/53 := by norm_num
  rw [hnum] at hinv
  linarith

theorem mahler_num_exp : (4:ℝ)/5 ≤ Real.exp (-(5/24)) ∧ Real.exp (-(5/48)) ≤ 23/24 :=
  ⟨exp_neg_five_twentyfourths_ge, exp_neg_five_fortyeighths_le⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.mahler_num_key -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A convenient numeric upper bound for `log 2` (weaker than `Real.log_two_lt_d9`,
but all the target inequality needs). -/
theorem log_two_lt_seven_tenths : Real.log 2 < (7/10 : ℝ) := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

theorem mahler_num_key {n L : ℝ} (hn : 0 < n) (hL : 0 < L) :
    (Real.log 2 / 2 + 1) * n * L - 1/5
      < ((54/5) * n * L - 1) * (1/5 - 5 * 0.6931471808 / 48) := by
  have hlog : Real.log 2 < (7/10 : ℝ) := log_two_lt_seven_tenths
  have hnp : 0 < n * L := mul_pos hn hL
  nlinarith [hnp, hlog]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mahler_numeric -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-!
# The explicit numerics behind the Blanksby–Montgomery averaging argument

This file verifies, for the parameters `A = 48/5`, `B = 54/5`, `ρ' = 1 - 1/(12N)`,
`K = ⌊B N log (12N)⌋`, `c₀ = log (1/(1-exp(-1/A)))` and `ℓ' = log (1+ρ')`, the four explicit
inequalities used in §3 of Blanksby–Montgomery (and in Baker–Wüstholz, Lemma 5).

The proof is by crude but effective roundings.  The only analytic inputs are

* `Real.log_two_lt_d9` (`log 2 < 0.6931471808`, used to dominate `ℓ'` by a rational number),
* `exp (-(5/24)) ≥ 4/5` and `exp (-(5/48)) ≤ 23/24` (from the Taylor expansion of `exp`).

All the remaining work is the floor estimate `(⌊x⌋₊ : ℝ) ≤ x` and `x - 1 < (⌊x⌋₊ : ℝ)` for
`x = (54/5) N log (12N)`, together with the elementary comparison of slopes

`(54/5)·(1/5 - 5·0.6931471808/48) ≈ 1.38021 > 1.34658 ≈ log 2 / 2 + 1`.

Note the (harmless) direction of the `c₀` term: it occurs with a minus sign on the right hand
side, so only `c₀ ≥ 0` is needed.
-/

/-- **Numerics of Blanksby–Montgomery's §3.** With `A = 48/5`, `B = 54/5`, `ρ' = 1 - 1/(12N)`
(so `R = 1/(1-ρ') = 12N`), `K = ⌊B N log(12N)⌋`, `c₀ = log (1/(1-exp(-1/A)))` and
`ℓ' = log (1+ρ')`, the following explicit inequalities hold for every `N ≥ 2`:
* `1 ≤ K`;
* `A·K ≤ 52·(2N)·log(6·(2N))` (this is `K·log M(P) ≤ 1/A` for `M(P) ≤ 1 + 1/(52 n log 6n)`,
  `n = 2N` — note `52·(2N)·log(12N) = 104 N log(12N)`);
* `exp(-1/A) ≤ ρ'`;
* `K·(exp(-2/A)/4 - ℓ'/A) > N·(ℓ'·log(12N)/2 + log(12N)) - c₀/A - exp(-2/A)/4`
  (this is the comparison of the two Fejér moments, via `ε_j ∈ [exp(-1/A), ρ']`,
  `log(1/(1-ε_j)) ≥ c₀`, `log(1+ε_j) ≤ ℓ'`, `∑ ε_j² ≥ N exp(-2/A)`, `∑ ε_j ≤ N ρ'`). -/
theorem mahler_numeric {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ KK N
    ∧ A0 * (KK N : ℝ) ≤ 52 * (2*(N:ℝ)) * Real.log (6 * (2*(N:ℝ)))
    ∧ Real.exp (-(1/A0)) ≤ rhoP N
    ∧ (KK N : ℝ) * (Real.exp (-(2/A0))/4 - ellP N/A0)
        > (N:ℝ) * (ellP N * Real.log (12*(N:ℝ))/2 + Real.log (12*(N:ℝ)))
          - c0/A0 - Real.exp (-(2/A0))/4 := by
  -- the two exponential bounds and the key comparison of slopes
  have hexp24 : (4:ℝ)/5 ≤ Real.exp (-(5/24)) := mahler_num_exp.1
  have hexp48 : Real.exp (-(5/48)) ≤ (23:ℝ)/24 := mahler_num_exp.2
  -- basic facts about the parameters
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hLpos : 0 < Real.log (12*(N:ℝ)) := Real.log_pos (by linarith)
  have hlog2lt : Real.log 2 < (0.6931471808:ℝ) := Real.log_two_lt_d9
  have hlog2gt : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hLge : (2:ℝ) * Real.log 2 ≤ Real.log (12*(N:ℝ)) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ 12*(N:ℝ))
    rw [hlog4] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `1 ≤ K = ⌊(54/5) N log (12N)⌋₊`
    show 1 ≤ ⌊(54/5) * (N:ℝ) * Real.log (12*(N:ℝ))⌋₊
    rw [Nat.one_le_floor_iff]
    have hLb : (1.386:ℝ) ≤ Real.log (12*(N:ℝ)) := by linarith
    have hNL : (11:ℝ)/4 ≤ (N:ℝ) * Real.log (12*(N:ℝ)) := by
      have h := mul_le_mul hN2 hLb (by norm_num) hNpos.le
      linarith
    linarith
  · -- `A · K ≤ 52 · (2N) · log (12N)`: since `A · B = 103.68 ≤ 104`
    rw [show 6 * (2*(N:ℝ)) = 12*(N:ℝ) by ring]
    rw [show A0 * (KK N : ℝ) = (48/5) * (⌊(54/5) * (N:ℝ) * Real.log (12*(N:ℝ))⌋₊ : ℝ)
        from rfl]
    have hx0 : (0:ℝ) ≤ (54/5) * (N:ℝ) * Real.log (12*(N:ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hNpos.le) hLpos.le
    have hfl := Nat.floor_le hx0
    have hNL : (0:ℝ) ≤ (N:ℝ) * Real.log (12*(N:ℝ)) := mul_nonneg hNpos.le hLpos.le
    have h2 := mul_le_mul_of_nonneg_left hfl (by norm_num : (0:ℝ) ≤ 48/5)
    nlinarith [h2, hNL]
  · -- `exp (-5/48) ≤ 23/24 ≤ 1 - 1/(12N)`
    rw [show -(1/A0) = -(5/48) by unfold A0; norm_num]
    rw [rhoP]
    have h24 : (23:ℝ)/24 ≤ 1 - 1/(12*(N:ℝ)) := by
      have hd : (1:ℝ)/(12*(N:ℝ)) ≤ 1/24 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      linarith
    linarith
  · -- the comparison of the two Fejér moments
    rw [show (KK N : ℝ) = (⌊(54/5) * (N:ℝ) * Real.log (12*(N:ℝ))⌋₊ : ℝ) from rfl]
    rw [show -(2/A0) = -(5/24) by unfold A0; norm_num]
    rw [show ellP N / A0 = (5:ℝ)/48 * ellP N by unfold A0; ring]
    rw [show c0 / A0 = (5:ℝ)/48 * c0 by unfold A0; ring]
    -- floor estimates for `x = (54/5) N log (12N)`
    have hfl := Nat.sub_one_lt_floor ((54/5) * (N:ℝ) * Real.log (12*(N:ℝ)))
    have hK0 : (0:ℝ) ≤ (⌊(54/5) * (N:ℝ) * Real.log (12*(N:ℝ))⌋₊ : ℝ) := Nat.cast_nonneg _
    -- `ℓ' ≤ log 2`
    have hellP : ellP N ≤ Real.log 2 := by
      have hposN : (0:ℝ) < 1/(12*(N:ℝ)) := by positivity
      have hlt1 : (1:ℝ)/(12*(N:ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      unfold ellP rhoP
      apply Real.log_le_log
      · linarith
      · linarith
    have hellPg : ellP N ≤ (0.6931471808:ℝ) := le_trans hellP hlog2lt.le
    -- `0 ≤ c₀`
    have hc0 : (0:ℝ) ≤ c0 := by
      have h1 : (0:ℝ) < 1 - Real.exp (-(1/A0)) := by
        have he := Real.exp_lt_one_iff.mpr (show -(1/A0) < 0 by unfold A0; norm_num)
        linarith
      have h2 : (1:ℝ) ≤ 1/(1 - Real.exp (-(1/A0))) := by
        rw [le_div_iff₀ h1]
        have := Real.exp_pos (-(1/A0))
        linarith
      exact Real.log_nonneg h2
    -- the bracket on the left is at least the slope `a = 1/5 - 5·0.6931471808/48 > 0`
    have hf : (1:ℝ)/5 - 5*(0.6931471808:ℝ)/48
        ≤ Real.exp (-(5/24))/4 - (5:ℝ)/48 * ellP N := by
      have h5 : (5:ℝ)/48 * ellP N ≤ 5*(0.6931471808:ℝ)/48 := by linarith [hellPg]
      linarith
    -- lower bound for the left hand side
    have hLHS : ((54/5)*(N:ℝ)*Real.log (12*(N:ℝ)) - 1) * ((1:ℝ)/5 - 5*(0.6931471808:ℝ)/48)
        ≤ (⌊(54/5)*(N:ℝ)*Real.log (12*(N:ℝ))⌋₊ : ℝ)
            * (Real.exp (-(5/24))/4 - (5:ℝ)/48 * ellP N) := by
      have h1 : ((54/5)*(N:ℝ)*Real.log (12*(N:ℝ)) - 1) * ((1:ℝ)/5 - 5*(0.6931471808:ℝ)/48)
          ≤ (⌊(54/5)*(N:ℝ)*Real.log (12*(N:ℝ))⌋₊ : ℝ)
              * ((1:ℝ)/5 - 5*(0.6931471808:ℝ)/48) :=
        mul_le_mul_of_nonneg_right hfl.le (by norm_num)
      have h2 : (⌊(54/5)*(N:ℝ)*Real.log (12*(N:ℝ))⌋₊ : ℝ) * ((1:ℝ)/5 - 5*(0.6931471808:ℝ)/48)
          ≤ (⌊(54/5)*(N:ℝ)*Real.log (12*(N:ℝ))⌋₊ : ℝ)
              * (Real.exp (-(5/24))/4 - (5:ℝ)/48 * ellP N) :=
        mul_le_mul_of_nonneg_left hf hK0
      linarith
    -- upper bound for the right hand side
    have hRHS : (N:ℝ) * (ellP N * Real.log (12*(N:ℝ))/2 + Real.log (12*(N:ℝ)))
          - (5:ℝ)/48 * c0 - Real.exp (-(5/24))/4
        ≤ (Real.log 2 / 2 + 1) * (N:ℝ) * Real.log (12*(N:ℝ)) - (1:ℝ)/5 := by
      have h1 : ellP N * Real.log (12*(N:ℝ))/2 ≤ Real.log 2 * Real.log (12*(N:ℝ))/2 := by
        have := mul_le_mul_of_nonneg_right hellP hLpos.le
        linarith
      have h1' : (N:ℝ) * (ellP N * Real.log (12*(N:ℝ))/2 + Real.log (12*(N:ℝ)))
          ≤ (N:ℝ) * (Real.log 2 * Real.log (12*(N:ℝ))/2 + Real.log (12*(N:ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hNpos.le
      have h4 : (0:ℝ) ≤ (5:ℝ)/48 * c0 := by linarith [hc0]
      have h3 : (1:ℝ)/5 ≤ Real.exp (-(5/24))/4 := by linarith
      linarith
    -- the comparison of slopes
    have hk : (Real.log 2 / 2 + 1) * (N:ℝ) * Real.log (12*(N:ℝ)) - 1/5
        < ((54/5) * (N:ℝ) * Real.log (12*(N:ℝ)) - 1) * (1/5 - 5 * 0.6931471808 / 48) :=
      mahler_num_key hNpos hLpos
    linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.bm_eps_bounds -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- **Bounds on the normalising parameters** (Blanksby–Montgomery, Acta Arith. 18 (1971), §3).

Let `P ∈ ℤ[X]` be monic of degree `n = 2N` with `N ≥ 2` and Mahler measure
`M(P) ≤ 1 + 1/(52 n log 6n)`, and let `w : Fin N → ℂ` represent the `N` inverse pairs of roots,
so that `∏_j ‖w_j‖ = M(P)^{-1}` (hypothesis `hprod`).  Put `ρ' = rhoP N = 1 - 1/(12N)`,
`K = KK N = ⌊(54/5)·N·log(12N)⌋₊` and `ε_j := min ρ' (‖w_j‖^K)`.  Then `exp(-1/A0) ≤ ε_j` for
every `j` (with `A0 = 48/5`), `ε_j ≤ ρ'`, and `exp(-2/A0) ≤ ∏_j ε_j`.

Maths: `∏_j ‖w_j‖ = M^{-1}` gives `‖w_j‖ ≥ M^{-1}`, hence `‖w_j‖^K ≥ M^{-K} ≥ exp(-1/A0)`,
because `K·log M(P) ≤ 1/A0` follows from `M(P) ≤ 1 + 1/(52·2N·log 12N)`, `log(1+x) ≤ x`, and
`A0·K ≤ 52·2N·log(12N)` (from `Work.BW.mahler_numeric`); also `ρ' ≥ 11/12 ≥ exp(-1/A0)`.  For the
product, `min a b ≥ a·b` for `a,b ∈ [0,1]` gives
`∏_j ε_j ≥ (ρ')^N · M^{-K} ≥ (11/12)·exp(-1/A0) ≥ exp(-2/A0)` (Bernoulli). -/
theorem bm_eps_bounds (P : Polynomial ℤ) (hP : P.Monic)
    (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      1 + 1 / (52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ))))
    {N : ℕ} (hN : 2 ≤ N) (hN2 : P.natDegree = 2 * N) (w : Fin N → ℂ)
    (hw1 : ∀ j, ‖w j‖ ≤ 1)
    (hprod : (∏ j, ‖w j‖)⁻¹ = (P.map (Int.castRingHom ℂ)).mahlerMeasure) :
    (∀ j, Real.exp (-(1/A0)) ≤ min (rhoP N) (‖w j‖ ^ (KK N)))
    ∧ (∀ j, min (rhoP N) (‖w j‖ ^ (KK N)) ≤ rhoP N)
    ∧ Real.exp (-(2/A0)) ≤ ∏ j, min (rhoP N) (‖w j‖ ^ (KK N)) := by
  -- ## Step 1: `K · log M(P) ≤ 1/A₀`
  have hMpos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    lt_of_lt_of_le zero_lt_one (one_le_mahler P hP)
  have hn : (P.natDegree : ℝ) = 2 * (N : ℝ) := by rw [hN2]; push_cast; ring
  have hnum : (KK N : ℝ) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ 1 / A0 := by
    set c : ℝ := 52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ)) with hcdef
    have hN2r : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hnpos : (0:ℝ) < (P.natDegree : ℝ) := by rw [hn]; linarith
    have hcpos : 0 < c := by
      rw [hcdef]
      have h1 : (1:ℝ) < 6 * (P.natDegree : ℝ) := by rw [hn]; linarith
      exact mul_pos (mul_pos (by norm_num) hnpos) (Real.log_pos h1)
    have hnum' : A0 * (KK N : ℝ) ≤ c := by
      rw [hcdef, hn]; exact (mahler_numeric hN).2.1
    have hlogM : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ 1 / c := by
      have h1 : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ Real.log (1 + 1 / c) := by
        apply Real.log_le_log hMpos
        rw [hcdef]; exact hM
      have h2 : Real.log (1 + 1 / c) ≤ 1 / c := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / c by positivity)
        linarith
      linarith
    have hKc : (KK N : ℝ) ≤ c / A0 := by
      have hA0 : 0 < A0 := by unfold A0; norm_num
      rw [le_div_iff₀ hA0]; linarith
    have hKnn : (0:ℝ) ≤ (KK N : ℝ) := Nat.cast_nonneg _
    calc (KK N : ℝ) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure)
        ≤ (KK N : ℝ) * (1 / c) := mul_le_mul_of_nonneg_left hlogM hKnn
      _ = (KK N : ℝ) / c := by ring
      _ ≤ (c / A0) / c := div_le_div_of_nonneg_right hKc hcpos.le
      _ = 1 / A0 := by field_simp
  -- ## Step 2: `exp(-1/A₀) ≤ (M(P)⁻¹)^K`
  have hexpM : Real.exp (-(1/A0))
      ≤ ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ (KK N) := by
    have h1 : -(1/A0)
        ≤ -((KK N : ℝ) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure)) := by
      linarith [hnum]
    have h2 := Real.exp_le_exp.mpr h1
    have hkey : Real.exp (-((KK N : ℝ)
          * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure)))
        = ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ (KK N) := by
      rw [show -((KK N : ℝ) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure))
            = (KK N : ℝ) * (- Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure)) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log hMpos]
    rwa [hkey] at h2
  -- ## Step 3: `∏ ‖w_j‖ = M(P)⁻¹`, hence `‖w_j‖ ≥ M(P)⁻¹`
  have hMfac : (∏ j, ‖w j‖) = ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ := by
    rw [← hprod, inv_inv]
  have hz_ge : ∀ j, ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ≤ ‖w j‖ := by
    intro j
    have hkey : (∏ k : Fin N, ‖w k‖) ≤ ‖w j‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖w k‖) (Finset.mem_univ j)]
      have hle1 : (∏ k ∈ Finset.univ.erase j, ‖w k‖) ≤ 1 :=
        Finset.prod_le_one (fun k _ => norm_nonneg _) (fun k _ => hw1 k)
      have h0 : (0:ℝ) ≤ ‖w j‖ := norm_nonneg _
      calc ‖w j‖ * (∏ k ∈ Finset.univ.erase j, ‖w k‖) ≤ ‖w j‖ * 1 :=
            mul_le_mul_of_nonneg_left hle1 h0
        _ = ‖w j‖ := mul_one _
    rw [← hMfac]
    exact hkey
  have hzpow_ge : ∀ j, Real.exp (-(1/A0)) ≤ ‖w j‖ ^ (KK N) := by
    intro j
    have h0 : 0 ≤ ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ := inv_nonneg.mpr hMpos.le
    exact hexpM.trans (pow_le_pow_left₀ h0 (hz_ge j) (KK N))
  -- ## Step 4: elementary facts about `ρ' = 1 - 1/(12N)`
  have hρle1 : rhoP N ≤ 1 := by
    unfold rhoP
    have : (0:ℝ) ≤ 1/(12*(N:ℝ)) := by positivity
    linarith
  have hρnn : 0 ≤ rhoP N := by
    unfold rhoP
    have hN2r : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have : (1:ℝ)/(12*(N:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hzpow_le1 : ∀ j, ‖w j‖ ^ (KK N) ≤ 1 :=
    fun j => pow_le_one₀ (norm_nonneg _) (hw1 j)
  have hzpow_nn : ∀ j, 0 ≤ ‖w j‖ ^ (KK N) := fun j => pow_nonneg (norm_nonneg _) _
  -- ## Step 5: `min ρ' b ≥ ρ'·b` for `b ∈ [0,1]`, and the product identity
  have hmin_ge : ∀ j, rhoP N * ‖w j‖ ^ (KK N) ≤ min (rhoP N) (‖w j‖ ^ (KK N)) := by
    intro j
    apply le_min
    · exact mul_le_of_le_one_right hρnn (hzpow_le1 j)
    · exact mul_le_of_le_one_left (hzpow_nn j) hρle1
  have hprod_eq : (∏ j, rhoP N * ‖w j‖ ^ (KK N))
      = rhoP N ^ N * ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ (KK N) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow, hMfac, Finset.card_univ,
      Fintype.card_fin]
  -- ## Step 6: `exp(-1/A₀) ≤ 11/12`
  have hexp_1112 : Real.exp (-(1/A0)) ≤ (11:ℝ)/12 := by
    have hA0 : (1:ℝ)/A0 = 5/48 := by unfold A0; norm_num
    rw [hA0, Real.exp_neg]
    have hle : (5/48:ℝ) + 1 ≤ Real.exp (5/48) := Real.add_one_le_exp _
    have hpos : (0:ℝ) < (5/48:ℝ) + 1 := by norm_num
    have hinv : (Real.exp (5/48))⁻¹ ≤ ((5/48:ℝ) + 1)⁻¹ := inv_anti₀ hpos hle
    have hnum2 : (((5/48:ℝ) + 1)⁻¹) = 48/53 := by norm_num
    have hfin : (48:ℝ)/53 ≤ 11/12 := by norm_num
    rw [hnum2] at hinv
    linarith
  -- ## Step 7: `ρ'^N ≥ 11/12` (Bernoulli)
  have hrho_ge : (11:ℝ)/12 ≤ rhoP N ^ N := by
    have hN2r : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have ha : (-2:ℝ) ≤ -(1/(12*(N:ℝ))) := by
      have : (1:ℝ)/(12*(N:ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hB := one_add_mul_le_pow ha N
    have h1 : (1:ℝ) + (N:ℝ) * (-(1/(12*(N:ℝ)))) = 11/12 := by
      have hNne : (N:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h2 : (1:ℝ) + -(1/(12*(N:ℝ))) = rhoP N := by
      unfold rhoP; ring
    rwa [h1, h2] at hB
  -- ## Assembly
  have hexpρ : Real.exp (-(1/A0)) ≤ rhoP N := (mahler_numeric hN).2.2.1
  refine ⟨fun j => le_min hexpρ (hzpow_ge j), fun j => min_le_left _ _, ?_⟩
  have hstep1 : rhoP N ^ N * ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ (KK N)
      ≤ ∏ j, min (rhoP N) (‖w j‖ ^ (KK N)) := by
    rw [← hprod_eq]
    exact Finset.prod_le_prod (fun j _ => mul_nonneg hρnn (hzpow_nn j)) (fun j _ => hmin_ge j)
  have hstep2 : (11:ℝ)/12 * Real.exp (-(1/A0))
      ≤ rhoP N ^ N * ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ (KK N) :=
    mul_le_mul hrho_ge hexpM (Real.exp_pos _).le (pow_nonneg hρnn N)
  have hstep3 : Real.exp (-(2/A0)) ≤ (11:ℝ)/12 * Real.exp (-(1/A0)) := by
    have heq : Real.exp (-(2/A0))
        = Real.exp (-(1/A0)) * Real.exp (-(1/A0)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hexp_1112 (Real.exp_pos _).le
  linarith [hstep1, hstep2, hstep3]

end Work.BW

end

/- SOURCE: Submission.Work.BW.bm_prod_norm_lt_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-! ## Private auxiliary lemmas

These are self-contained copies of the elementary lemmas the Blanksby–Montgomery Step 3
argument uses (`prod_lt_prod_of_sum_log_lt`, the per-pair geometric comparison and the
`ε⁻²` reformulation).  They are kept `private` so that they cannot clash with the copies in
the companion files `pair_key_ineq`/`pair_product_le`/... , which live above this module in
the import order.
-/

/-- For nonnegative `a`, the product is bounded by `exp` of the sum of the logarithms;
the convention `log 0 = 0` only helps here. -/
private lemma bwLocal30_bm_prod_le_exp_sum_log {N : ℕ} (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∏ j, a j ≤ Real.exp (∑ j, Real.log (a j)) := by
  by_cases h : ∏ j, a j = 0
  · rw [h]; exact le_of_lt (Real.exp_pos _)
  · have hpos : 0 < ∏ j, a j :=
      lt_of_le_of_ne (Finset.prod_nonneg (fun j _ => ha j)) (Ne.symm h)
    have hall : ∀ j, a j ≠ 0 := fun j hj => h (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hl : ∑ j, Real.log (a j) = Real.log (∏ j, a j) := by
      rw [Real.log_prod (fun j _ => hall j)]
    rw [hl, Real.exp_log hpos]

/-- `exp` of the sum of the logarithms of positive numbers is their product. -/
private lemma bwLocal30_bm_exp_sum_log {N : ℕ} (e : Fin N → ℝ) (he : ∀ j, 0 < e j) :
    Real.exp (∑ j, Real.log (e j)) = ∏ j, e j := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun j _ => Real.exp_log (he j))

/-- If `∑ log a_j < ∑ log e_j` with `a_j ≥ 0` and `e_j > 0`, then `∏ a_j < ∏ e_j`. -/
private lemma bwLocal30_bm_prod_lt_prod_of_sum_log_lt {N : ℕ} (a e : Fin N → ℝ)
    (ha : ∀ j, 0 ≤ a j) (he : ∀ j, 0 < e j)
    (h : ∑ j, Real.log (a j) < ∑ j, Real.log (e j)) :
    ∏ j, a j < ∏ j, e j := by
  calc ∏ j, a j ≤ Real.exp (∑ j, Real.log (a j)) := bwLocal30_bm_prod_le_exp_sum_log a ha
    _ < Real.exp (∑ j, Real.log (e j)) := Real.exp_lt_exp.mpr h
    _ = ∏ j, e j := bwLocal30_bm_exp_sum_log e he

/-- `ρ' = 1 - 1/(12N)` is positive for `N ≥ 1`. -/
private lemma bwLocal30_bm_rhoP_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rhoP N := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 12 * (N : ℝ) := by linarith
  rw [rhoP, sub_pos, div_lt_one hden]
  nlinarith

/-- `ρ' = 1 - 1/(12N) ≤ 1`. -/
private lemma bwLocal30_bm_rhoP_le_one (N : ℕ) : rhoP N ≤ 1 := by
  rw [rhoP]
  have : 0 ≤ 1 / (12 * (N : ℝ)) := by positivity
  linarith

/-- For `u` on the unit circle, `‖s·u - 1‖²` depends on `u` only through `Re u`. -/
private lemma bwLocal30_bm_normSq_smul_sub_one (s : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    Complex.normSq ((s : ℂ) * u - 1) = s ^ 2 - 2 * s * u.re + 1 := by
  rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, hu]
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Elementary real inequality underlying the per-pair comparison of the
Blanksby–Montgomery argument: the two quadratic forms differ by `(s - e)(e·s - 1)`. -/
private lemma bwLocal30_bm_smul_ineq_arith {e s a : ℝ} (he : 0 < e) (hes : e ≤ s) (hs : s ≤ 1) :
    e * (s ^ 2 - 2 * s * a + 1) ≤ s * (e ^ 2 - 2 * e * a + 1) := by
  have hse : 0 ≤ s - e := by linarith
  have hes1 : e ≤ 1 := le_trans hes hs
  have hpos : 0 ≤ s := le_trans (le_of_lt he) hes
  have hes_le : e * s ≤ 1 := by nlinarith [hes1, hpos, he, hs]
  have hle : e * s - 1 ≤ 0 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hse hle]

private lemma bwLocal30_bm_pair_key_ineq {e s : ℝ} (he : 0 < e) (hes : e ≤ s) (hs : s ≤ 1) {u : ℂ}
    (hu : ‖u‖ = 1) : e * ‖(s : ℂ) * u - 1‖ ^ 2 ≤ s * ‖(e : ℂ) * u - 1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  rw [bwLocal30_bm_normSq_smul_sub_one s u hu, bwLocal30_bm_normSq_smul_sub_one e u hu]
  exact bwLocal30_bm_smul_ineq_arith he hes hs

/-- `‖α^k - 1‖·‖α^{-k} - 1‖ = ‖α‖^{-k}·‖α^k - 1‖²` for `α ≠ 0`. -/
private lemma bwLocal30_bm_pair_norm_eq {α : ℂ} (hα0 : α ≠ 0) (k : ℕ) :
    ‖α ^ k - 1‖ * ‖α ^ (-(k : ℤ)) - 1‖ = (‖α‖ ^ k)⁻¹ * ‖α ^ k - 1‖ ^ 2 := by
  have hz : α ^ (-(k : ℤ)) = (α ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hz]
  have hz0 : (α ^ k : ℂ) ≠ 0 := pow_ne_zero _ hα0
  have hsecond : ‖(α ^ k)⁻¹ - 1‖ = ‖α ^ k - 1‖ * (‖α‖ ^ k)⁻¹ := by
    have heq : (α ^ k)⁻¹ - 1 = (1 - α ^ k) * (α ^ k)⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hz0]
    rw [heq, norm_mul, norm_inv, norm_pow, norm_sub_rev]
  rw [hsecond]
  ring

/-- `‖α‖^k · (α/‖α‖)^k = α^k` for `α ≠ 0`. -/
private lemma bwLocal30_bm_norm_pow_mul_div_pow_eq {α : ℂ} (hα0 : α ≠ 0) (k : ℕ) :
    ((‖α‖ ^ k : ℝ) : ℂ) * (α / (‖α‖ : ℂ)) ^ k = α ^ k := by
  have hnorm : (‖α‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0)
  have hmul : (‖α‖ : ℂ) * (α / (‖α‖ : ℂ)) = α := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hnorm]
  calc ((‖α‖ ^ k : ℝ) : ℂ) * (α / (‖α‖ : ℂ)) ^ k
      = (‖α‖ : ℂ) ^ k * (α / (‖α‖ : ℂ)) ^ k := by rw [Complex.ofReal_pow]
    _ = ((‖α‖ : ℂ) * (α / (‖α‖ : ℂ))) ^ k := by rw [mul_pow]
    _ = α ^ k := by rw [hmul]

/-- **Per-pair bound (Blanksby–Montgomery, Step 3).** If `0 < ‖α‖ ≤ 1` and `0 < ρ ≤ 1`, then for
`1 ≤ k ≤ K` the product `‖α^k-1‖·‖α^{-k}-1‖` is bounded by `ε^{-2}·‖ε·(α/‖α‖)^k - 1‖²` with
`ε := min ρ (‖α‖^K)`. -/
private theorem bwLocal30_bm_pair_product_le {α : ℂ} (hα0 : α ≠ 0) (hα1 : ‖α‖ ≤ 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) {K k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    ‖α ^ k - 1‖ * ‖α ^ (-(k : ℤ)) - 1‖
      ≤ ((min ρ (‖α‖ ^ K))⁻¹) ^ 2
          * ‖((min ρ (‖α‖ ^ K) : ℝ) : ℂ) * (α / (‖α‖ : ℂ)) ^ k - 1‖ ^ 2 := by
  have ha0 : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  set u : ℂ := (α / (‖α‖ : ℂ)) ^ k with hu_def
  set s : ℝ := ‖α‖ ^ k with hs_def
  set e : ℝ := min ρ (‖α‖ ^ K) with he_def
  have hs_pos : 0 < s := by rw [hs_def]; positivity
  have hs_le_one : s ≤ 1 := by rw [hs_def]; exact pow_le_one₀ ha0.le hα1
  have he_pos : 0 < e := by rw [he_def]; exact lt_min hρ0 (pow_pos ha0 K)
  have he_le_one : e ≤ 1 := by rw [he_def]; exact le_trans (min_le_left _ _) hρ1
  have he_le_s : e ≤ s := by
    rw [he_def, hs_def]
    exact le_trans (min_le_right _ _) (pow_le_pow_of_le_one ha0.le hα1 hkK)
  have hu_one : ‖u‖ = 1 := by
    rw [hu_def, norm_pow]
    have hd : ‖α / (‖α‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0,
        div_self (ne_of_gt ha0)]
    rw [hd, one_pow]
  have hsv : (s : ℂ) * u = α ^ k := by
    rw [hs_def, hu_def]
    exact bwLocal30_bm_norm_pow_mul_div_pow_eq hα0 k
  have hkey : e * ‖(s : ℂ) * u - 1‖ ^ 2 ≤ s * ‖(e : ℂ) * u - 1‖ ^ 2 :=
    bwLocal30_bm_pair_key_ineq he_pos he_le_s hs_le_one hu_one
  have hmain : s⁻¹ * ‖(s : ℂ) * u - 1‖ ^ 2 ≤ (e⁻¹) ^ 2 * ‖(e : ℂ) * u - 1‖ ^ 2 := by
    have h1 : s⁻¹ * ‖(s : ℂ) * u - 1‖ ^ 2 ≤ e⁻¹ * ‖(e : ℂ) * u - 1‖ ^ 2 := by
      rw [← div_eq_inv_mul, ← div_eq_inv_mul]
      rw [div_le_div_iff₀ hs_pos he_pos]
      nlinarith [hkey]
    have h2 : e⁻¹ * ‖(e : ℂ) * u - 1‖ ^ 2 ≤ (e⁻¹) ^ 2 * ‖(e : ℂ) * u - 1‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hone : 1 ≤ e⁻¹ := (one_le_inv₀ he_pos).mpr he_le_one
      calc e⁻¹ = 1 * e⁻¹ := by ring
        _ ≤ e⁻¹ * e⁻¹ := mul_le_mul_of_nonneg_right hone (by positivity)
        _ = (e⁻¹) ^ 2 := by ring
    exact le_trans h1 h2
  have hLHS : ‖α ^ k - 1‖ * ‖α ^ (-(k : ℤ)) - 1‖ = s⁻¹ * ‖α ^ k - 1‖ ^ 2 := by
    rw [bwLocal30_bm_pair_norm_eq hα0 k, ← hs_def]
  have hnorm : ‖α ^ k - 1‖ = ‖(s : ℂ) * u - 1‖ := by rw [hsv]
  rw [hLHS, hnorm]
  exact hmain

/-- **Product bound (Blanksby–Montgomery, Acta Arith. 18 (1971), Step 3).**

Let `P ∈ ℤ[X]` be monic of degree `> 1` whose roots are the `N ≥ 1` inverse pairs
`{w_j, w_j⁻¹}` with `0 < ‖w_j‖ ≤ 1`, written in the additive multiset form
`roots P = (univ.val.map w) + (univ.val.map (·⁻¹))`.  Suppose moreover that
`w_j = ‖w_j‖ · exp (2π i θ_j)` (hypothesis `hwθ`, i.e. `θ_j` is the argument of `w_j` divided by
`2π`), that `1 ≤ k ≤ K`, and that with `ε_j := min (rhoP N) (‖w_j‖^K)` one has
`σ_k := ∑_j log ‖1 - ε_j·exp(2π i k θ_j)‖ < ∑_j log ε_j`.  Then
`∏_{u ∈ roots P} ‖u^k - 1‖ < 1`.

Maths: for each `j`, put `α := w_j`, `t := ‖α^k‖ ∈ (0,1]`, `u := (α/‖α‖)^k` (so `‖u‖ = 1` and
`t·u = α^k`).  Then `‖α^k - 1‖² = t² - 2t·Re u + 1` and `‖(α⁻¹)^k - 1‖ = t⁻¹‖α^k - 1‖`, so
`‖α^k-1‖·‖(α⁻¹)^k-1‖ = t + 1/t - 2·Re u`, while
`ε⁻²‖ε·u - 1‖² = 1 + 1/ε² - 2·Re u/ε`.  Since `Re u ≤ 1`, `t ≤ 1`, `t + 1/t ≤ ε + 1/ε` for
`ε ≤ t ≤ 1`, and `(ε-1)³ ≤ 0`, the first is at most the second, i.e.
`‖α^k-1‖·‖(α⁻¹)^k-1‖ ≤ ε_j⁻²‖ε_j·(α/‖α‖)^k - 1‖²`.  Multiplying over `j` turns the left-hand
side into `∏_{u ∈ roots P} ‖u^k - 1‖`, and the right-hand side into
`(∏_j ε_j)⁻² · (∏_j ‖1 - ε_j e(kθ_j)‖)²`, which is `< 1` because
`∏_j ‖1 - ε_j e(kθ_j)‖ < ∏_j ε_j` is exactly the hypothesis `hσ` (sum of logs is strictly
increasing, then exponentiate). -/
theorem bm_prod_norm_lt_one (P : Polynomial ℤ) (hP : P.Monic) {N : ℕ} (hN : 1 ≤ N)
    (w : Fin N → ℂ) (θ : Fin N → ℝ)
    (hw0 : ∀ j, w j ≠ 0) (hw1 : ∀ j, ‖w j‖ ≤ 1)
    (hwθ : ∀ j, w j = (‖w j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ j)))
    (hpair : (P.map (Int.castRingHom ℂ)).roots
        = (Finset.univ : Finset (Fin N)).val.map w
          + (Finset.univ : Finset (Fin N)).val.map (fun j => (w j)⁻¹))
    {K k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K)
    (hσ : (∑ j, Real.log ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
              * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j : ℂ))‖)
          < ∑ j, Real.log (min (rhoP N) (‖w j‖ ^ K))) :
    ((P.map (Int.castRingHom ℂ)).roots.map (fun u => ‖u ^ k - 1‖)).prod < 1 := by
  classical
  -- The multiset product over the roots is the product of the `N` per-pair products.
  have hLHS : (Multiset.map (fun u : ℂ => ‖u ^ k - 1‖)
        (P.map (Int.castRingHom ℂ)).roots).prod
      = ∏ j, (‖(w j) ^ k - 1‖ * ‖((w j)⁻¹) ^ k - 1‖) := by
    rw [hpair, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
    repeat rw [← Finset.prod_eq_multiset_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [Function.comp_apply]
  rw [hLHS]
  -- The geometric per-pair bound, in exactly the form of the hypothesis `hσ`.
  have hpairle : ∀ j : Fin N,
      ‖(w j) ^ k - 1‖ * ‖((w j)⁻¹) ^ k - 1‖
        ≤ ((min (rhoP N) (‖w j‖ ^ K))⁻¹) ^ 2
          * ‖(1 : ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
              * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j : ℂ))‖ ^ 2 := by
    intro j
    have hpos : 0 < ‖w j‖ := norm_pos_iff.mpr (hw0 j)
    have hne : ((‖w j‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
    have hdiv : w j / ((‖w j‖ : ℝ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (θ j)) := by
      nth_rewrite 1 [hwθ j]
      rw [mul_div_cancel_left₀ _ hne]
    have hexp_k : Complex.exp (2 * Real.pi * Complex.I * (θ j)) ^ k
        = Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have key := bwLocal30_bm_pair_product_le (hw0 j) (hw1 j) (bwLocal30_bm_rhoP_pos hN) (bwLocal30_bm_rhoP_le_one N) hk hkK
    have hinv : (w j) ^ (-(k : ℤ)) = ((w j)⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hinv, hdiv, hexp_k] at key
    have hns : ‖((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
          * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ)) - 1‖
        = ‖(1 : ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
            * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖ := norm_sub_rev _ _
    rw [hns] at key
    exact key
  have hεpos : ∀ j : Fin N, 0 < min (rhoP N) (‖w j‖ ^ K) :=
    fun j => lt_min (bwLocal30_bm_rhoP_pos hN) (pow_pos (norm_pos_iff.mpr (hw0 j)) K)
  -- `∏_j ‖1 - ε_j e(k θ_j)‖ < ∏_j ε_j` from the hypothesis on the logarithms.
  have hprod_lt : ∏ j, ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
        * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖
      < ∏ j, min (rhoP N) (‖w j‖ ^ K) :=
    bwLocal30_bm_prod_lt_prod_of_sum_log_lt _ _ (fun j => norm_nonneg _) hεpos hσ
  -- Multiplying the per-pair bounds.
  have hprod_le : ∏ j, (‖(w j) ^ k - 1‖ * ‖((w j)⁻¹) ^ k - 1‖)
      ≤ ((∏ j, min (rhoP N) (‖w j‖ ^ K))⁻¹) ^ 2
        * (∏ j, ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
            * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖) ^ 2 := by
    calc ∏ j, (‖(w j) ^ k - 1‖ * ‖((w j)⁻¹) ^ k - 1‖)
        ≤ ∏ j, (((min (rhoP N) (‖w j‖ ^ K))⁻¹) ^ 2
            * ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
                * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖ ^ 2) := by
          apply Finset.prod_le_prod
          · intro j _; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
          · intro j _; exact hpairle j
      _ = ((∏ j, min (rhoP N) (‖w j‖ ^ K))⁻¹) ^ 2
            * (∏ j, ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
                * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖) ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
              Finset.prod_inv_distrib]
  have hEpos : 0 < ∏ j, min (rhoP N) (‖w j‖ ^ K) := Finset.prod_pos (fun j _ => hεpos j)
  have hApos : 0 ≤ ∏ j, ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
        * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖ :=
    Finset.prod_nonneg (fun j _ => norm_nonneg _)
  calc ∏ j, (‖(w j) ^ k - 1‖ * ‖((w j)⁻¹) ^ k - 1‖)
      ≤ ((∏ j, min (rhoP N) (‖w j‖ ^ K))⁻¹) ^ 2
          * (∏ j, ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
              * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖) ^ 2 := hprod_le
    _ = (((∏ j, min (rhoP N) (‖w j‖ ^ K)) ^ 2)⁻¹)
          * (∏ j, ‖(1:ℂ) - ((min (rhoP N) (‖w j‖ ^ K) : ℝ) : ℂ)
              * Complex.exp (2 * Real.pi * Complex.I * (k:ℂ) * (θ j:ℂ))‖) ^ 2 := by
        rw [inv_pow]
    _ < (((∏ j, min (rhoP N) (‖w j‖ ^ K)) ^ 2)⁻¹)
          * ((∏ j, min (rhoP N) (‖w j‖ ^ K)) ^ 2) := by
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hprod_lt hApos (by norm_num)) (inv_pos.mpr (pow_pos hEpos 2))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt (pow_pos hEpos 2))

end Work.BW

end

/- SOURCE: Submission.Work.BW.pow_sum_roots_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- The sum of the `m`-th powers of the complex roots of a monic integer polynomial is an
integer (a power sum of the roots, i.e. a symmetric function of the roots with integer
coefficients).  This is proved by evaluating the symmetric-polynomial identity
`Polynomial.leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap`
at the roots: since `P` is monic, the sum of `q.aeval` over the roots lies in the base ring
`ℤ` for any `q : ℤ[X]`, and taking `q = X ^ m` gives the claim. -/
theorem pow_sum_roots_int (P : Polynomial ℤ) (hP : P.Monic) (m : ℕ) :
    ∃ c : ℤ, ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ m)).sum = (c : ℂ) := by
  have hsplit : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have h :=
    Polynomial.leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap
      (R := ℤ) (A := ℂ) P (Polynomial.X ^ m) hsplit
  rw [hP.leadingCoeff, one_pow, one_smul] at h
  have h' : ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ m)).sum
      ∈ Set.range (algebraMap ℤ ℂ) := by
    simpa [Polynomial.aroots_def, Polynomial.aeval_X] using h
  obtain ⟨c, hc⟩ := h'
  exact ⟨c, hc.symm⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.inv_pow_sum_roots_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- If `P : ℤ[X]` has constant coefficient `±1`, then at every complex root `z` of `P` the value
of the integer polynomial `C (-(P.coeff 0)) * P.divX` equals `z⁻¹`.

Indeed, from `X * P.divX + C (P.coeff 0) = P` evaluated at the root `z` we get
`z * (P.divX).aeval z = -(P.coeff 0)`, and since `(P.coeff 0)² = 1` this gives
`z * (C (-(P.coeff 0)) * P.divX).aeval z = 1`, i.e. `(C (-(P.coeff 0)) * P.divX).aeval z = z⁻¹`. -/
private lemma bwLocal32_aeval_recip_eq_inv (P : Polynomial ℤ) (h0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1)
    {z : ℂ} (hz : z ∈ P.aroots ℂ) :
    (Polynomial.aeval z) (C (-(P.coeff 0)) * P.divX) = z⁻¹ := by
  have hroot : (Polynomial.aeval z) P = 0 := (Polynomial.mem_aroots.mp hz).2
  have hdiv : z * (Polynomial.aeval z) P.divX + (P.coeff 0 : ℂ) = 0 := by
    have := congrArg (Polynomial.aeval z) (Polynomial.X_mul_divX_add P)
    simpa [Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, hroot] using this
  have hsq : (P.coeff 0 : ℂ) ^ 2 = 1 := by
    rcases h0 with h | h <;> simp [h]
  have hzh : z * (Polynomial.aeval z) P.divX = -(P.coeff 0 : ℂ) :=
    eq_neg_of_add_eq_zero_left hdiv
  have key : z * (Polynomial.aeval z) (C (-(P.coeff 0)) * P.divX) = 1 := by
    rw [map_mul, Polynomial.aeval_C]
    have hc : (algebraMap ℤ ℂ) (-(P.coeff 0)) = -(P.coeff 0 : ℂ) := by
      rw [algebraMap_int_eq]; simp
    rw [hc]
    rw [show z * (-(P.coeff 0 : ℂ) * (Polynomial.aeval z) P.divX)
        = (-(P.coeff 0 : ℂ)) * (z * (Polynomial.aeval z) P.divX) by ring]
    rw [hzh]
    linear_combination hsq
  exact eq_inv_of_mul_eq_one_right key

/-- **Inverse power sums of the roots of a unit-constant monic integer polynomial are integers.**

If `P ∈ ℤ[X]` is monic with constant term `±1`, then all complex roots of `P` are nonzero, and
for every `m` the sum `∑_z (z⁻¹)^m` over the complex roots of `P` (counted with multiplicity)
is an integer.

The point is that the auxiliary integer polynomial `Q_m = (C (-(P.coeff 0)) * P.divX)^m` agrees
with `z ↦ (z⁻¹)^m` on the roots of `P` (using `X * P.divX + C (P.coeff 0) = P` together with
`(P.coeff 0)² = 1`), and the general principle
`Polynomial.leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap` states that
the sum of the values of an integer polynomial on the roots of a monic integer polynomial lies in
the image of `ℤ` in the coefficient field. -/
theorem inv_pow_sum_roots_int (P : Polynomial ℤ) (hP : P.Monic)
    (h0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) (m : ℕ) :
    ∃ c : ℤ, ((P.map (Int.castRingHom ℂ)).roots.map (fun z => (z⁻¹) ^ m)).sum = (c : ℂ) := by
  -- `aroots` over `ℂ` is the multiset of complex roots of the mapped polynomial.
  have haroots : P.aroots ℂ = (P.map (Int.castRingHom ℂ)).roots := by
    rw [Polynomial.aroots_def, algebraMap_int_eq]
  -- The auxiliary integer polynomial agrees with `z ↦ (z⁻¹)^m` on the roots of `P`.
  have hq : ∀ z ∈ P.aroots ℂ,
      (Polynomial.aeval z) ((C (-(P.coeff 0)) * P.divX) ^ m) = (z⁻¹) ^ m := by
    intro z hz
    rw [map_pow]
    congr 1
    exact bwLocal32_aeval_recip_eq_inv P h0 hz
  -- Integrality of the sum of the values of the auxiliary polynomial on the roots.
  have hmem : ((P.aroots ℂ).map
      (fun z => (Polynomial.aeval z) ((C (-(P.coeff 0)) * P.divX) ^ m))).sum
      ∈ Set.range (algebraMap ℤ ℂ) := by
    have h := Polynomial.leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap
      (R := ℤ) (A := ℂ) P ((C (-(P.coeff 0)) * P.divX) ^ m) (IsAlgClosed.splits _)
    simpa [hP.leadingCoeff] using h
  -- Replace the auxiliary polynomial by the function `z ↦ (z⁻¹)^m`.
  have hmap : (P.aroots ℂ).map
        (fun z => (Polynomial.aeval z) ((C (-(P.coeff 0)) * P.divX) ^ m))
      = ((P.map (Int.castRingHom ℂ)).roots).map (fun z => (z⁻¹) ^ m) := by
    rw [haroots]
    apply Multiset.map_congr rfl
    intro z hz
    exact hq z (by rwa [← haroots] at hz)
  rw [hmap] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  rw [← hc, algebraMap_int_eq]
  rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.esymm_mul_powSum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem esymm_mul_powSum {σ : Type*} [Fintype σ] (f : σ → ℂ) (k : ℕ) :
    (k : ℂ) * (Finset.univ.val.map f).esymm k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * (Finset.univ.val.map f).esymm a.1 * (∑ i, f i ^ a.2) := by
  classical
  have h := MvPolynomial.mul_esymm_eq_sum σ ℂ k
  have h2 := congrArg (MvPolynomial.aeval f) h
  simp only [map_mul, map_sum, map_pow, map_natCast, map_neg, map_one, MvPolynomial.aeval_X,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum] at h2
  exact h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_fin_index_map -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem exists_fin_index_map {α : Type*} (s : Multiset α) (N : ℕ) (h : s.card = N) :
    ∃ z : Fin N → α, (Finset.univ.val.map z : Multiset α) = s := by
  have hl : s.toList.length = N := by rw [Multiset.length_toList, h]
  refine ⟨fun i => s.toList.get (Fin.cast hl.symm i), ?_⟩
  have hofn : List.ofFn (fun i : Fin N => s.toList.get (Fin.cast hl.symm i)) = s.toList := by
    rw [← List.ofFn_congr hl (List.get s.toList), List.ofFn_get]
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, hofn, Multiset.coe_toList]

end Work.BW

end

/- SOURCE: Submission.Work.BW.multiset_eq_of_esymm_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- Two families of `N` complex numbers with the same elementary symmetric
functions `e_1, …, e_N` have the same multiset of values: both are the root
multiset of the monic polynomial `∏ (X - vᵢ)`, whose coefficients are, by
Vieta's formula, the elementary symmetric functions. -/
theorem multiset_eq_of_esymm_eq {N : ℕ} (z w : Fin N → ℂ)
    (h : ∀ k, k ≤ N → (Finset.univ.val.map z).esymm k = (Finset.univ.val.map w).esymm k) :
    (Finset.univ.val.map z : Multiset ℂ) = (Finset.univ.val.map w) := by
  set s : Multiset ℂ := Finset.univ.val.map z with hs
  set t : Multiset ℂ := Finset.univ.val.map w with ht
  have hscard : s.card = N := by simp [s]
  have htcard : t.card = N := by simp [t]
  have hes : ∀ k, k ≤ N → s.esymm k = t.esymm k := by
    intro k hk
    rw [hs, ht]; exact h k hk
  have hpoly : (s.map (fun a => (X - C a : ℂ[X]))).prod
      = (t.map (fun a => (X - C a : ℂ[X]))).prod := by
    apply Polynomial.ext
    intro k
    rcases lt_or_ge N k with hk | hk
    · rw [coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_multiset_prod_X_sub_C_eq_card, hscard]; exact hk),
        coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_multiset_prod_X_sub_C_eq_card, htcard]; exact hk)]
    · have hks : k ≤ Multiset.card s := by rw [hscard]; exact hk
      have hkt : k ≤ Multiset.card t := by rw [htcard]; exact hk
      rw [Multiset.prod_X_sub_C_coeff s hks, Multiset.prod_X_sub_C_coeff t hkt]
      rw [hscard, htcard, hes (N - k) (Nat.sub_le N k)]
  calc s = (s.map (fun a => (X - C a : ℂ[X]))).prod.roots :=
        (roots_multiset_prod_X_sub_C s).symm
    _ = (t.map (fun a => (X - C a : ℂ[X]))).prod.roots := by rw [hpoly]
    _ = t := roots_multiset_prod_X_sub_C t

end Work.BW

end

/- SOURCE: Submission.Work.BW.multiset_eq_of_powSum_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Power sums determine a multiset of complex numbers

If two multisets `s`, `t` of complex numbers have the same cardinality `n` and the same power
sums `∑ z ^ m` for every `1 ≤ m ≤ n`, then `s = t`.

The proof reduces to the classical statement that the first `n` power sums determine the
elementary symmetric functions `e_1, …, e_n` (Newton's identities), which in turn determine the
characteristic polynomial `∏ (X - z)` of the multiset, hence its root multiset.

Concretely:

* `powSum_map_univ` rewrites a power sum of a `Fin N`-indexed family as an ordinary finite sum;
* `multiset_eq_of_powSum_eq_fin` is the `Fin N`-indexed form of the theorem: Newton's identities
  (from `esymm_mul_powSum`) give equality of all elementary symmetric functions by strong
  induction on the degree, and `multiset_eq_of_esymm_eq` converts that into equality of multisets;
* `multiset_eq_of_powSum_eq` enumerates an arbitrary multiset by `Fin n`
  (`exists_fin_index_map`) and applies the indexed result.
-/

namespace Work.BW

/-- The `m`-th power sum of the multiset `{z 0, …, z (N-1)}` is the ordinary finite sum of the
`m`-th powers. -/
theorem powSum_map_univ {N : ℕ} (z : Fin N → ℂ) (m : ℕ) :
    ((Finset.univ.val.map z).map (fun x => x ^ m)).sum = ∑ i, z i ^ m := by
  rw [Multiset.map_map]
  exact Finset.sum_map_val Finset.univ (fun i => z i ^ m)

/-- **Power sums determine a `Fin N`-indexed multiset.** If `z` and `w` have equal power sums
`∑ i, z i ^ m = ∑ i, w i ^ m` for all `1 ≤ m ≤ N`, then the underlying multisets agree. -/
theorem multiset_eq_of_powSum_eq_fin {N : ℕ} (z w : Fin N → ℂ)
    (h : ∀ m, 1 ≤ m → m ≤ N → (∑ i, z i ^ m) = (∑ i, w i ^ m)) :
    (Finset.univ.val.map z : Multiset ℂ) = (Finset.univ.val.map w) := by
  -- Newton's identities, by strong induction on the degree `k`, give equality of the
  -- elementary symmetric functions `e_k` for all `k ≤ N`.
  have hE : ∀ k, k ≤ N → (Finset.univ.val.map z).esymm k = (Finset.univ.val.map w).esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0; simp
      · have hz := esymm_mul_powSum z k
        have hw := esymm_mul_powSum w k
        -- The right hand sides agree term by term: `e_{a.1}` by the induction hypothesis
        -- (`a.1 < k`), and the power sum `∑ i, z i ^ a.2` by the hypothesis (`1 ≤ a.2 ≤ N`).
        have hsum : (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 * (Finset.univ.val.map z).esymm a.1 * (∑ i, z i ^ a.2))
            = (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 * (Finset.univ.val.map w).esymm a.1 * (∑ i, w i ^ a.2)) := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          have hlt : a.1 < k := (Finset.mem_filter.mp ha).2
          have hsum_eq : a.1 + a.2 = k :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
          have h1 : (Finset.univ.val.map z).esymm a.1 = (Finset.univ.val.map w).esymm a.1 :=
            ih a.1 hlt (le_trans (le_of_lt hlt) hk)
          have h2 : (∑ i, z i ^ a.2) = (∑ i, w i ^ a.2) := by
            apply h a.2
            · omega
            · omega
          rw [h1, h2]
        have hkne : (k : ℂ) ≠ 0 := by
          have : k ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
          exact_mod_cast this
        have hkey : (k : ℂ) * (Finset.univ.val.map z).esymm k
            = (k : ℂ) * (Finset.univ.val.map w).esymm k := by
          rw [hz, hsum, ← hw]
        exact mul_left_cancel₀ hkne hkey
  exact multiset_eq_of_esymm_eq z w hE

/-- **Newton's identities (multiset form) determine the multiset.** Two multisets of complex
numbers of the same cardinality and with the same power sums of degrees `1, …, n` are equal. -/
theorem multiset_eq_of_powSum_eq {s t : Multiset ℂ} (hcard : s.card = t.card)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ s.card →
      (s.map (fun z => z ^ m)).sum = (t.map (fun z => z ^ m)).sum) : s = t := by
  -- Enumerate both multisets by `Fin s.card`.
  obtain ⟨z, hz⟩ := exists_fin_index_map s s.card rfl
  obtain ⟨w, hw⟩ := exists_fin_index_map t s.card hcard.symm
  have hzw : (Finset.univ.val.map z : Multiset ℂ) = (Finset.univ.val.map w) := by
    apply multiset_eq_of_powSum_eq_fin z w
    intro m hm1 hmN
    rw [← powSum_map_univ z m, ← powSum_map_univ w m,
        congrArg (fun u => (u.map (fun x => x ^ m)).sum) hz,
        congrArg (fun u => (u.map (fun x => x ^ m)).sum) hw,
        h m hm1 hmN]
  exact hz.symm.trans (hzw.trans hw)

end Work.BW

end

/- SOURCE: Submission.Work.BW.roots_map_conj_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Complex conjugation permutes the complex roots (with multiplicity) of a polynomial
with integer coefficients: if `z` is a root of `P` then so is `conj z`, and conversely. -/
theorem roots_map_conj_eq (P : Polynomial ℤ) :
    ((P.map (Int.castRingHom ℂ)).roots).map (starRingEnd ℂ)
      = (P.map (Int.castRingHom ℂ)).roots := by
  -- Conjugation fixes the integer cast, so conjugating the complexified polynomial
  -- gives back the same polynomial.
  have hcomp : (starRingEnd ℂ : ℂ →+* ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by
    ext n
    simp
  -- Over the algebraically closed field `ℂ` the polynomial splits, so `roots_map`
  -- computes the roots of the conjugated polynomial as the conjugated roots.
  have hsplit := IsAlgClosed.splits (P.map (Int.castRingHom ℂ))
  rw [← hsplit.roots_map (starRingEnd ℂ : ℂ →+* ℂ), Polynomial.map_map, hcomp]

end Work.BW

end

/- SOURCE: Submission.Work.BW.nonreciprocal_measure_gt -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-! ## Auxiliary lemmas about multisets of real / complex numbers -/

private theorem bwLocal38_nrm_sum_sub {α β : Type*} [AddCommGroup β] (s : Multiset α) (f g : α → β) :
    (s.map (fun a => f a - g a)).sum = (s.map f).sum - (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons, ih]
      abel

private theorem bwLocal38_nrm_norm_sum_le {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).sum‖ ≤ (s.map (fun a => ‖f a‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem bwLocal38_nrm_sum_le_sum {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      exact add_le_add (h a (Multiset.mem_cons_self a s))
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

private theorem bwLocal38_nrm_prod_nonneg {α : Type*} (s : Multiset α) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_nonneg (h a (Multiset.mem_cons_self a s))
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

private theorem bwLocal38_nrm_prod_pos {α : Type*} (s : Multiset α) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 < f a) : 0 < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_pos (h a (Multiset.mem_cons_self a s))
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

private theorem bwLocal38_nrm_prod_le_prod {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (h : ∀ a ∈ s, f a ≤ g a) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hfa : 0 ≤ f a := hf a (Multiset.mem_cons_self a s)
      have hga : 0 ≤ g a := le_trans hfa (h a (Multiset.mem_cons_self a s))
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (h a (Multiset.mem_cons_self a s))
        (ih (fun b hb => hf b (Multiset.mem_cons_of_mem hb))
          (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
        (bwLocal38_nrm_prod_nonneg s f fun b hb => hf b (Multiset.mem_cons_of_mem hb)) hga

private theorem bwLocal38_nrm_log_prod {α : Type*} (s : Multiset α) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 < f a) :
    Real.log ((s.map f).prod) = (s.map (fun a => Real.log (f a))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : 0 < f a := h a (Multiset.mem_cons_self a s)
      have hs : 0 < (s.map f).prod := bwLocal38_nrm_prod_pos s f fun b hb => h b (Multiset.mem_cons_of_mem hb)
      rw [Multiset.map_cons, Multiset.prod_cons, Real.log_mul (ne_of_gt ha) (ne_of_gt hs),
        Multiset.map_cons, Multiset.sum_cons, ih fun b hb => h b (Multiset.mem_cons_of_mem hb)]

/-- For a monic integer polynomial the Mahler measure of its image in `ℂ[X]` is the product of
`max 1 ‖z‖` over its complex roots. -/
private theorem bwLocal38_nrm_mahler_map (P : Polynomial ℤ) (hP : P.Monic) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure
      = ((P.map (Int.castRingHom ℂ)).roots.map (fun z => max 1 ‖z‖)).prod := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, hP.leadingCoeff, map_one,
    norm_one, one_mul]

private theorem bwLocal38_nrm_norm_prod {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).prod‖ = (s.map (fun a => ‖f a‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.map_cons, Multiset.prod_cons,
        ih]

/-! ## Elementary real analysis lemmas -/

private theorem bwLocal38_nrm_log_max_one (x : ℝ) (hx : 0 < x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  by_cases h : 1 ≤ x
  · rw [max_eq_right h]
    exact (max_eq_right (Real.log_nonneg h)).symm
  · have h' : x ≤ 1 := le_of_lt (not_le.mp h)
    rw [max_eq_left h', Real.log_one]
    exact (max_eq_left (Real.log_nonpos (le_of_lt hx) h')).symm

private theorem bwLocal38_nrm_abs_one_sub_exp_neg (t : ℝ) :
    |1 - Real.exp (-t)| ≤ |t| * Real.exp |t| := by
  by_cases ht : 0 ≤ t
  · have h1 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t); linarith
    have h2 : 0 ≤ 1 - Real.exp (-t) := by
      have h : Real.exp (-t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_zero] at h
      linarith
    rw [abs_of_nonneg h2, abs_of_nonneg ht]
    calc 1 - Real.exp (-t) ≤ t := h1
      _ = 1 * t := by ring
      _ ≤ Real.exp t * t := mul_le_mul_of_nonneg_right (Real.one_le_exp ht) ht
      _ = t * Real.exp t := by ring
  · have ht' : t < 0 := not_le.mp ht
    have h1 : Real.exp (-t) - 1 ≤ (-t) * Real.exp (-t) := by
      have hle : 1 + t ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
      have hmul : (1 + t) * Real.exp (-t) ≤ 1 := by
        calc (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp : (1 + t) * Real.exp (-t) = Real.exp (-t) + t * Real.exp (-t) := by ring
      linarith [hmul, hexp]
    have h2 : 1 - Real.exp (-t) ≤ 0 := by
      have hpos : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
      linarith
    rw [abs_of_nonpos h2, abs_of_neg ht']
    linarith [h1]

private theorem bwLocal38_nrm_exp_sq_inv_pow (x : ℝ) (hx : 0 < x) (m : ℕ) :
    ((x ^ 2)⁻¹) ^ m = Real.exp (-(2 * (m : ℝ) * Real.log x)) := by
  have h2 : x ^ 2 = Real.exp (2 * Real.log x) := by
    have h : Real.exp (2 * Real.log x) = x ^ 2 := by
      rw [show (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx]
    exact h.symm
  rw [h2, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1
  ring

/-! ## The analytic estimate -/

/-- If `S` is a conjugation-invariant multiset of nonzero complex numbers, all of whose elements
have `|log ‖z‖|` summing to at most `2 * δ`, then the `m`-th power sum of `S` differs from the
`m`-th power sum of the multiset of inverses by at most `4 m δ exp (6 m δ)`. -/
private theorem bwLocal38_nrm_pow_sum_sub_inv_bound (S : Multiset ℂ) (δ : ℝ) (m : ℕ)
    (hne : ∀ z ∈ S, z ≠ 0)
    (hconj : S.map (starRingEnd ℂ) = S)
    (hlog : (S.map (fun z => |Real.log ‖z‖|)).sum ≤ 2 * δ) :
    ‖(S.map (fun z => z ^ m)).sum - (S.map (fun z => (z⁻¹) ^ m)).sum‖
      ≤ 4 * (m : ℝ) * δ * Real.exp (6 * (m : ℝ) * δ) := by
  have hsingle : ∀ z ∈ S, |Real.log ‖z‖| ≤ 2 * δ := by
    have hnonneg : ∀ x ∈ S.map (fun z => |Real.log ‖z‖|), 0 ≤ x := by
      intro x hx
      obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.mp hx
      exact abs_nonneg _
    intro z hz
    have hmem : |Real.log ‖z‖| ∈ S.map (fun z => |Real.log ‖z‖|) :=
      Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    exact le_trans (Multiset.single_le_sum hnonneg _ hmem) hlog
  -- rewrite the sum of inverses as a "conjugate-swapped" sum
  have hmap1 : S.map (fun z => (z⁻¹) ^ m)
      = S.map (fun z => (starRingEnd ℂ z) ^ m * ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m) := by
    refine Multiset.map_congr rfl ?_
    intro z _
    rw [Complex.inv_def, mul_pow]
    congr 2
    rw [Complex.normSq_eq_norm_sq]
  have hmap2 : S.map (fun z => (starRingEnd ℂ z) ^ m * ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m)
      = S.map (fun z => z ^ m * ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m) := by
    conv_lhs => rw [← hconj]
    simp only [Multiset.map_map, Function.comp_apply]
    refine Multiset.map_congr rfl ?_
    intro z _
    have h1 : (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := by simp
    simp only [h1, Complex.norm_conj]
  have hsum_inv : (S.map (fun z => (z⁻¹) ^ m)).sum
      = (S.map (fun z => z ^ m * ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m)).sum := by
    rw [hmap1, hmap2]
  have hdiff : (S.map (fun z => z ^ m)).sum - (S.map (fun z => (z⁻¹) ^ m)).sum
      = (S.map (fun z => z ^ m * (1 - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m))).sum := by
    rw [hsum_inv, ← bwLocal38_nrm_sum_sub]
    refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro z _
    ring
  -- pointwise estimate
  have hpoint : ∀ z ∈ S, ‖z ^ m * (1 - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m)‖
      ≤ (2 * (m : ℝ) * Real.exp (6 * (m : ℝ) * δ)) * |Real.log ‖z‖| := by
    intro z hz
    have hz0 : z ≠ 0 := hne z hz
    have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlamle : |Real.log ‖z‖| ≤ 2 * δ := hsingle z hz
    have hρexp : Real.exp (Real.log ‖z‖) = ‖z‖ := Real.exp_log hρ
    have hc : ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m
        = ((Real.exp (-(2 * (m : ℝ) * Real.log ‖z‖)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, bwLocal38_nrm_exp_sq_inv_pow ‖z‖ hρ m]
    have hnorm_z : ‖z ^ m‖ = Real.exp ((m : ℝ) * Real.log ‖z‖) := by
      rw [norm_pow]
      conv_lhs => rw [← hρexp]
      rw [← Real.exp_nat_mul]
    have hnorm1 : ‖(1 : ℂ) - ((Real.exp (-(2 * (m : ℝ) * Real.log ‖z‖)) : ℝ) : ℂ)‖
        = |1 - Real.exp (-(2 * (m : ℝ) * Real.log ‖z‖))| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_def, Complex.normSq_ofReal,
        ← pow_two, Real.sqrt_sq_eq_abs]
    have hb1 : ‖(1 : ℂ) - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m‖
        ≤ 2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|) := by
      rw [hc, hnorm1]
      have h := bwLocal38_nrm_abs_one_sub_exp_neg (2 * (m : ℝ) * Real.log ‖z‖)
      have ht : |2 * (m : ℝ) * Real.log ‖z‖| = 2 * (m : ℝ) * |Real.log ‖z‖| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Nat.cast_nonneg m)]
      rwa [ht] at h
    have hstep : Real.exp ((m : ℝ) * Real.log ‖z‖)
          * (2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|))
        ≤ 2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (3 * (m : ℝ) * |Real.log ‖z‖|) := by
      have hexplt : Real.exp ((m : ℝ) * Real.log ‖z‖)
          ≤ Real.exp ((m : ℝ) * |Real.log ‖z‖|) := by
        refine Real.exp_le_exp.mpr ?_
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [le_abs_self (Real.log ‖z‖)]
      have hstep1 : Real.exp ((m : ℝ) * Real.log ‖z‖)
            * (2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|))
          = 2 * (m : ℝ) * |Real.log ‖z‖|
            * (Real.exp ((m : ℝ) * Real.log ‖z‖) * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|)) := by
        ring
      have hstep2 : Real.exp ((m : ℝ) * |Real.log ‖z‖|)
            * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|)
          = Real.exp (3 * (m : ℝ) * |Real.log ‖z‖|) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hstep1]
      calc 2 * (m : ℝ) * |Real.log ‖z‖|
              * (Real.exp ((m : ℝ) * Real.log ‖z‖) * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|))
          ≤ 2 * (m : ℝ) * |Real.log ‖z‖|
              * (Real.exp ((m : ℝ) * |Real.log ‖z‖|) * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexplt (Real.exp_nonneg _))
              (by positivity)
        _ = 2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (3 * (m : ℝ) * |Real.log ‖z‖|) := by
            rw [hstep2]
    calc ‖z ^ m * (1 - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m)‖
        = ‖z ^ m‖ * ‖(1 : ℂ) - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m‖ := norm_mul _ _
      _ ≤ Real.exp ((m : ℝ) * Real.log ‖z‖)
            * (2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (2 * (m : ℝ) * |Real.log ‖z‖|)) := by
          rw [hnorm_z]
          exact mul_le_mul_of_nonneg_left hb1 (Real.exp_nonneg _)
      _ ≤ 2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (3 * (m : ℝ) * |Real.log ‖z‖|) := hstep
      _ ≤ 2 * (m : ℝ) * |Real.log ‖z‖| * Real.exp (6 * (m : ℝ) * δ) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith [hlamle, hm0]
      _ = (2 * (m : ℝ) * Real.exp (6 * (m : ℝ) * δ)) * |Real.log ‖z‖| := by ring
  calc ‖(S.map (fun z => z ^ m)).sum - (S.map (fun z => (z⁻¹) ^ m)).sum‖
      = ‖(S.map (fun z => z ^ m * (1 - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m))).sum‖ := by rw [hdiff]
    _ ≤ (S.map (fun z => ‖z ^ m * (1 - ((((‖z‖ ^ 2)⁻¹ : ℝ)) : ℂ) ^ m)‖)).sum :=
        bwLocal38_nrm_norm_sum_le _ _
    _ ≤ (S.map (fun z => (2 * (m : ℝ) * Real.exp (6 * (m : ℝ) * δ)) * |Real.log ‖z‖|)).sum :=
        bwLocal38_nrm_sum_le_sum _ _ _ hpoint
    _ = (2 * (m : ℝ) * Real.exp (6 * (m : ℝ) * δ))
          * (S.map (fun z => |Real.log ‖z‖|)).sum := Multiset.sum_map_mul_left
    _ ≤ (2 * (m : ℝ) * Real.exp (6 * (m : ℝ) * δ)) * (2 * δ) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 4 * (m : ℝ) * δ * Real.exp (6 * (m : ℝ) * δ) := by ring

/-- **Cassels–Smyth–Breusch, explicit form.** A monic *irreducible* integer polynomial of degree
`n ≥ 2` whose multiset of complex roots is *not* closed under `z ↦ z⁻¹` (equivalently: is not a
reciprocal polynomial, hence also not cyclotomic) has Mahler measure bounded away from `1`,
namely `M(P) > 1 + 1/(52 n log 6n)`.

(Note that irreducibility and `degree > 1` give `P.coeff 0 ≠ 0`, so that `z ↦ z⁻¹` is defined on
every root — cf. `Work.BW.root_ne_zero_of_natDegree_gt_one` — which is why the hypothesis
`hnrec` is the right formulation of "not inversion-closed".  Without it, `P = X ^ 2` would be a
counterexample.)

The proof is the classical elementary argument.  Assuming `M(P) ≤ 1 + δ` with
`δ = 1/(52 n log 6n)`, the Mahler-measure bound forces every root `z` to satisfy
`|log ‖z‖| ≤ 2 δ`, with `∑_z |log ‖z‖| ≤ 2 δ`.  Then
`∑_z z^m - ∑_z z^{-m} = ∑_z z^m (1 - ‖z‖^{-2m})` (using that the multiset of roots is invariant
under complex conjugation) is a rational integer of absolute value at most
`4 m δ exp (6 m δ) < 1` for `1 ≤ m ≤ n`, hence vanishes.  Since the power sums `∑_z z^m`,
`m ≤ n`, determine the multiset of roots, the involution `z ↦ z⁻¹` permutes the roots, which
contradicts `hnrec`. -/
theorem nonreciprocal_measure_gt (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree)
    (hnrec : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots,
      ∀ w ∈ (P.map (Int.castRingHom ℂ)).roots, z * w ≠ 1) :
    1 + 1 / (52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ)))
      < (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨hroot_ne, hprod_roots, -, hcoeff0_ne⟩ := roots_facts P hP hirr hdeg
  set n : ℕ := P.natDegree with hn
  set Q : Polynomial ℂ := P.map (Int.castRingHom ℂ) with hQ
  set δ : ℝ := 1 / (52 * (n : ℝ) * Real.log (6 * (n : ℝ))) with hδ
  have hn2 : 2 ≤ n := hdeg
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hQmonic : Q.Monic := by rw [hQ]; exact hP.map _
  have hQne : Q ≠ 0 := hQmonic.ne_zero
  have hndeg : Q.natDegree = n := by
    rw [hQ, hn]
    exact Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) P
  have hcard : Q.roots.card = n := by
    rw [← hndeg]
    exact (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits Q)
  have hroots_ne : Q.roots ≠ 0 := by
    intro h
    have hz : Q.roots.card = 0 := by rw [h]; rfl
    omega
  have hlog12 : (2 : ℝ) ≤ Real.log 12 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 12)]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      simpa using Real.exp_nat_mul 1 2
    rw [h2]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hlog6n : (2 : ℝ) ≤ Real.log (6 * (n : ℝ)) := by
    have h6n : 12 ≤ 6 * (n : ℝ) := by
      have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    exact le_trans hlog12 (Real.log_le_log (by norm_num) h6n)
  have hlog2 : (3 : ℝ) / 52 ≤ Real.log 2 := by
    have h : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hmain : 1 + δ < Q.mahlerMeasure := by
    by_contra hcon
    rw [not_lt] at hcon
    have hmahler : Q.mahlerMeasure = (Q.roots.map (fun z => max 1 ‖z‖)).prod := by
      rw [hQ]
      exact bwLocal38_nrm_mahler_map P hP
    have hprod_le : (Q.roots.map (fun z => ‖z‖)).prod ≤ Q.mahlerMeasure := by
      rw [hmahler]
      exact bwLocal38_nrm_prod_le_prod Q.roots _ _ (fun z _ => norm_nonneg z)
        (fun z _ => le_max_right 1 ‖z‖)
    have hprod_prod : Q.roots.prod = (-1 : ℂ) ^ n * ((P.coeff 0 : ℤ) : ℂ) := hprod_roots
    have hbound_coeff : ‖(((P.coeff 0 : ℤ)) : ℂ)‖ ≤ 1 + δ := by
      have h1 : ‖(-1 : ℂ) ^ n * ((P.coeff 0 : ℤ) : ℂ)‖ = ‖(((P.coeff 0 : ℤ)) : ℂ)‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [← h1]
      calc ‖(-1 : ℂ) ^ n * ((P.coeff 0 : ℤ) : ℂ)‖ = (Q.roots.map (fun z => ‖z‖)).prod := by
            rw [← hprod_prod]
            simpa using bwLocal38_nrm_norm_prod Q.roots (fun z => z)
        _ ≤ Q.mahlerMeasure := hprod_le
        _ ≤ 1 + δ := hcon
    have hkZ : (|P.coeff 0| : ℤ) = 1 := by
      have h3 : (1 : ℝ) ≤ ‖(((P.coeff 0 : ℤ)) : ℂ)‖ := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        have h0 : (0 : ℤ) < |P.coeff 0| := abs_pos.mpr hcoeff0_ne
        have h1 : (1 : ℤ) ≤ |P.coeff 0| := by omega
        exact_mod_cast h1
      have h4 : ‖(((P.coeff 0 : ℤ)) : ℂ)‖ < 2 := by
        have hδlt1 : δ < 1 := by
          have h104 : (104 : ℝ) ≤ 52 * (n : ℝ) * Real.log (6 * (n : ℝ)) := by
            have h1 : (104 : ℝ) ≤ 52 * Real.log (6 * (n : ℝ)) := by linarith [hlog6n]
            calc (104 : ℝ) = 1 * 104 := by ring
              _ ≤ (n : ℝ) * (52 * Real.log (6 * (n : ℝ))) :=
                  mul_le_mul hn1 h1 (by norm_num) (by linarith)
              _ = 52 * (n : ℝ) * Real.log (6 * (n : ℝ)) := by ring
          rw [hδ, div_lt_one (by positivity)]
          linarith
        linarith
      rw [Complex.norm_intCast] at h3 h4
      have h5 : ((|P.coeff 0| : ℤ) : ℝ) < 2 := by
        rw [Int.cast_abs]; exact h4
      have h6 : (1 : ℝ) ≤ ((|P.coeff 0| : ℤ) : ℝ) := by
        rw [Int.cast_abs]; exact h3
      have h7 : (1 : ℤ) ≤ |P.coeff 0| := by exact_mod_cast h6
      have h8 : (|P.coeff 0| : ℤ) < 2 := by exact_mod_cast h5
      omega
    have h0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1 :=
      (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hkZ
    have hnorm_coeff : ‖(((P.coeff 0 : ℤ)) : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs, hkZ, Int.cast_one]
    have hprod_norm : (Q.roots.map (fun z => ‖z‖)).prod = 1 := by
      have h1 : ‖Q.roots.prod‖ = (Q.roots.map (fun z => ‖z‖)).prod := by
        simpa using bwLocal38_nrm_norm_prod Q.roots (fun z => z)
      rw [hprod_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h1
      rw [← h1, hnorm_coeff]
    have hlog_zero : (Q.roots.map (fun z => Real.log ‖z‖)).sum = 0 := by
      rw [← bwLocal38_nrm_log_prod Q.roots (fun z => ‖z‖) (fun z hz => norm_pos_iff.mpr (hroot_ne z hz)),
        hprod_norm, Real.log_one]
    have hlog_max : (Q.roots.map (fun z => max 0 (Real.log ‖z‖))).sum ≤ δ := by
      have h1 : (Q.roots.map (fun z => max 0 (Real.log ‖z‖))).sum
          = Real.log ((Q.roots.map (fun z => max 1 ‖z‖)).prod) := by
        rw [bwLocal38_nrm_log_prod Q.roots (fun z => max 1 ‖z‖)
          (fun z _ => lt_of_lt_of_le one_pos (le_max_left _ _))]
        refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
        intro z hz
        exact (bwLocal38_nrm_log_max_one ‖z‖ (norm_pos_iff.mpr (hroot_ne z hz))).symm
      rw [h1, ← hmahler]
      calc Real.log Q.mahlerMeasure ≤ Q.mahlerMeasure - 1 :=
            Real.log_le_sub_one_of_pos (mahlerMeasure_pos_of_ne_zero hQne)
        _ ≤ δ := by linarith
    have hlog_sum : (Q.roots.map (fun z => |Real.log ‖z‖|)).sum ≤ 2 * δ := by
      have h1 : (Q.roots.map (fun z => |Real.log ‖z‖|)).sum
          = (Q.roots.map (fun z => 2 * max 0 (Real.log ‖z‖) - Real.log ‖z‖)).sum := by
        refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
        intro z _
        by_cases h : 0 ≤ Real.log ‖z‖
        · rw [abs_of_nonneg h, max_eq_right h]; ring
        · have h' : Real.log ‖z‖ < 0 := not_le.mp h
          rw [abs_of_neg h', max_eq_left (le_of_lt h')]; ring
      rw [h1, bwLocal38_nrm_sum_sub]
      have h2 : (Q.roots.map (fun z => 2 * max 0 (Real.log ‖z‖))).sum
          = 2 * (Q.roots.map (fun z => max 0 (Real.log ‖z‖))).sum :=
        Multiset.sum_map_mul_left
      rw [h2, hlog_zero]
      linarith
    have hsingle : ∀ z ∈ Q.roots, |Real.log ‖z‖| ≤ 2 * δ := by
      have hnonneg : ∀ x ∈ Q.roots.map (fun z => |Real.log ‖z‖|), 0 ≤ x := by
        intro x hx
        obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.mp hx
        exact abs_nonneg _
      intro z hz
      have hmem : |Real.log ‖z‖| ∈ Q.roots.map (fun z => |Real.log ‖z‖|) :=
        Multiset.mem_map.mpr ⟨z, hz, rfl⟩
      exact le_trans (Multiset.single_le_sum hnonneg _ hmem) hlog_sum
    have hconj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
      rw [hQ]
      exact roots_map_conj_eq P
    have hnum : ∀ m : ℕ, 1 ≤ m → m ≤ n →
        4 * (m : ℝ) * δ * Real.exp (6 * (m : ℝ) * δ) < 1 := by
      intro m hm1 hmn
      have hmle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hA : (104 : ℝ) * (n : ℝ) ≤ 52 * (n : ℝ) * Real.log (6 * (n : ℝ)) := by
        have h1 : (104 : ℝ) ≤ 52 * Real.log (6 * (n : ℝ)) := by linarith [hlog6n]
        calc (104 : ℝ) * (n : ℝ) = (n : ℝ) * 104 := by ring
          _ ≤ (n : ℝ) * (52 * Real.log (6 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 52 * (n : ℝ) * Real.log (6 * (n : ℝ)) := by ring
      have hδle : δ ≤ 1 / (104 * (n : ℝ)) := by
        rw [hδ, one_div_le_one_div (by positivity) (by positivity)]
        exact hA
      have hmδ : (m : ℝ) * δ ≤ 1 / 104 := by
        have hmul : (m : ℝ) * δ ≤ (n : ℝ) * (1 / (104 * (n : ℝ))) :=
          mul_le_mul hmle hδle (le_of_lt hδpos) (by positivity)
        have hnf : (n : ℝ) * (1 / (104 * (n : ℝ))) = 1 / 104 := by field_simp
        linarith [hmul, hnf]
      have hexp : Real.exp (6 * (m : ℝ) * δ) ≤ 2 := by
        have h6 : 6 * (m : ℝ) * δ ≤ Real.log 2 := by
          have h61 : 6 * (m : ℝ) * δ ≤ 6 * (1 / 104) := by linarith
          linarith [h61, hlog2]
        calc Real.exp (6 * (m : ℝ) * δ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h6
          _ = 2 := Real.exp_log (by norm_num)
      have h4 : 4 * (m : ℝ) * δ ≤ 1 / 26 := by linarith
      calc 4 * (m : ℝ) * δ * Real.exp (6 * (m : ℝ) * δ) ≤ (1 / 26) * 2 :=
            mul_le_mul h4 hexp (Real.exp_nonneg _) (by norm_num)
        _ = 1 / 13 := by norm_num
        _ < 1 := by norm_num
    have hpq : ∀ m : ℕ, 1 ≤ m → m ≤ Q.roots.card →
        (Q.roots.map (fun z => z ^ m)).sum = (Q.roots.map (fun z => (z⁻¹) ^ m)).sum := by
      intro m hm1 hmc
      have hmn : m ≤ n := by rw [← hcard]; exact hmc
      obtain ⟨c1, hc1⟩ := pow_sum_roots_int P hP m
      obtain ⟨c2, hc2⟩ := inv_pow_sum_roots_int P hP h0 m
      rw [← hQ] at hc1 hc2
      have hb := bwLocal38_nrm_pow_sum_sub_inv_bound Q.roots δ m (fun z hz => hroot_ne z hz) hconj hlog_sum
      have hlt := hnum m hm1 hmn
      have hceq : (c1 : ℂ) = (c2 : ℂ) := by
        by_contra hne
        have hneZ : c1 ≠ c2 := fun h => hne (by rw [h])
        have heq : (Q.roots.map (fun z => z ^ m)).sum - (Q.roots.map (fun z => (z⁻¹) ^ m)).sum
            = (c1 : ℂ) - (c2 : ℂ) := by rw [hc1, hc2]
        have hge1 : (1 : ℝ) ≤ ‖(c1 : ℂ) - (c2 : ℂ)‖ := by
          have hsub : (c1 : ℂ) - (c2 : ℂ) = ((c1 - c2 : ℤ) : ℂ) := (Int.cast_sub c1 c2).symm
          rw [hsub, Complex.norm_intCast, ← Int.cast_abs]
          have h0' : (0 : ℤ) < |c1 - c2| := abs_pos.mpr (sub_ne_zero.mpr hneZ)
          have h1' : (1 : ℤ) ≤ |c1 - c2| := by omega
          exact_mod_cast h1'
        rw [heq] at hb
        linarith
      rw [hc1, hc2, hceq]
    have hS : Q.roots = Q.roots.map (fun z => z⁻¹) := by
      refine multiset_eq_of_powSum_eq (by simp) ?_
      intro m hm1 hmc
      rw [Multiset.map_map]
      simp only [Function.comp_apply]
      exact hpq m hm1 hmc
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hzn : z ≠ 0 := hroot_ne z hz
    have hzmem : z⁻¹ ∈ Q.roots := by
      have h : z⁻¹ ∈ Q.roots.map (fun z => z⁻¹) := Multiset.mem_map_of_mem _ hz
      rwa [← hS] at h
    exact hnrec z hz z⁻¹ hzmem (mul_inv_cancel₀ hzn)
  rw [hδ, hn, hQ] at hmain
  exact hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.mahlerInversionClosed -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- Evaluation identity for the reverse polynomial: for `p : ℚ[X]` with nonzero constant
coefficient and `x : ℂ`, `x ≠ 0`, one has `(reverse p)(x) = x ^ p.natDegree * p(x⁻¹)`. -/
private lemma bwLocal39_aeval_reverse_eq (p : Polynomial ℚ) {x : ℂ} (hx : x ≠ 0)
    (hp0 : p.coeff 0 ≠ 0) :
    (aeval x) (reverse p) = x ^ p.natDegree * (aeval x⁻¹) p := by
  letI : Invertible x := invertibleOfNonzero hx
  have hnd : (reverse p).natDegree = p.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hp0), tsub_zero]
  have hrefl : reflect ((reverse p).natDegree) (reverse p) = p := by
    rw [hnd]
    show reflect p.natDegree (reflect p.natDegree p) = p
    exact reflect_reflect
  have hkey := eval₂_reflect_mul_pow (algebraMap ℚ ℂ) x ((reverse p).natDegree) (reverse p) le_rfl
  rw [hrefl, hnd, invOf_eq_inv x] at hkey
  rw [aeval_def, aeval_def, ← hkey]
  ring

theorem mahlerInversionClosed (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree)
    (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      1 + 1 / (52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ))))
    {z : ℂ} (hz : (P.map (Int.castRingHom ℂ)).IsRoot z) :
    (P.map (Int.castRingHom ℂ)).IsRoot z⁻¹ := by
  obtain ⟨hroot_ne, -, -, hc0⟩ := roots_facts P hP hirr hdeg
  set Q : Polynomial ℂ := P.map (Int.castRingHom ℂ) with hQ
  have hQne : Q ≠ 0 := by rw [hQ]; exact (hP.map _).ne_zero
  -- #### Step 1: under the small-measure hypothesis two roots are mutual inverses.
  have hpair : ∃ a b : ℂ, a ∈ Q.roots ∧ b ∈ Q.roots ∧ a * b = 1 := by
    by_contra hcon
    have hnrec : ∀ a ∈ (P.map (Int.castRingHom ℂ)).roots,
        ∀ b ∈ (P.map (Int.castRingHom ℂ)).roots, a * b ≠ 1 := by
      intro a ha b hb h
      exact hcon ⟨a, b, by rwa [← hQ] at ha, by rwa [← hQ] at hb, h⟩
    have hgt := nonreciprocal_measure_gt P hP hirr hdeg hnrec
    linarith
  obtain ⟨a, b, ha, hb, hab⟩ := hpair
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab
  have hba : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have hz0 : z ≠ 0 := by
    have hzmem : z ∈ Q.roots := (mem_roots hQne).mpr hz
    rw [hQ] at hzmem
    exact hroot_ne z hzmem
  -- #### Step 2: pass to `ℚ` and use `minpoly` + the reverse polynomial.
  set p : Polynomial ℚ := P.map (Int.castRingHom ℚ) with hp
  have hpmonic : p.Monic := by rw [hp]; exact hP.map _
  have hpirr : Irreducible p := by
    rw [hp]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.isPrimitive).mp hirr
  have hpcoeff0 : p.coeff 0 ≠ 0 := by
    rw [hp, coeff_map]
    exact Int.cast_ne_zero.mpr hc0
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
    ext n; simp
  have hQp : Q = p.map (algebraMap ℚ ℂ) := by
    rw [hQ, hp, Polynomial.map_map, hcomp]
  -- `a` and `b = a⁻¹` are roots of `p`.
  have ha_aeval : (aeval a) p = 0 := by
    have hroot : (p.map (algebraMap ℚ ℂ)).IsRoot a := by
      rw [← hQp]; exact (mem_roots hQne).mp ha
    rw [IsRoot.def] at hroot
    rwa [← eval₂_eq_eval_map, ← aeval_def] at hroot
  have hb_aeval : (aeval b) p = 0 := by
    have hroot : (p.map (algebraMap ℚ ℂ)).IsRoot b := by
      rw [← hQp]; exact (mem_roots hQne).mp hb
    rw [IsRoot.def] at hroot
    rwa [← eval₂_eq_eval_map, ← aeval_def] at hroot
  have ha_inv_aeval : (aeval a⁻¹) p = 0 := by
    rwa [hba] at hb_aeval
  have hmin : minpoly ℚ a = p :=
    (minpoly.eq_of_irreducible_of_monic hpirr ha_aeval hpmonic).symm
  -- the reverse polynomial vanishes at `a`
  have hrev : (aeval a) (reverse p) = 0 := by
    have h := bwLocal39_aeval_reverse_eq p ha0 hpcoeff0
    rw [ha_inv_aeval, mul_zero] at h
    exact h
  have hdvdp : p ∣ reverse p := by
    have h := minpoly.dvd ℚ a hrev
    rwa [hmin] at h
  obtain ⟨c, hc⟩ : ∃ c : ℚ, reverse p = p * C c :=
    ⟨(reverse p).leadingCoeff,
      eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hpmonic hdvdp (reverse_natDegree_le p)⟩
  -- the reverse polynomial also vanishes at `z`
  have hz_aeval : (aeval z) p = 0 := by
    have hroot : (p.map (algebraMap ℚ ℂ)).IsRoot z := by
      rw [← hQp]; exact hz
    rw [IsRoot.def] at hroot
    rwa [← eval₂_eq_eval_map, ← aeval_def] at hroot
  have hzrev : (aeval z) (reverse p) = 0 := by
    rw [hc, map_mul, hz_aeval, zero_mul]
  -- #### Step 3: conclude `z⁻¹` is a root.
  have hgoal : (aeval z⁻¹) p = 0 := by
    have h := bwLocal39_aeval_reverse_eq p hz0 hpcoeff0
    rw [hzrev] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hz0)
  rw [hQp, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
  exact hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.fejer_cos_sum_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- Incrementing the bound of a double `range` sum peels off the last row, the last
column and the corner term. -/
private lemma bwLocal40_sum_double_succ {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1), f j l)
      = (∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, f j l)
        + (∑ j ∈ Finset.range n, f j n) + (∑ l ∈ Finset.range n, f n l) + f n n := by
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib]
  abel

/-- Reflection of a sum: `∑_{l<n} g(n-l) = ∑_{k<n} g(k+1)`. -/
private lemma bwLocal40_cos_reflect_sum (n : ℕ) (ψ : ℝ) :
    (∑ l ∈ Finset.range n, Real.cos (((n - l : ℕ) : ℝ) * ψ))
      = ∑ k ∈ Finset.range n, Real.cos (((k:ℝ)+1) * ψ) := by
  rw [← Finset.sum_range_reflect (fun k => Real.cos (((k:ℝ)+1)*ψ)) n]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < n := Finset.mem_range.mp hl
  congr 1
  have hcast : ((n - 1 - l : ℕ) : ℝ) + 1 = ((n - l : ℕ) : ℝ) := by
    have h1 : n - 1 - l + 1 = n - l := by omega
    rw [← h1]; push_cast; ring
  rw [← hcast]

/-- The column sum of the Fejér double sum. -/
private lemma bwLocal40_cos_col_sum (n : ℕ) (ψ : ℝ) :
    (∑ l ∈ Finset.range n, Real.cos ((n:ℝ)*ψ - (l:ℝ)*ψ))
      = ∑ k ∈ Finset.range n, Real.cos (((k:ℝ)+1) * ψ) := by
  have h1 : ∀ l ∈ Finset.range n,
      Real.cos ((n:ℝ)*ψ - (l:ℝ)*ψ) = Real.cos (((n-l:ℕ):ℝ)*ψ) := by
    intro l hl
    have hl' : l < n := Finset.mem_range.mp hl
    congr 1
    rw [Nat.cast_sub (le_of_lt hl')]; ring
  rw [Finset.sum_congr rfl h1, bwLocal40_cos_reflect_sum]

/-- The row sum of the Fejér double sum. -/
private lemma bwLocal40_cos_row_sum (n : ℕ) (ψ : ℝ) :
    (∑ j ∈ Finset.range n, Real.cos ((j:ℝ)*ψ - (n:ℝ)*ψ))
      = ∑ k ∈ Finset.range n, Real.cos (((k:ℝ)+1) * ψ) := by
  have h1 : ∀ j ∈ Finset.range n,
      Real.cos ((j:ℝ)*ψ - (n:ℝ)*ψ) = Real.cos (((n-j:ℕ):ℝ)*ψ) := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [show (j:ℝ)*ψ - (n:ℝ)*ψ = -(((n-j:ℕ):ℝ)*ψ) by
      rw [Nat.cast_sub (le_of_lt hj')]; ring]
    rw [Real.cos_neg]
  rw [Finset.sum_congr rfl h1, bwLocal40_cos_reflect_sum]

/-- The Fejér kernel identity in `range` form: the double cosine sum of the first
`K+1` terms equals `(K+1) + 2 ∑_{k<K} (K-k) cos((k+1)ψ)`. -/
private lemma bwLocal40_fejer_aux (K : ℕ) (ψ : ℝ) :
    (∑ j ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1), Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ))
      = ((K:ℝ)+1) + 2 * ∑ k ∈ Finset.range K, (((K:ℝ) - (k:ℝ)) * Real.cos (((k:ℝ)+1)*ψ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hF : (∑ j ∈ Finset.range (K+1+1), ∑ l ∈ Finset.range (K+1+1),
          Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ))
        = (∑ j ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
            Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ))
          + (1 + 2 * ∑ k ∈ Finset.range (K+1), Real.cos (((k:ℝ)+1)*ψ)) := by
      rw [bwLocal40_sum_double_succ (fun j l => Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ)) (K+1)]
      rw [bwLocal40_cos_row_sum (K+1) ψ, bwLocal40_cos_col_sum (K+1) ψ]
      rw [show Real.cos ((((K+1:ℕ)):ℝ)*ψ - (((K+1:ℕ)):ℝ)*ψ) = 1 by
        rw [sub_self, Real.cos_zero]]
      ring
    have hG : ((K:ℝ)+1+1) + 2 * ∑ k ∈ Finset.range (K+1),
          (((K:ℝ)+1 - (k:ℝ)) * Real.cos (((k:ℝ)+1)*ψ))
        = (((K:ℝ)+1) + 2 * ∑ k ∈ Finset.range K,
            (((K:ℝ) - (k:ℝ)) * Real.cos (((k:ℝ)+1)*ψ)))
          + (1 + 2 * ∑ k ∈ Finset.range (K+1), Real.cos (((k:ℝ)+1)*ψ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range K, (((K:ℝ)+1 - (k:ℝ)) * Real.cos (((k:ℝ)+1)*ψ))
          = ∑ k ∈ Finset.range K, (((K:ℝ) - (k:ℝ)) * Real.cos (((k:ℝ)+1)*ψ))
            + ∑ k ∈ Finset.range K, Real.cos (((k:ℝ)+1)*ψ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw [hsplit]
      ring
    push_cast
    rw [hF, hG, ih]

/-- The Fejér double cosine sum is a sum of two squares, hence nonnegative. -/
private lemma bwLocal40_fejer_sumsq (n : ℕ) (ψ : ℝ) :
    (∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ))
      = (∑ j ∈ Finset.range n, Real.cos ((j:ℝ)*ψ))^2
        + (∑ j ∈ Finset.range n, Real.sin ((j:ℝ)*ψ))^2 := by
  have h : ∀ j l : ℕ, Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ)
      = Real.cos ((j:ℝ)*ψ)*Real.cos ((l:ℝ)*ψ) + Real.sin ((j:ℝ)*ψ)*Real.sin ((l:ℝ)*ψ) :=
    fun j l => Real.cos_sub _ _
  simp_rw [h, Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  ring

/-- Rewriting a sum over `Icc 1 n` as a sum over `range n` shifted by one. -/
private lemma bwLocal40_Icc_sum_eq_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ k ∈ Finset.range n, f (k+1) := by
  rw [← Finset.Ico_succ_right_eq_Icc (1:ℕ) n]
  rw [show Order.succ n = n + 1 from by simp]
  rw [Finset.sum_Ico_eq_sum_range f 1 (n+1)]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  ring

/-- **Fejér kernel bound.** The cosine Fejér sum `∑_{k=1}^K (1 - k/(K+1)) cos(2πkθ)` is bounded
below by `-1/2`. Equivalently `1 + 2 * (that sum) = (K+1)⁻¹ * ‖∑_{j=0}^K exp(2πi j θ)‖² ≥ 0`. -/
theorem fejer_cos_sum_ge (K : ℕ) (θ : ℝ) :
    -(1 / 2 : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / (K + 1)) * Real.cos (2 * Real.pi * k * θ) := by
  set ψ : ℝ := 2 * Real.pi * θ with hψ
  -- The Fejér identity in `Icc` form.
  have hIcc : (∑ j ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
        Real.cos ((j:ℝ)*ψ - (l:ℝ)*ψ))
      = ((K:ℝ)+1) + 2 * ∑ m ∈ Finset.Icc 1 K,
          (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ) := by
    rw [bwLocal40_fejer_aux K ψ]
    have hconv : (∑ m ∈ Finset.Icc 1 K, (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ))
        = ∑ k ∈ Finset.range K, (((K:ℝ)-(k:ℝ))*Real.cos (((k:ℝ)+1)*ψ)) := by
      rw [bwLocal40_Icc_sum_eq_range K (fun m => (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ))]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    rw [hconv]
  -- The same expression equals a sum of squares, hence is nonnegative.
  have key : (∑ j ∈ Finset.range (K+1), Real.cos ((j:ℝ)*ψ))^2
        + (∑ j ∈ Finset.range (K+1), Real.sin ((j:ℝ)*ψ))^2
      = ((K:ℝ)+1) + 2 * ∑ m ∈ Finset.Icc 1 K,
          (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ) := by
    rw [← bwLocal40_fejer_sumsq (K+1) ψ, hIcc]
  have hsq : (0:ℝ) ≤ (∑ j ∈ Finset.range (K+1), Real.cos ((j:ℝ)*ψ))^2
        + (∑ j ∈ Finset.range (K+1), Real.sin ((j:ℝ)*ψ))^2 := by positivity
  have hnn : (0:ℝ) ≤ ((K:ℝ)+1) + 2 * ∑ m ∈ Finset.Icc 1 K,
        (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ) := by
    rw [← key]; exact hsq
  -- Factor out `K+1`.
  have hfac : ∑ m ∈ Finset.Icc 1 K, (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ)
      = ((K:ℝ)+1) * ∑ m ∈ Finset.Icc 1 K,
          (1 - (m:ℝ)/((K:ℝ)+1))*Real.cos ((m:ℝ)*ψ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    field_simp
  have hprod : (0:ℝ) ≤ ((K:ℝ)+1) * (1 + 2 * ∑ m ∈ Finset.Icc 1 K,
        (1 - (m:ℝ)/((K:ℝ)+1))*Real.cos ((m:ℝ)*ψ)) := by
    have hthis : ((K:ℝ)+1) * (1 + 2 * ∑ m ∈ Finset.Icc 1 K,
          (1 - (m:ℝ)/((K:ℝ)+1))*Real.cos ((m:ℝ)*ψ))
        = ((K:ℝ)+1) + 2 * ∑ m ∈ Finset.Icc 1 K,
            (((K:ℝ)+1)-(m:ℝ))*Real.cos ((m:ℝ)*ψ) := by
      rw [hfac]; ring
    rw [hthis]; exact hnn
  have hK : (0:ℝ) < (K:ℝ)+1 := by positivity
  have hlin : (0:ℝ) ≤ 1 + 2 * ∑ m ∈ Finset.Icc 1 K,
        (1 - (m:ℝ)/((K:ℝ)+1))*Real.cos ((m:ℝ)*ψ) :=
    nonneg_of_mul_nonneg_right hprod hK
  have hL : -(1/2:ℝ) ≤ ∑ m ∈ Finset.Icc 1 K,
        (1 - (m:ℝ)/((K:ℝ)+1))*Real.cos ((m:ℝ)*ψ) := by linarith
  -- Rewrite the cosine sum in the statement into the form used above.
  have hLeq : (∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/(K+1))*Real.cos (2*Real.pi*k*θ))
      = ∑ m ∈ Finset.Icc 1 K, (1 - (m:ℝ)/((K:ℝ)+1))*Real.cos ((m:ℝ)*ψ) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hcos : Real.cos (2 * Real.pi * (m:ℝ) * θ) = Real.cos ((m:ℝ) * ψ) := by
      rw [hψ]; congr 1; ring
    rw [hcos]
  rw [hLeq]; exact hL

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_norm_exp_sub_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The Fourier (power-series) expansion of the logarithm of the distance from `1` to the point
`r·e^{iθ}` of modulus `r < 1`:
`log ‖r·e^{iθ} - 1‖ = -∑_{k≥1} (r^k / k) · cos(kθ)`. -/
theorem log_norm_exp_sub_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    Real.log ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1‖
      = -∑' k : ℕ, (r ^ (k + 1) / (k + 1)) * Real.cos ((k + 1) * θ) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) with hzdef
  have hw : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1; ring
  have hznorm : ‖z‖ = r := by
    rw [hzdef, norm_mul, Complex.norm_of_nonneg hr0, hw, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzlt : ‖z‖ < 1 := by rw [hznorm]; exact hr1
  have hsum : HasSum (fun n : ℕ => z ^ (n + 1) / (n + 1)) (-Complex.log (1 - z)) :=
    Complex.hasSum_taylorSeries_neg_log' hzlt
  have htsum := (Complex.hasSum_re hsum).tsum_eq
  have hnegr : (-Complex.log (1 - z)).re = -Real.log ‖z - 1‖ := by
    rw [Complex.neg_re, Complex.log_re, norm_sub_rev]
  have hpoint : ∀ n : ℕ, (z ^ (n + 1) / (n + 1)).re
      = (r ^ (n + 1) / (n + 1)) * Real.cos ((n + 1) * θ) := by
    intro n
    have hzpow : z ^ (n + 1) = ((r ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (((n + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) := by
      rw [hzdef, mul_pow, ← Complex.ofReal_pow r (n + 1), ← Complex.exp_nat_mul]
    rw [hzpow, show (↑n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) from (Nat.cast_add_one n).symm,
      Complex.div_natCast_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.exp_re]
    have h1 : ((((n + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)))).re = 0 := by
      rw [Complex.mul_re]; simp
    have h2 : ((((n + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)))).im = (n + 1) * θ := by
      rw [Complex.mul_im]; simp
    rw [h1, h2, Real.exp_zero]
    push_cast
    ring
  have step1 : Real.log ‖z - 1‖ = -((-Complex.log (1 - z)).re) := by
    rw [hnegr, neg_neg]
  rw [step1, ← htsum]
  congr 1
  exact tsum_congr hpoint

end Work.BW

end

/- SOURCE: Submission.Work.BW.logMoment_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-! ### The Blanksby–Montgomery first-moment bound (their inequality (16))

The proof is Fourier-analytic.  For `0 < ε < 1`, real `θ` and `k : ℕ` the power series of the
complex logarithm gives

`log ‖1 - ε exp(2πi k θ)‖ = -∑_{m≥0} (ε^{m+1}/(m+1)) cos(2π(m+1)kθ) = -∑_{m≥0} c_m cos(m ψ)`

with `ψ = 2πkθ`.  Averaging over `k ≤ K` against the Fejér weights `w k = 1 - k/(K+1)` and using
the Fejér kernel bound `∑_{k=1}^K w k cos(kψ) ≥ -1/2` (proved in `fejer_cos_sum_ge`), each Fourier
mode contributes at most `(1/2) ∑_{m} ε^{m+1}/(m+1) = (1/2) log (1/(1-ε))`. -/

/-- **The Fourier expansion of a single logarithmic factor.**
For `0 < ε < 1`, `θ : ℝ` and `k : ℕ`,
`log ‖1 - ε exp(2πi k θ)‖ = -∑_{m} (ε^{m+1}/(m+1)) cos(2π(m+1)kθ)`. -/
private lemma bwLocal42_log_norm_one_sub_exp_series (ε θ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    Real.log ‖(1:ℂ) - (ε:ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ:ℂ))‖
      = -∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ) := by
  have hkey := log_norm_exp_sub_one ε (le_of_lt hε0) hε1 (2*Real.pi*(k:ℝ)*θ)
  have hL : ‖(1:ℂ) - (ε:ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ:ℂ))‖
      = ‖(ε:ℂ) * Complex.exp (Complex.I * (((2*Real.pi*(k:ℝ)*θ : ℝ)) : ℂ)) - 1‖ := by
    rw [norm_sub_rev]
    congr 1
    rw [show (ε:ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ:ℂ))
        = (ε:ℂ) * Complex.exp (Complex.I * (((2*Real.pi*(k:ℝ)*θ : ℝ)) : ℂ)) from by
      congr 1
      push_cast
      ring_nf]
  rw [hL, hkey]
  congr 1
  refine tsum_congr (fun m => ?_)
  rw [show ((m:ℝ)+1) * (2*Real.pi*(k:ℝ)*θ) = 2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ from by ring]

/-- The series `∑_m (ε^{m+1}/(m+1)) · (Fejér-weighted cosine sum) ` converges absolutely. -/
private lemma bwLocal42_summable_fejerW_cos_pow (ε θ : ℝ) (K : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Summable (fun m : ℕ => (ε^(m+1)/((m:ℝ)+1)) *
      (∑ k ∈ Finset.Icc 1 K,
        (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ))) := by
  have hAsumm : Summable (fun m : ℕ => ε^(m+1)/((m:ℝ)+1)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hε0])).summable
  have hA0 : ∀ m : ℕ, (0:ℝ) ≤ ε^(m+1)/((m:ℝ)+1) :=
    fun m => div_nonneg (pow_nonneg (le_of_lt hε0) _) (by positivity)
  have hKpos : (0:ℝ) < (K:ℝ)+1 := by positivity
  have hw0 : ∀ k ∈ Finset.Icc 1 K, (0:ℝ) ≤ 1 - (k:ℝ)/((K:ℝ)+1) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have h1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
    have h2 : (k:ℝ) ≤ (K:ℝ) := by exact_mod_cast hk2
    rw [sub_nonneg, div_le_one hKpos]
    linarith
  have hw1 : ∀ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) ≤ 1 := by
    intro k hk
    have : (0:ℝ) ≤ (k:ℝ)/((K:ℝ)+1) := div_nonneg (by positivity) (le_of_lt hKpos)
    linarith
  have hcard : ((Finset.Icc 1 K).card : ℝ) = (K:ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hCbdd : ∀ m : ℕ, |∑ k ∈ Finset.Icc 1 K,
        (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)| ≤ (K:ℝ) := by
    intro m
    calc |∑ k ∈ Finset.Icc 1 K,
            (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)|
        ≤ ∑ k ∈ Finset.Icc 1 K,
            |(1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Icc 1 K,
            (1 - (k:ℝ)/((K:ℝ)+1)) * |Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)| := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_of_nonneg (hw0 k hk)]
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) * 1 := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hw0 k hk)
      _ = ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1:ℝ) := Finset.sum_le_sum hw1
      _ = (K:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  refine Summable.of_norm_bounded (g := fun m : ℕ => (K:ℝ) * (ε^(m+1)/((m:ℝ)+1)))
    (hAsumm.mul_left _) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA0 m)]
  have hb := hCbdd m
  nlinarith [hA0 m]

/-- `∑_{m≥0} ε^{m+1}/(m+1) = log (1/(1-ε))` for `0 < ε < 1`. -/
private lemma bwLocal42_tsum_pow_div_eq_log (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑' m : ℕ, ε^(m+1)/((m:ℝ)+1) = Real.log (1/(1-ε)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one
    (by rwa [abs_of_pos hε0] : |ε| < 1)).tsum_eq
  rw [h, Real.log_div one_ne_zero (by linarith : (1:ℝ) - ε ≠ 0), Real.log_one]
  ring

/-- **The one-dimensional case.**  For a single `ε ∈ (0,1)` and `θ : ℝ`, the Fejér-weighted first
moment of `k ↦ log ‖1 - ε exp(2πi k θ)‖` is at most `(1/2) log (1/(1-ε))`. -/
private lemma bwLocal42_logMoment_le_one (ε θ : ℝ) (K : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) *
        Real.log ‖(1:ℂ) - (ε:ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ:ℂ))‖
      ≤ (1/2) * Real.log (1/(1-ε)) := by
  have hAsumm : Summable (fun m : ℕ => ε^(m+1)/((m:ℝ)+1)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hε0])).summable
  have hA0 : ∀ m : ℕ, (0:ℝ) ≤ ε^(m+1)/((m:ℝ)+1) :=
    fun m => div_nonneg (pow_nonneg (le_of_lt hε0) _) (by positivity)
  have hcos_summ : ∀ k : ℕ, Summable (fun m : ℕ =>
      (ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := by
    intro k
    refine Summable.of_norm_bounded (g := fun m : ℕ => ε^(m+1)/((m:ℝ)+1)) hAsumm (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA0 m)]
    have h1 : |Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [hA0 m]
  have hC : ∀ m : ℕ, -(1/2:ℝ) ≤ ∑ k ∈ Finset.Icc 1 K,
      (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ) := by
    intro m
    have h := fejer_cos_sum_ge K (((m:ℝ)+1)*θ)
    have h' : (∑ k ∈ Finset.Icc 1 K,
          (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*(k:ℝ)*(((m:ℝ)+1)*θ)))
        = (∑ k ∈ Finset.Icc 1 K,
          (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show 2*Real.pi*(k:ℝ)*(((m:ℝ)+1)*θ) = 2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ from by ring]
    rwa [h'] at h
  have hsummable : ∀ k ∈ Finset.Icc 1 K, Summable (fun m : ℕ =>
      (1 - (k:ℝ)/((K:ℝ)+1)) *
        ((ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ))) :=
    fun k _ => (hcos_summ k).mul_left _
  have hswap : (∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) *
          (-∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)))
      = -∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) *
          (∑ k ∈ Finset.Icc 1 K,
            (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := by
    calc (∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) *
            (-∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)))
        = ∑ k ∈ Finset.Icc 1 K, -∑' m : ℕ, (1 - (k:ℝ)/((K:ℝ)+1)) *
            ((ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [mul_neg, ← tsum_mul_left]
      _ = -∑ k ∈ Finset.Icc 1 K, ∑' m : ℕ, (1 - (k:ℝ)/((K:ℝ)+1)) *
            ((ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) :=
          Finset.sum_neg_distrib _
      _ = -∑' m : ℕ, ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) *
            ((ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := by
          rw [(Summable.tsum_finsetSum hsummable).symm]
      _ = -∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) *
            (∑ k ∈ Finset.Icc 1 K,
              (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := by
          congr 1
          apply tsum_congr
          intro m
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
  have hACs : Summable (fun m : ℕ => (ε^(m+1)/((m:ℝ)+1)) *
      (∑ k ∈ Finset.Icc 1 K,
        (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ))) :=
    bwLocal42_summable_fejerW_cos_pow ε θ K hε0 hε1
  have hle : ∀ m : ℕ, -((ε^(m+1)/((m:ℝ)+1)) *
      (∑ k ∈ Finset.Icc 1 K,
        (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)))
      ≤ (1/2) * (ε^(m+1)/((m:ℝ)+1)) := by
    intro m
    have h1 := hC m
    have h2 := hA0 m
    nlinarith [h1, h2]
  calc (∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) *
        Real.log ‖(1:ℂ) - (ε:ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ:ℂ))‖)
      = (∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) *
          (-∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ))) :=
        Finset.sum_congr rfl
          (fun k _ => by rw [bwLocal42_log_norm_one_sub_exp_series ε θ hε0 hε1 k])
    _ = -∑' m : ℕ, (ε^(m+1)/((m:ℝ)+1)) *
          (∑ k ∈ Finset.Icc 1 K,
            (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ)) := hswap
    _ = ∑' m : ℕ, -((ε^(m+1)/((m:ℝ)+1)) *
          (∑ k ∈ Finset.Icc 1 K,
            (1 - (k:ℝ)/((K:ℝ)+1)) * Real.cos (2*Real.pi*((m:ℝ)+1)*(k:ℝ)*θ))) := by
        rw [tsum_neg]
    _ ≤ ∑' m : ℕ, (1/2) * (ε^(m+1)/((m:ℝ)+1)) :=
        Summable.tsum_le_tsum hle hACs.neg (hAsumm.mul_left _)
    _ = (1/2) * ∑' m : ℕ, ε^(m+1)/((m:ℝ)+1) := by rw [tsum_mul_left]
    _ = (1/2) * Real.log (1/(1-ε)) := by rw [bwLocal42_tsum_pow_div_eq_log ε hε0 hε1]

/-- **Blanksby–Montgomery, Lemma 2, inequality (16)**: the Fejér-weighted first moment of
`σ k = ∑_j log ‖1 - ε_j exp(2πi k θ_j)‖` is at most `1/2 ∑_j log (1/(1-ε_j))`. -/
theorem logMoment_le {n : ℕ} (ε θ : Fin n → ℝ) (K : ℕ)
    (hε0 : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j < 1) :
    ∑ k ∈ Finset.Icc 1 K,
        (1 - (k:ℝ)/((K:ℝ)+1)) *
          (∑ j, Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖)
      ≤ (1/2) * ∑ j, Real.log (1/(1-ε j)) := by
  calc ∑ k ∈ Finset.Icc 1 K,
        (1 - (k:ℝ)/((K:ℝ)+1)) *
          (∑ j, Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖)
      = ∑ k ∈ Finset.Icc 1 K, ∑ j,
          (1 - (k:ℝ)/((K:ℝ)+1)) *
            Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mul_sum]
    _ = ∑ j, ∑ k ∈ Finset.Icc 1 K,
          (1 - (k:ℝ)/((K:ℝ)+1)) *
            Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖ :=
        Finset.sum_comm
    _ ≤ ∑ j, (1/2) * Real.log (1/(1-ε j)) :=
        Finset.sum_le_sum (fun j _ => bwLocal42_logMoment_le_one (ε j) (θ j) K (hε0 j) (hε1 j))
    _ = (1/2) * ∑ j, Real.log (1/(1-ε j)) := by rw [Finset.mul_sum]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mvdefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions and elementary lemmas for the Blanksby–Montgomery mean value estimates

This module sets up the Fejér cosine sum `fejerT K θ` and the real Fourier series
`cosFourier ρ t = ∑' m, (ρ^m/m) cos(2πmt)` (which equals `-log ‖ρ e^{2πit} - 1‖` for
`0 ≤ ρ < 1`), together with the elementary positivity and identity lemmas used by the
proof of `Work.BW.mean_value_bounds`.
-/

namespace Work.BW

open Finset

/-- The Fejér weight `1 - k/(K+1)`. -/
noncomputable def fejerW (K k : ℕ) : ℝ := 1 - (k : ℝ) / (K + 1)

/-- The Fejér cosine sum `T_K(θ) = ∑_{k=1}^K (1 - k/(K+1)) cos(2πkθ)`. -/
noncomputable def fejerT (K : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, fejerW K k * Real.cos (2 * Real.pi * k * θ)

/-- The real Fourier series `∑_{m≥1} (ρ^m / m) cos(2πmt)`.  For `0 ≤ ρ < 1` it equals
`-log ‖ρ e^{2πit} - 1‖` (see `cosFourier_eq_log`). -/
noncomputable def cosFourier (ρ : ℝ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, (ρ^m / m) * Real.cos (2 * Real.pi * m * t)

/-- The Fejér cosine sum is bounded below by `-1/2` (Fejér kernel nonnegativity). -/
theorem fejerT_ge (K : ℕ) (θ : ℝ) : -(1/2 : ℝ) ≤ fejerT K θ := by
  simpa only [fejerT, fejerW] using fejer_cos_sum_ge K θ

theorem fejerW_nonneg {K k : ℕ} (hk : k ≤ K + 1) : 0 ≤ fejerW K k := by
  rw [fejerW]
  have h : (k:ℝ)/((K:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (k:ℝ) ≤ ((K+1 : ℕ) : ℝ) := by exact_mod_cast hk
    simpa using this
  linarith

/-- `∑_{k=1}^K k = K(K+1)/2` over the reals. -/
theorem sum_Icc_cast_id (K : ℕ) : ∑ k ∈ Finset.Icc 1 K, (k:ℝ) = (K:ℝ)*((K:ℝ)+1)/2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K+1), ih]
    push_cast
    ring

/-- The Fejér sum at `0` is `K/2`. -/
theorem fejerT_zero (K : ℕ) : fejerT K 0 = (K:ℝ)/2 := by
  have h1 : fejerT K 0 = ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) := by
    simp only [fejerT, fejerW, mul_zero, Real.cos_zero, mul_one]
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, sum_Icc_cast_id,
      Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hK : ((K:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

/-- The Fejér cosine sum is bounded above by `K/2`. -/
theorem fejerT_le (K : ℕ) (θ : ℝ) : fejerT K θ ≤ (K:ℝ)/2 := by
  have h := fejerT_zero K
  rw [← h]
  simp only [fejerT, mul_zero, Real.cos_zero, mul_one]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ K + 1 := by
    have := Finset.mem_Icc.mp hk; omega
  calc fejerW K k * Real.cos (2*Real.pi*k*θ) ≤ fejerW K k * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (fejerW_nonneg hk')
      _ = fejerW K k := by ring

/-- `1 + T_K(a) + T_K(b) ≥ 0` for all `a b` (a rewrite of Fejér nonnegativity). -/
theorem fejer_quad_nonneg (K : ℕ) (a b : ℝ) : 0 ≤ 1 + fejerT K a + fejerT K b := by
  have ha := fejerT_ge K a; have hb := fejerT_ge K b; linarith

/-- On the diagonal: `1 + T_K(a) + T_K(0) ≥ (K+1)/2`. -/
theorem fejer_diag (K : ℕ) (a : ℝ) : ((K:ℝ)+1)/2 ≤ 1 + fejerT K a + fejerT K 0 := by
  have ha := fejerT_ge K a; rw [fejerT_zero] at *; linarith

/-- The product formula for the Fejér cosine sum:
`1 + 2∑_k w_k cos(2πkA)cos(2πkB) = 1 + T_K(A+B) + T_K(A-B)`. -/
theorem fejer_prod_cos (K : ℕ) (A B : ℝ) :
    1 + 2 * ∑ k ∈ Finset.Icc 1 K, fejerW K k * (Real.cos (2*Real.pi*k*A) * Real.cos (2*Real.pi*k*B))
      = 1 + fejerT K (A+B) + fejerT K (A-B) := by
  have key : 2 * ∑ k ∈ Finset.Icc 1 K, fejerW K k *
        (Real.cos (2*Real.pi*k*A) * Real.cos (2*Real.pi*k*B))
      = fejerT K (A+B) + fejerT K (A-B) := by
    simp only [fejerT]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hAB : (2:ℝ)*Real.pi*k*(A+B) = 2*Real.pi*k*A + 2*Real.pi*k*B := by ring
    have hAmB : (2:ℝ)*Real.pi*k*(A-B) = 2*Real.pi*k*A - 2*Real.pi*k*B := by ring
    rw [hAB, hAmB, Real.cos_add, Real.cos_sub]
    ring_nf
  rw [key]; ring

/-- The Fourier series `∑ (ρ^m/m) cos(2πmt)` is summable for `0 ≤ ρ < 1`. -/
theorem cosFourier_summable (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (t : ℝ) :
    Summable (fun m : ℕ => (ρ^m / m) * Real.cos (2 * Real.pi * m * t)) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1)
  intro m
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have h1m : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
    have hρm : 0 ≤ (ρ:ℝ)^m := pow_nonneg h0 m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (ρ:ℝ)^m / m)]
    calc (ρ:ℝ)^m / m * |Real.cos (2*Real.pi*m*t)| ≤ (ρ:ℝ)^m/m * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.abs_cos_le_one _
      _ = (ρ:ℝ)^m/m := by ring
      _ ≤ (ρ:ℝ)^m := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [hρm, h1m]

/-- The series `∑ ρ^m/m` is summable for `0 ≤ ρ < 1`. -/
theorem summable_pow_div (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun m : ℕ => ρ^m / m) := by
  have h := cosFourier_summable ρ h0 h1 0
  refine h.congr ?_
  intro m
  simp [Real.cos_zero]

/-- `cosFourier ρ t = -log ‖ρ e^{2πit} - 1‖`. -/
theorem cosFourier_eq_log (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (t : ℝ) :
    cosFourier ρ t = - Real.log ‖(ρ:ℂ) * Complex.exp (Complex.I * ((2*Real.pi*t : ℝ) : ℂ)) - 1‖ := by
  have hsum := log_norm_exp_sub_one ρ h0 h1 (2*Real.pi*t)
  rw [hsum, neg_neg, cosFourier, Summable.tsum_eq_zero_add (cosFourier_summable ρ h0 h1 t)]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_mul, zero_add]
  apply tsum_congr; intro k
  have h : (2:ℝ)*Real.pi*↑(k+1)*t = ((k:ℝ)+1) * (2*Real.pi*t) := by push_cast; ring
  rw [h]; simp only [Nat.cast_add_one]

/-- `cosFourier ρ 0 = log (1/(1-ρ)) = -log(1-ρ)`. -/
theorem cosFourier_zero (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    cosFourier ρ 0 = Real.log (1 / (1 - ρ)) := by
  rw [cosFourier_eq_log ρ h0 h1 0]
  have hz : (ρ:ℂ) * Complex.exp (Complex.I * ((2*Real.pi*(0:ℝ) : ℝ) : ℂ)) - 1 = ((ρ-1:ℝ):ℂ) := by
    simp
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : ρ-1 < 0)]
  rw [Real.log_div (by norm_num) (by linarith : (1-ρ) ≠ 0), Real.log_one]
  ring_nf

end Work.BW

end

/- SOURCE: Submission.Work.BW.fejer_sum_cos_sq_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- Pointwise expansion of `2 * (∑_j ε_j cos (c θ_j))^2` as a double sum, using the product
to sum identity `2 cos a cos b = cos (a+b) + cos (a-b)`. -/
lemma two_mul_sq_sum {n : ℕ} (ε θ : Fin n → ℝ) (c : ℝ) :
    2 * (∑ j, ε j * Real.cos (c * θ j))^2
      = ∑ j, ∑ l, ε j * ε l * (Real.cos (c*(θ j + θ l)) + Real.cos (c*(θ j - θ l))) := by
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [show c * (θ j + θ l) = c*θ j + c*θ l by ring,
      show c * (θ j - θ l) = c*θ j - c*θ l by ring,
      Real.cos_add, Real.cos_sub]
  ring

/-- The exact expansion of twice the Fejér-weighted second moment:
`2 ∑_k w_k (∑_j ε_j cos (2π k θ_j))^2 = ∑_{j,l} ε_j ε_l (T_K(θ_j+θ_l) + T_K(θ_j-θ_l))`. -/
lemma fejer_expand {n : ℕ} (ε θ : Fin n → ℝ) (K : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 K, fejerW K k * (∑ j, ε j * Real.cos (2*Real.pi*k*θ j))^2)
      = ∑ j, ∑ l, ε j * ε l * (fejerT K (θ j + θ l) + fejerT K (θ j - θ l)) := by
  rw [Finset.mul_sum]
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      2 * (fejerW K k * (∑ j, ε j * Real.cos (2*Real.pi*k*θ j))^2)
      = ∑ j, ∑ l, fejerW K k * (ε j * ε l *
          (Real.cos (2*Real.pi*k*(θ j + θ l)) + Real.cos (2*Real.pi*k*(θ j - θ l)))) := by
    intro k _
    rw [show (2:ℝ) * (fejerW K k * (∑ j, ε j * Real.cos (2*Real.pi*k*θ j))^2)
          = fejerW K k * (2 * (∑ j, ε j * Real.cos (2*Real.pi*k*θ j))^2) by ring]
    rw [two_mul_sq_sum ε θ (2*Real.pi*k)]
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [fejerT, fejerT]
  rw [show (∑ x ∈ Finset.Icc 1 K, fejerW K x * (ε j * ε l * (Real.cos (2*Real.pi*x*(θ j + θ l)) + Real.cos (2*Real.pi*x*(θ j - θ l)))))
      = ε j * ε l * ∑ x ∈ Finset.Icc 1 K, fejerW K x * (Real.cos (2*Real.pi*x*(θ j + θ l)) + Real.cos (2*Real.pi*x*(θ j - θ l))) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring]
  congr 1
  rw [Finset.sum_congr rfl (fun x _ => mul_add (fejerW K x) _ _), Finset.sum_add_distrib]

theorem fejer_sum_cos_sq_ge {n : ℕ} (ε θ : Fin n → ℝ) (K : ℕ) (hε0 : ∀ j, 0 ≤ ε j) :
    ((K:ℝ)+1)/4 * (∑ j, (ε j)^2) - (1/2) * (∑ j, ε j)^2
      ≤ ∑ k ∈ Finset.Icc 1 K, fejerW K k *
          (∑ j, ε j * Real.cos (2*Real.pi*k*θ j))^2 := by
  -- Off-diagonal pairs are bounded by `-ε_j ε_l` and the diagonal gains `(K+1)/2 · ε_j^2`.
  have hpoint : ∀ j l : Fin n, -(ε j * ε l) + (if j = l then (ε j)^2 * ((K:ℝ)+1)/2 else 0)
      ≤ ε j * ε l * (fejerT K (θ j + θ l) + fejerT K (θ j - θ l)) := by
    intro j l
    have hj : 0 ≤ ε j := hε0 j
    have hl : 0 ≤ ε l := hε0 l
    rcases eq_or_ne j l with hjl | hjl
    · subst hjl
      rw [if_pos rfl, sub_self, fejerT_zero]
      have h1 : -(1/2:ℝ) ≤ fejerT K (θ j + θ j) := fejerT_ge K _
      have hnonneg : 0 ≤ ε j * ε j := mul_nonneg hj hj
      nlinarith [mul_le_mul_of_nonneg_left h1 hnonneg]
    · rw [if_neg hjl, add_zero]
      have h1 : -(1/2:ℝ) ≤ fejerT K (θ j + θ l) := fejerT_ge K _
      have h2 : -(1/2:ℝ) ≤ fejerT K (θ j - θ l) := fejerT_ge K _
      have hnonneg : 0 ≤ ε j * ε l := mul_nonneg hj hl
      nlinarith [mul_le_mul_of_nonneg_left
        (by linarith : -(1/2:ℝ) + -(1/2) ≤ fejerT K (θ j + θ l) + fejerT K (θ j - θ l)) hnonneg]
  -- The lower bounding double sum evaluates to `(K+1)/2 · ∑ ε_j^2 - (∑ ε_j)^2`.
  have hLHS : ∑ j, ∑ l, (-(ε j * ε l) + (if j = l then (ε j)^2 * ((K:ℝ)+1)/2 else 0))
      = ((K:ℝ)+1)/2 * (∑ j, (ε j)^2) - (∑ j, ε j)^2 := by
    have h1 : ∀ j : Fin n, (∑ l, (-(ε j * ε l) + (if j = l then (ε j)^2 * ((K:ℝ)+1)/2 else 0)))
        = -(ε j * ∑ l, ε l) + (ε j)^2 * ((K:ℝ)+1)/2 := by
      intro j
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
    ring
  have hsum : ∑ j, ∑ l, (-(ε j * ε l) + (if j = l then (ε j)^2 * ((K:ℝ)+1)/2 else 0))
      ≤ ∑ j, ∑ l, ε j * ε l * (fejerT K (θ j + θ l) + fejerT K (θ j - θ l)) := by
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro l _
    exact hpoint j l
  have h2 := fejer_expand ε θ K
  suffices h : ((K:ℝ)+1)/2 * (∑ j, (ε j)^2) - (∑ j, ε j)^2
      ≤ 2 * (∑ k ∈ Finset.Icc 1 K, fejerW K k * (∑ j, ε j * Real.cos (2*Real.pi*k*θ j))^2) by
    linarith
  rw [h2, ← hLHS]
  exact hsum

end Work.BW

end

/- SOURCE: Submission.Work.BW.cosFourier_sub_cos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- Subtracting the first (`k = 1`) term `ε cos(2πt)` from the Fourier series
`cosFourier ε t = ∑_{k≥1} (ε^k/k) cos(2πkt)` (the `k = 0` term vanishes) leaves the
tail `∑_{m≥0} (ε^(m+2)/(m+2)) cos(2π(m+2)t)`. -/
theorem cosFourier_sub_cos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (t : ℝ) :
    cosFourier ε t - ε * Real.cos (2*Real.pi*t)
      = ∑' m : ℕ, (ε^(m+2)/((m:ℝ)+2)) * Real.cos (2*Real.pi*((m:ℝ)+2)*t) := by
  have hs := cosFourier_summable ε hε0 hε1 t
  have key := hs.sum_add_tsum_nat_add 2
  -- the partial sum over `i ∈ {0,1}` is exactly `ε cos(2πt)` (the `i = 0` term is `0`).
  have h2 : ∑ i ∈ Finset.range 2, (ε^i / ((i:ℕ):ℝ)) * Real.cos (2*Real.pi*((i:ℕ):ℝ)*t)
      = ε * Real.cos (2*Real.pi*t) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one]
    norm_num
  have hFS : (∑' i : ℕ, (ε^i / ((i:ℕ):ℝ)) * Real.cos (2*Real.pi*((i:ℕ):ℝ)*t))
        - ε * Real.cos (2*Real.pi*t)
      = ∑' i : ℕ, (ε^(i+2) / ((i+2:ℕ):ℝ)) * Real.cos (2*Real.pi*((i+2:ℕ):ℝ)*t) := by
    rw [h2] at key
    linarith
  rw [cosFourier, hFS]
  apply tsum_congr; intro m; norm_cast

end Work.BW

end

/- SOURCE: Submission.Work.BW.logMomentAux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary definitions and Fejér estimates for the Blanksby–Montgomery second moment bound

This file prepares the two analytic ingredients of `Work.BW.logMoment_sq_ge`:

* the Fourier coefficients `logCoeff ε m = ε^(m+1)/(m+1)` of `log ‖1 - ε e^{iφ}‖` and the
  associated frequencies `logFreq θ m = (m+1) * 2πθ`;
* the Fejér kernel estimates: for any real frequency `x`,
  `∑_{k=1}^{K} w_k cos (k x) ≥ -1/2`, and consequently
  `∑_k w_k cos (k x) cos (k y) + 1/2 ≥ 0` and `∑_k w_k cos (k x)^2 + 1/2 ≥ (K+1)/4`,
  where `w k = 1 - k/(K+1)` is the Fejér weight.

The Fejér weight is called `lmW` here; it is the same function as `Work.BW.fejerW` of
`Submission.Work.BW.mahlerDefs`, written out separately so that this file (and hence every
lemma proved on top of it) does not depend on that module.
-/

open scoped BigOperators
open Finset

namespace Work.BW

/-- The Fejér weight `w k = 1 - k/(K+1)` (same function as `Work.BW.fejerW`). -/
noncomputable def lmW (K k : ℕ) : ℝ := 1 - (k : ℝ) / ((K : ℝ) + 1)

/-- The `m`-th Fourier coefficient of `log ‖1 - ε e^{iφ}‖` in its power series expansion,
namely `ε^(m+1)/(m+1)`. -/
noncomputable def logCoeff (ε : ℝ) (m : ℕ) : ℝ := ε ^ (m + 1) / ((m : ℝ) + 1)

/-- The frequency attached to `logCoeff ε m` when the phase is `2πkθ`: it is `(m+1) * 2πθ`,
so that the cosine arising from the `m`-th coefficient and the `k`-th sample is
`cos (k * logFreq θ m)`. -/
noncomputable def logFreq (θ : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * (2 * Real.pi * θ)

/-- The `j`-th cosine series `∑_m logCoeff (ε j) m * cos (k * logFreq (θ j) m)`, which is
the negative of `log ‖1 - ε_j exp (2πi k θ_j)‖`. -/
noncomputable def Lfun {n : ℕ} (ε θ : Fin n → ℝ) (j : Fin n) (k : ℕ) : ℝ :=
  ∑' m, logCoeff (ε j) m * Real.cos ((k : ℝ) * logFreq (θ j) m)

/-- The total mass `∑_m logCoeff (ε j) m = log (1/(1 - ε j))`. -/
noncomputable def Afun {n : ℕ} (ε : Fin n → ℝ) (j : Fin n) : ℝ := ∑' m, logCoeff (ε j) m

/-- The squared mass `∑_m (logCoeff (ε j) m)^2 = dilog (ε_j^2)`. -/
noncomputable def Dfun {n : ℕ} (ε : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑' m, (logCoeff (ε j) m) ^ 2

/-- `logCoeff ε m ≥ 0` for `ε ≥ 0`. -/
lemma logCoeff_nonneg (ε : ℝ) (h0 : 0 ≤ ε) (m : ℕ) : 0 ≤ logCoeff ε m := by
  rw [logCoeff]
  positivity


/-- The pointwise identity behind the dilogarithm term:
`(logCoeff ε m)^2 = (ε^2)^(m+1)/(m+1)^2`. -/
lemma logCoeff_sq_eq (ε : ℝ) (m : ℕ) :
    (logCoeff ε m) ^ 2 = (ε ^ 2) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
  rw [logCoeff, div_pow]
  have h : (ε ^ (m + 1)) ^ 2 = (ε ^ 2) ^ (m + 1) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h]

/-- The squared Fourier coefficients are exactly the terms of the dilogarithm series
`dilog (ε^2) = ∑' m, (ε^2)^(m+1)/(m+1)^2`. -/
lemma logCoeff_sq_tsum (ε : ℝ) :
    ∑' m, (logCoeff ε m) ^ 2 = ∑' m : ℕ, (ε ^ 2) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 :=
  tsum_congr (fun m => logCoeff_sq_eq ε m)

/-- `logCoeff ε` is summable for `0 ≤ ε < 1`. -/
lemma logCoeff_summable (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) : Summable (logCoeff ε) := by
  have hgeo : Summable (fun m : ℕ => ε ^ (m + 1)) := by
    have h2 : Summable (fun m : ℕ => ε ^ m) := by
      rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    simpa [pow_succ'] using h2.mul_left ε
  refine Summable.of_norm_bounded hgeo (fun m => ?_)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  rw [Real.norm_eq_abs, logCoeff, abs_div, abs_of_pos hm, abs_pow, abs_of_nonneg h0,
    div_le_iff₀ hm]
  nlinarith [pow_nonneg h0 (m + 1)]

/-- The squared Fourier coefficients are summable for `0 ≤ ε < 1`. -/
lemma logCoeff_sq_summable (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Summable (fun m => (logCoeff ε m) ^ 2) := by
  have hgeo : Summable (fun m : ℕ => (ε ^ 2) ^ m) := by
    rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ h0 h1 (by norm_num)
  have h2 : Summable (fun m : ℕ => (ε ^ 2) ^ (m + 1)) := by
    have heq : (fun m : ℕ => (ε ^ 2) ^ (m + 1)) = fun m : ℕ => (ε ^ 2) * (ε ^ 2) ^ m := by
      funext m
      rw [pow_succ']
    rw [heq]
    exact hgeo.mul_left (ε ^ 2)
  refine Summable.of_norm_bounded h2 (fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), logCoeff_sq_eq ε m,
    div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
  have h1m : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    nlinarith
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 2) (m + 1)]

/-- The Fourier series of `log ‖1 - ε e^{iφ}‖` at `φ = 0`: `∑_m logCoeff ε m = log (1/(1-ε))`. -/
lemma logCoeff_tsum (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ∑' m, logCoeff ε m = Real.log (1 / (1 - ε)) := by
  have h := log_norm_exp_sub_one ε h0 h1 0
  have hkey : Real.log ‖(ε : ℂ) - 1‖ = -∑' m, logCoeff ε m := by
    rw [show (ε : ℂ) - 1 = (ε : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) - 1 by simp]
    rw [h]
    congr 1
    apply tsum_congr
    intro m
    rw [logCoeff]
    simp
  have hnorm : ‖(ε : ℂ) - 1‖ = 1 - ε := by
    rw [show (ε : ℂ) - 1 = ((ε - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rw [hnorm] at hkey
  have h2 : Real.log (1 / (1 - ε)) = -Real.log (1 - ε) := by
    rw [one_div, Real.log_inv]
  rw [h2, hkey]
  ring

/-- `∑_{i<K} i = K(K-1)/2`, over the reals. -/
theorem sum_range_cast (K : ℕ) :
    ∑ i ∈ Finset.range K, (i : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{k=1}^{K} k = K(K+1)/2`, over the reals. -/
theorem sum_Icc_one_cast (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  rw [← Finset.Ico_succ_right_eq_Icc (1 : ℕ) K, show Order.succ K = K + 1 from by simp]
  rw [Finset.sum_Ico_eq_sum_range (fun k => (k : ℝ)) 1 (K + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, sum_range_cast]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- The Fejér weights `w k = 1 - k/(K+1)` have total mass `K/2`. -/
theorem lmW_sum (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, lmW K k = (K : ℝ) / 2 := by
  have hcs : (∑ k ∈ Finset.Icc 1 K, (1 : ℝ)) = (K : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  simp only [lmW]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hcs, sum_Icc_one_cast]
  have hK : ((K : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Reduction of the phase: `2π k (x/(2π)) = k x`, so the corresponding cosines agree. -/
theorem cos_two_pi_mul_div (k x : ℝ) :
    Real.cos (2 * Real.pi * k * (x / (2 * Real.pi))) = Real.cos (k * x) := by
  congr 1
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  calc 2 * Real.pi * k * (x / (2 * Real.pi))
      = k * ((2 * Real.pi) * (2 * Real.pi)⁻¹) * x := by rw [div_eq_mul_inv]; ring
    _ = k * 1 * x := by rw [mul_inv_cancel₀ h2π]
    _ = k * x := by ring

/-- **Fejér kernel bound** for an arbitrary real frequency: the Fejér-weighted cosine sum is
at least `-1/2`. -/
theorem fejer_cos_sum_ge' (K : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, lmW K k * Real.cos ((k : ℝ) * x) := by
  have h := fejer_cos_sum_ge K (x / (2 * Real.pi))
  have hcongr : ∀ k ∈ Finset.Icc 1 K,
      (1 - (k : ℝ) / (K + 1)) * Real.cos (2 * Real.pi * k * (x / (2 * Real.pi)))
        = lmW K k * Real.cos ((k : ℝ) * x) := by
    intro k _
    simp only [lmW, cos_two_pi_mul_div]
  rwa [Finset.sum_congr rfl hcongr] at h

/-- **Fejér positivity of the cos-cos kernel**: `∑_k w_k cos (kx) cos (ky) + 1/2 ≥ 0`. -/
theorem fejer_pair_nonneg (K : ℕ) (x y : ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 K,
          lmW K k * (Real.cos ((k : ℝ) * x) * Real.cos ((k : ℝ) * y)) + 1 / 2 := by
  have hx := fejer_cos_sum_ge' K (x - y)
  have hy := fejer_cos_sum_ge' K (x + y)
  have hsplit : ∑ k ∈ Finset.Icc 1 K,
        lmW K k * (Real.cos ((k : ℝ) * x) * Real.cos ((k : ℝ) * y))
      = (1 / 2) * ((∑ k ∈ Finset.Icc 1 K, lmW K k * Real.cos ((k : ℝ) * (x - y)))
          + (∑ k ∈ Finset.Icc 1 K, lmW K k * Real.cos ((k : ℝ) * (x + y)))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hcos : Real.cos ((k : ℝ) * x) * Real.cos ((k : ℝ) * y)
        = (Real.cos ((k : ℝ) * (x - y)) + Real.cos ((k : ℝ) * (x + y))) / 2 := by
      have h1 : Real.cos ((k : ℝ) * (x - y)) + Real.cos ((k : ℝ) * (x + y))
          = 2 * (Real.cos ((k : ℝ) * x) * Real.cos ((k : ℝ) * y)) := by
        rw [show (k : ℝ) * (x - y) = (k : ℝ) * x - (k : ℝ) * y by ring,
          show (k : ℝ) * (x + y) = (k : ℝ) * x + (k : ℝ) * y by ring,
          Real.cos_sub, Real.cos_add]
        ring
      linarith
    rw [hcos]
    ring
  rw [hsplit]
  linarith

/-- **Fejér diagonal bound**: `∑_k w_k cos (kx)^2 + 1/2 ≥ (K+1)/4`. -/
theorem fejer_sq_ge (K : ℕ) (x : ℝ) :
    ((K : ℝ) + 1) / 4
      ≤ ∑ k ∈ Finset.Icc 1 K, lmW K k * (Real.cos ((k : ℝ) * x)) ^ 2 + 1 / 2 := by
  have h := fejer_cos_sum_ge' K (2 * x)
  have hsplit : ∑ k ∈ Finset.Icc 1 K, lmW K k * (Real.cos ((k : ℝ) * x)) ^ 2
      = (1 / 2) * ((∑ k ∈ Finset.Icc 1 K, lmW K k)
          + (∑ k ∈ Finset.Icc 1 K, lmW K k * Real.cos ((k : ℝ) * (2 * x)))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hcos : (Real.cos ((k : ℝ) * x)) ^ 2
        = (1 + Real.cos ((k : ℝ) * (2 * x))) / 2 := by
      rw [Real.cos_sq, show 2 * ((k : ℝ) * x) = (k : ℝ) * (2 * x) by ring]
      ring
    rw [hcos]
    ring
  rw [hsplit, lmW_sum]
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.fejer_cross_nonneg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Nonnegativity of the Fejér cross term

For nonnegative summable coefficients `c`, `d` and arbitrary real frequencies `α`, `β`, the
Fejér-weighted cross correlation of the cosine series is bounded below by `-(1/2) (∑ c)(∑ d)`:

`∑_{k=1}^{K} w_k · (∑_m c_m cos(k α_m)) · (∑_m d_m cos(k β_m)) + (1/2) (∑ c)(∑ d) ≥ 0`,

where `w_k = 1 - k/(K+1)` are the Fejér weights (`lmW`).

The proof expands both cosine series into the double sum over `(m,n) : ℕ × ℕ` via
`Summable.tsum_mul_tsum`, brings the (finite) `k`-sum inside with `Summable.tsum_finsetSum`, and
concludes with the pointwise Fejér-positivity bound `∑_k w_k cos(kx) cos(ky) + 1/2 ≥ 0`
(`Work.BW.fejer_pair_nonneg`) against the nonnegative weights `c_m d_n`.
-/

open scoped BigOperators
open Finset

namespace Work.BW

theorem fejer_cross_nonneg (K : ℕ) (c d : ℕ → ℝ) (α β : ℕ → ℝ)
    (hc : ∀ m, 0 ≤ c m) (hd : ∀ m, 0 ≤ d m) (hcs : Summable c) (hds : Summable d) :
    0 ≤ (∑ k ∈ Finset.Icc 1 K, lmW K k *
          ((∑' m, c m * Real.cos ((k : ℝ) * α m)) *
           (∑' m, d m * Real.cos ((k : ℝ) * β m))))
        + (1 / 2) * ((∑' m, c m) * (∑' m, d m)) := by
  -- Summability of the two cosine series.
  have hSc : ∀ k : ℕ, Summable (fun m : ℕ => c m * Real.cos ((k : ℝ) * α m)) := by
    intro k
    refine Summable.of_norm_bounded (g := c) hcs (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc m)]
    exact mul_le_of_le_one_right (hc m) (Real.abs_cos_le_one _)
  have hSd : ∀ k : ℕ, Summable (fun m : ℕ => d m * Real.cos ((k : ℝ) * β m)) := by
    intro k
    refine Summable.of_norm_bounded (g := d) hds (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd m)]
    exact mul_le_of_le_one_right (hd m) (Real.abs_cos_le_one _)
  -- Summability of the coefficient product `(m,n) ↦ c_m d_n`.
  have hP : Summable (fun z : ℕ × ℕ => c z.1 * d z.2) := hcs.mul_of_nonneg hds hc hd
  -- Summability of the product family at fixed `k`.
  have hG : ∀ k : ℕ, Summable (fun z : ℕ × ℕ =>
      (c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2))) := by
    intro k
    refine Summable.of_norm_bounded (g := fun z : ℕ × ℕ => c z.1 * d z.2) hP (fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hc z.1), abs_of_nonneg (hd z.2)]
    calc c z.1 * |Real.cos ((k : ℝ) * α z.1)| * (d z.2 * |Real.cos ((k : ℝ) * β z.2)|)
        ≤ c z.1 * 1 * (d z.2 * 1) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hc z.1)
          · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hd z.2)
          · exact mul_nonneg (hd z.2) (abs_nonneg _)
          · exact mul_nonneg (hc z.1) zero_le_one
      _ = c z.1 * d z.2 := by ring
  -- The two products of `tsum`s become double sums.
  have hprod : ∀ k : ℕ,
      (∑' m, c m * Real.cos ((k : ℝ) * α m)) * (∑' m, d m * Real.cos ((k : ℝ) * β m))
        = ∑' z : ℕ × ℕ,
            (c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2)) :=
    fun k => Summable.tsum_mul_tsum (hSc k) (hSd k) (hG k)
  have hQ : (∑' m, c m) * (∑' m, d m) = ∑' z : ℕ × ℕ, c z.1 * d z.2 :=
    Summable.tsum_mul_tsum hcs hds hP
  -- Rewrite the `k`-sum into a sum of `tsum`s.
  have hkexp : (∑ k ∈ Finset.Icc 1 K, lmW K k *
        ((∑' m, c m * Real.cos ((k : ℝ) * α m)) *
         (∑' m, d m * Real.cos ((k : ℝ) * β m))))
      = ∑ k ∈ Finset.Icc 1 K, ∑' z : ℕ × ℕ, lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hprod k, ← Summable.tsum_mul_left (lmW K k) (hG k)]
  -- Swap the finite `k`-sum with the double sum.
  have hswap : (∑ k ∈ Finset.Icc 1 K, ∑' z : ℕ × ℕ, lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2))))
      = ∑' z : ℕ × ℕ, ∑ k ∈ Finset.Icc 1 K, lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2))) := by
    exact (Summable.tsum_finsetSum
        (f := fun (k : ℕ) (z : ℕ × ℕ) => lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2))))
        (s := Finset.Icc 1 K)
        (fun k _ => (hG k).mul_left (lmW K k))).symm
  have hFsum : Summable (fun z : ℕ × ℕ => ∑ k ∈ Finset.Icc 1 K, lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2)))) :=
    summable_sum (fun k _ => (hG k).mul_left (lmW K k))
  -- Pointwise: factor `c z.1 * d z.2` out of the `k`-sum.
  have hpt : ∀ z : ℕ × ℕ,
      (∑ k ∈ Finset.Icc 1 K, lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2))))
        + (1 / 2) * (c z.1 * d z.2)
      = c z.1 * d z.2 * (∑ k ∈ Finset.Icc 1 K, lmW K k *
          (Real.cos ((k : ℝ) * α z.1) * Real.cos ((k : ℝ) * β z.2)) + 1 / 2) := by
    intro z
    have h : ∀ k ∈ Finset.Icc 1 K, lmW K k *
          ((c z.1 * Real.cos ((k : ℝ) * α z.1)) * (d z.2 * Real.cos ((k : ℝ) * β z.2)))
        = c z.1 * d z.2 * (lmW K k *
          (Real.cos ((k : ℝ) * α z.1) * Real.cos ((k : ℝ) * β z.2))) := fun k _ => by ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum,
        show (1 / 2 : ℝ) * (c z.1 * d z.2) = c z.1 * d z.2 * (1 / 2) by ring, ← mul_add]
  -- The whole left-hand side is the double sum of a nonnegative family.
  have hmain : (∑ k ∈ Finset.Icc 1 K, lmW K k *
        ((∑' m, c m * Real.cos ((k : ℝ) * α m)) *
         (∑' m, d m * Real.cos ((k : ℝ) * β m))))
      + (1 / 2) * ((∑' m, c m) * (∑' m, d m))
      = ∑' z : ℕ × ℕ, c z.1 * d z.2 * (∑ k ∈ Finset.Icc 1 K, lmW K k *
          (Real.cos ((k : ℝ) * α z.1) * Real.cos ((k : ℝ) * β z.2)) + 1 / 2) := by
    rw [hkexp, hQ, hswap, ← Summable.tsum_mul_left (1/2) hP,
        ← Summable.tsum_add hFsum (hP.mul_left (1 / 2))]
    exact tsum_congr hpt
  rw [hmain]
  exact tsum_nonneg (fun z => mul_nonneg (mul_nonneg (hc z.1) (hd z.2))
    (fejer_pair_nonneg K (α z.1) (β z.2)))

end Work.BW

end

/- SOURCE: Submission.Work.BW.fejer_cos_series_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The Fejér/positivity lower bound for a cosine series

For a nonnegative summable coefficient sequence `c`, an arbitrary phase `a` and an arbitrary
frequency family `ψ`, the Fejér-weighted pairing of `cos (2πka)` with the cosine series
`∑_m c_m cos (2πk ψ_m)` is bounded below by `-(1/2) ∑_m c_m`.

This is the special case of the Fejér cross-correlation inequality `Work.BW.fejer_cross_nonneg`
in which the second cosine series is the single point mass at `0`.
-/

namespace Work.BW

open Finset

theorem fejer_cos_series_ge (c : ℕ → ℝ) (hc0 : ∀ m, 0 ≤ c m) (hcS : Summable c)
    (K : ℕ) (a : ℝ) (ψ : ℕ → ℝ) :
    -(1/2) * (∑' m, c m) ≤
      ∑ k ∈ Finset.Icc 1 K, fejerW K k * Real.cos (2*Real.pi*k*a) *
        (∑' m, c m * Real.cos (2*Real.pi*k*ψ m)) := by
  classical
  -- The point mass at `0`, used as the second cosine series with constant phase `a`.
  set d : ℕ → ℝ := fun m => if m = 0 then 1 else 0 with hd
  have hd0 : ∀ m, 0 ≤ d m := by
    intro m; rw [hd]; by_cases h : m = 0 <;> simp [h]
  have hds : Summable d := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) ?_
    intro m hm
    rw [hd]
    simp only [Finset.mem_singleton] at hm
    simp [hm]
  -- `∑_m d_m = 1`.
  have hd_sum : (∑' m, d m) = 1 := by
    rw [tsum_eq_single 0]
    · rw [hd]; simp
    · intro b hb; rw [hd]; simp [hb]
  -- `∑_m d_m cos (k · (2πa)) = cos (2πka)`.
  have hd_cos : ∀ k : ℕ, (∑' m, d m * Real.cos ((k:ℝ) * (2*Real.pi*a)))
      = Real.cos (2*Real.pi*k*a) := by
    intro k
    rw [tsum_eq_single 0]
    · rw [hd]
      simp only [ite_true, one_mul]
      congr 1; ring
    · intro b hb; rw [hd]; simp [hb]
  -- The `c`-series with frequency `2πψ_m` is the statement's cosine series.
  have hc_cos : ∀ k : ℕ, (∑' m, c m * Real.cos ((k:ℝ) * (2*Real.pi*ψ m)))
      = (∑' m, c m * Real.cos (2*Real.pi*k*ψ m)) := by
    intro k
    apply tsum_congr; intro m
    congr 1; ring_nf
  -- The two Fejér weights coincide.
  have hW : ∀ k : ℕ, lmW K k = fejerW K k := by
    intro k; simp only [lmW, fejerW]
  -- The general Fejér cross-correlation inequality.
  have hcross := fejer_cross_nonneg K c d (fun m => 2*Real.pi*ψ m) (fun _ => 2*Real.pi*a)
      hc0 hd0 hcS hds
  -- Rewrite it into the shape of the statement.
  have hrewrite : (∑ k ∈ Finset.Icc 1 K, lmW K k *
        ((∑' m, c m * Real.cos ((k:ℝ) * (2*Real.pi*ψ m))) *
         (∑' m, d m * Real.cos ((k:ℝ) * (2*Real.pi*a)))))
      = ∑ k ∈ Finset.Icc 1 K, fejerW K k * Real.cos (2*Real.pi*k*a) *
          (∑' m, c m * Real.cos (2*Real.pi*k*ψ m)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hd_cos k, hc_cos k, hW k]
    ring
  rw [hrewrite, hd_sum, mul_one] at hcross
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.tsum_pow_div_shift -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The power series of `-log (1 - x)` for `|x| < 1` gives, after removing the
`m = 0` and `m = 1` terms and reindexing, the identity

`∑_{m} ε^{m+2}/(m+2) = log (1/(1-ε)) - ε`  for `0 ≤ ε < 1`. -/
theorem tsum_pow_div_shift {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∑' m : ℕ, ε^(m+2)/((m:ℝ)+2)) = Real.log (1/(1-ε)) - ε := by
  have habs : |ε| < 1 := by rw [abs_of_nonneg hε0]; exact hε1
  have hlog : -Real.log (1 - ε) = Real.log (1/(1-ε)) := by
    have hne : (1:ℝ) - ε ≠ 0 := by linarith
    rw [Real.log_div one_ne_zero hne, Real.log_one]; ring
  -- the Mathlib Taylor series for `log`, stated with limit `log (1/(1-ε))`
  have hf : HasSum (fun n : ℕ => ε^(n+1)/((n:ℝ)+1)) (Real.log (1/(1-ε))) := by
    have hsum := Real.hasSum_pow_div_log_of_abs_lt_one habs
    rw [hlog] at hsum
    exact hsum
  -- reindex the series by `n ↦ n + 1` and subtract the `n = 0` term `ε`
  have hfun : (fun n : ℕ => (fun k : ℕ => ε^(k+1)/((k:ℝ)+1)) (n+1))
      = fun n : ℕ => ε^(n+2)/((n:ℝ)+2) := by
    funext n
    change ε^((n+1)+1)/((((n+1) : ℕ) : ℝ)+1) = ε^(n+2)/((n:ℝ)+2)
    have h1' : (n+1)+1 = n+2 := by omega
    have h2' : (((n+1 : ℕ)) : ℝ) + 1 = (n:ℝ) + 2 := by push_cast; ring
    rw [h1', h2']
  have h3 : HasSum (fun n : ℕ => ε^(n+2)/((n:ℝ)+2)) (Real.log (1/(1-ε)) - ε) := by
    have key : HasSum (fun n : ℕ => (fun k : ℕ => ε^(k+1)/((k:ℝ)+1)) (n+1))
        (Real.log (1/(1-ε)) - ε) := by
      refine (hasSum_nat_add_iff (f := fun k : ℕ => ε^(k+1)/((k:ℝ)+1)) 1).mpr ?_
      have h0 : ∑ i ∈ Finset.range 1, ε^(i+1)/((i:ℝ)+1) = ε := by simp
      rw [h0]
      have : Real.log (1/(1-ε)) - ε + ε = Real.log (1/(1-ε)) := by ring
      rw [this]
      exact hf
    rwa [hfun] at key
  rw [h3.tsum_eq]

end Work.BW

end

/- SOURCE: Submission.Work.BW.fejer_cosFourier_tail_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- The coefficient sequence of the tail `∑_{m} c_m cos(2π m t)` of the Fourier series of
`cosFourier ε`. -/
private noncomputable def bwLocal50_tailCoeff (ε : ℝ) (m : ℕ) : ℝ := ε^(m+2)/((m:ℝ)+2)

private lemma bwLocal50_tailCoeff_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (m : ℕ) : 0 ≤ bwLocal50_tailCoeff ε m := by
  rw [bwLocal50_tailCoeff]; positivity

private lemma bwLocal50_tailCoeff_summable {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Summable (bwLocal50_tailCoeff ε) := by
  have hgeo : Summable (fun m : ℕ => ε^(m+2)) := by
    have h := summable_geometric_of_lt_one hε0 hε1
    simpa [pow_add, mul_comm] using h.mul_left (ε^2)
  refine Summable.of_norm_bounded hgeo (fun m => ?_)
  rw [bwLocal50_tailCoeff, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (pow_nonneg hε0 _), abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)+2)]
  have hle : (1:ℝ) ≤ (m:ℝ)+2 := by
    have hm : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  calc ε^(m+2)/((m:ℝ)+2) ≤ ε^(m+2)/1 :=
        div_le_div_of_nonneg_left (pow_nonneg hε0 _) one_pos hle
    _ = ε^(m+2) := by ring

theorem fejer_cosFourier_tail_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (K : ℕ) (θ ψ : ℝ) :
    -(1/2) * (Real.log (1/(1-ε)) - ε) ≤
      ∑ k ∈ Finset.Icc 1 K, fejerW K k * Real.cos (2*Real.pi*k*θ) *
        (cosFourier ε ((k:ℝ)*ψ) - ε * Real.cos (2*Real.pi*k*ψ)) := by
  have h := fejer_cos_series_ge (bwLocal50_tailCoeff ε) (bwLocal50_tailCoeff_nonneg hε0)
      (bwLocal50_tailCoeff_summable hε0 hε1) K θ (fun m => ((m:ℝ)+2)*ψ)
  have hmass : (∑' m, bwLocal50_tailCoeff ε m) = Real.log (1/(1-ε)) - ε := by
    simpa [bwLocal50_tailCoeff] using tsum_pow_div_shift hε0 hε1
  rw [hmass] at h
  refine le_of_le_of_eq h ?_
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (2:ℝ)*Real.pi*(k:ℝ)*ψ = 2*Real.pi*((k:ℝ)*ψ) by ring,
    cosFourier_sub_cos hε0 hε1 ((k:ℝ)*ψ)]
  congr 1
  apply tsum_congr
  intro m
  rw [bwLocal50_tailCoeff]
  congr 1
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_double_mul_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem sum_double_mul_ge {s : Finset ℕ} {m n : ℕ} (w : ℕ → ℝ) (U : Fin m → ℕ → ℝ) (V : Fin n → ℕ → ℝ)
    (C : Fin m → Fin n → ℝ) (h : ∀ i j, C i j ≤ ∑ k ∈ s, w k * (U i k * V j k)) :
    ∑ i, ∑ j, C i j ≤ ∑ k ∈ s, w k * (∑ i, U i k) * (∑ j, V j k) := by
  have h2 : (∑ i, ∑ j, ∑ k ∈ s, w k * (U i k * V j k))
      = ∑ k ∈ s, w k * (∑ i, U i k) * (∑ j, V j k) := by
    symm
    calc (∑ k ∈ s, w k * (∑ i, U i k) * (∑ j, V j k))
        = ∑ k ∈ s, ∑ i, ∑ j, w k * (U i k * V j k) := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ k ∈ s, w k * (U i k * V j k) := by
          rw [Finset.sum_comm (s := s) (t := Finset.univ)]
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
  calc ∑ i, ∑ j, C i j
      ≤ ∑ i, ∑ j, ∑ k ∈ s, w k * (U i k * V j k) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact h i j
    _ = ∑ k ∈ s, w k * (∑ i, U i k) * (∑ j, V j k) := h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.logMoment_sq_ge_lin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

theorem logMoment_sq_ge_lin {n : ℕ} (ε θ : Fin n → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hε0 : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j < 1) :
    ((K:ℝ)+1)/4 * ∑ j, (ε j)^2 - (∑ j, ε j) * (∑ j, Real.log (1/(1-ε j)))
      ≤ ∑ k ∈ Finset.Icc 1 K,
          (1 - (k:ℝ)/((K:ℝ)+1)) *
            (∑ j, Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖)^2 := by
  classical
  set F : ℕ → ℝ := fun k => ∑ j, cosFourier (ε j) ((k:ℝ) * (θ j)) with hF
  set A : ℕ → ℝ := fun k => ∑ j, ε j * Real.cos (2*Real.pi*k*(θ j)) with hA
  have hFk : ∀ k : ℕ, F k = ∑ j, cosFourier (ε j) ((k:ℝ) * (θ j)) := fun k => by simp only [hF]
  have hAk : ∀ k : ℕ, A k = ∑ j, ε j * Real.cos (2*Real.pi*k*(θ j)) := fun k => by simp only [hA]
  have hBk : ∀ k : ℕ, F k - A k = ∑ j, (cosFourier (ε j) ((k:ℝ) * (θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j))) := by
    intro k
    rw [hFk k, hAk k, ← Finset.sum_sub_distrib]
  -- rewrite sigma_k = - F k
  have hσ : ∀ k : ℕ, (∑ j, Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖) = - F k := by
    intro k
    rw [hFk k, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [cosFourier_eq_log (ε j) (le_of_lt (hε0 j)) (hε1 j) ((k:ℝ)*(θ j)), neg_neg]
    congr 1
    rw [norm_sub_rev]
    congr 1
    have hexp : Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))
        = Complex.exp (Complex.I * ↑(2*Real.pi*((k:ℝ)*(θ j)))) := by
      congr 1
      push_cast
      ring
    rw [hexp]
  -- the weight is fejerW
  have hw : ∀ k : ℕ, (1 - (k:ℝ)/((K:ℝ)+1)) = fejerW K k := by
    intro k
    rw [fejerW]
  -- piece 1
  have hA2 : ((K:ℝ)+1)/4 * (∑ j, (ε j)^2) - (1/2) * (∑ j, ε j)^2
      ≤ ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k)^2 := by
    have h := fejer_sum_cos_sq_ge ε θ K (fun j => le_of_lt (hε0 j))
    have heq : ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k)^2
        = ∑ k ∈ Finset.Icc 1 K, fejerW K k * (∑ j, ε j * Real.cos (2*Real.pi*k*(θ j)))^2 := by
      apply Finset.sum_congr rfl; intro k hk; rw [hAk k]
    rw [heq]; exact h
  -- piece 2
  have hAB : -(1/2) * ((∑ j, ε j) * ((∑ j, Real.log (1/(1-ε j))) - ∑ j, ε j))
      ≤ ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k) * (F k - A k) := by
    have hpair : ∀ i j, -(1/2) * (ε i * (Real.log (1/(1-ε j)) - ε j))
        ≤ ∑ k ∈ Finset.Icc 1 K, fejerW K k *
            ((ε i * Real.cos (2*Real.pi*k*(θ i))) * (cosFourier (ε j) ((k:ℝ)*(θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j)))) := by
      intro i j
      have hp := fejer_cosFourier_tail_ge (le_of_lt (hε0 j)) (hε1 j) K (θ i) (θ j)
      have hεi : 0 ≤ ε i := le_of_lt (hε0 i)
      calc -(1/2) * (ε i * (Real.log (1/(1-ε j)) - ε j))
          = ε i * (-(1/2) * (Real.log (1/(1-ε j)) - ε j)) := by ring
        _ ≤ ε i * (∑ k ∈ Finset.Icc 1 K, fejerW K k * Real.cos (2*Real.pi*k*(θ i)) *
              (cosFourier (ε j) ((k:ℝ)*(θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j)))) :=
              mul_le_mul_of_nonneg_left hp hεi
        _ = ∑ k ∈ Finset.Icc 1 K, fejerW K k *
              ((ε i * Real.cos (2*Real.pi*k*(θ i))) * (cosFourier (ε j) ((k:ℝ)*(θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j)))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k hk; ring
    have hmain := sum_double_mul_ge (s := Finset.Icc 1 K) (w := fejerW K)
        (U := fun i k => ε i * Real.cos (2*Real.pi*k*(θ i)))
        (V := fun j k => cosFourier (ε j) ((k:ℝ)*(θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j)))
        (C := fun i j => -(1/2) * (ε i * (Real.log (1/(1-ε j)) - ε j))) hpair
    have hR : ∑ k ∈ Finset.Icc 1 K, fejerW K k * (∑ i, ε i * Real.cos (2*Real.pi*k*(θ i))) *
          (∑ j, (cosFourier (ε j) ((k:ℝ)*(θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j))))
        = ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k) * (F k - A k) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [hAk k, hBk k]
    have h1 : (∑ j, (Real.log (1/(1-ε j)) - ε j)) = (∑ j, Real.log (1/(1-ε j))) - ∑ j, ε j :=
      Finset.sum_sub_distrib (fun j => Real.log (1/(1-ε j))) (fun j => ε j)
    have h2 : (∑ j, ε j) * (∑ j, (Real.log (1/(1-ε j)) - ε j))
        = ∑ i, ∑ j, ε i * (Real.log (1/(1-ε j)) - ε j) := by
      rw [Finset.sum_mul_sum]
    have hL : ∑ i, ∑ j, -(1/2) * (ε i * (Real.log (1/(1-ε j)) - ε j))
        = -(1/2) * ((∑ j, ε j) * ((∑ j, Real.log (1/(1-ε j))) - ∑ j, ε j)) := by
      rw [← h1, h2, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum]
    calc -(1/2) * ((∑ j, ε j) * ((∑ j, Real.log (1/(1-ε j))) - ∑ j, ε j))
        = ∑ i, ∑ j, -(1/2) * (ε i * (Real.log (1/(1-ε j)) - ε j)) := hL.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 K, fejerW K k * (∑ i, ε i * Real.cos (2*Real.pi*k*(θ i))) *
            (∑ j, (cosFourier (ε j) ((k:ℝ)*(θ j)) - ε j * Real.cos (2*Real.pi*k*(θ j)))) := hmain
      _ = ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k) * (F k - A k) := hR
  -- drop the square
  have hconv : ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k)^2
        + 2 * (∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k) * (F k - A k))
      ≤ ∑ k ∈ Finset.Icc 1 K, fejerW K k * (F k)^2 := by
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        fejerW K k * (A k)^2 + 2 * (fejerW K k * (A k) * (F k - A k)) ≤ fejerW K k * (F k)^2 := by
      intro k hk
      have hk' : k ≤ K + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
      have hw0 : 0 ≤ fejerW K k := fejerW_nonneg hk'
      have hid : fejerW K k * (F k)^2 - (fejerW K k * (A k)^2 + 2 * (fejerW K k * (A k) * (F k - A k)))
          = fejerW K k * (F k - A k)^2 := by ring
      nlinarith [hid, mul_nonneg hw0 (sq_nonneg (F k - A k))]
    have hs := Finset.sum_le_sum hpt
    have hs2 : ∑ k ∈ Finset.Icc 1 K, (fejerW K k * (A k)^2 + 2 * (fejerW K k * (A k) * (F k - A k)))
        = ∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k)^2
          + 2 * (∑ k ∈ Finset.Icc 1 K, fejerW K k * (A k) * (F k - A k)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    linarith [hs, hs2]
  -- assemble
  simp_rw [hw, hσ, neg_sq]
  linarith [hconv, hA2, hAB, sq_nonneg (∑ j, ε j)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sigma_pigeonhole -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Gauss sum: `∑_{k=1}^{K} k = K(K+1)/2` over the reals. -/
lemma sum_Icc_one_id (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega), ih]
    push_cast
    ring

/-- The Fejér weight normalisation: `∑_{k=1}^{K} (1 - k/(K+1)) = K/2`. -/
lemma fejer_sum (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / (K + 1)) = (K : ℝ) / 2 := by
  have hterm : ∀ k : ℕ, (1 - (k : ℝ) / (K + 1))
      = (((K : ℝ) + 1) - (k : ℝ)) / ((K : ℝ) + 1) := by
    intro k
    have h : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp <;> ring
  have hcongr : ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / (K + 1))
      = ∑ k ∈ Finset.Icc 1 K, (((K : ℝ) + 1) - (k : ℝ)) / ((K : ℝ) + 1) :=
    Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hcongr]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  rw [show K + 1 - 1 = K by omega]
  rw [sum_Icc_one_id]
  simp only [nsmul_eq_mul]
  have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
  field_simp <;> ring

/-- Weighted interval bound: if `t ≤ x i ≤ M` on `s` and the weighted mean of `x` is at most
`A`, then the weighted mean square is at most `(t+M)*A - t*M*∑ w`. -/
lemma weighted_sq_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {t M A : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, t ≤ x i) (hxu : ∀ i ∈ s, x i ≤ M)
    (hm : ∑ i ∈ s, w i * x i ≤ A) (hTM : 0 ≤ t + M) :
    ∑ i ∈ s, w i * (x i) ^ 2 ≤ (t + M) * A - t * M * ∑ i ∈ s, w i := by
  have hpt : ∀ i ∈ s, w i * (x i) ^ 2 ≤ w i * ((t + M) * x i - t * M) := by
    intro i hi
    have h1 : 0 ≤ x i - t := sub_nonneg.mpr (hx i hi)
    have h2 : 0 ≤ M - x i := sub_nonneg.mpr (hxu i hi)
    have h3 : 0 ≤ (x i - t) * (M - x i) := mul_nonneg h1 h2
    have h4 : (x i) ^ 2 ≤ (t + M) * x i - t * M := by nlinarith [h3]
    exact mul_le_mul_of_nonneg_left h4 (hw i hi)
  calc ∑ i ∈ s, w i * (x i) ^ 2
      ≤ ∑ i ∈ s, w i * ((t + M) * x i - t * M) := Finset.sum_le_sum hpt
    _ = ∑ i ∈ s, ((t + M) * (w i * x i) - t * M * w i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (t + M) * (∑ i ∈ s, w i * x i) - t * M * (∑ i ∈ s, w i) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (t + M) * A - t * M * (∑ i ∈ s, w i) := by
          have h := mul_le_mul_of_nonneg_left hm hTM
          linarith

/-- Final algebra step: the threshold `2(AM-B)/(KM-2A)` controls the quadratic expression. -/
lemma final_algebra {K : ℕ} {A B M t : ℝ} (hden : 2 * A < (K : ℝ) * M)
    (ht : 2 * (A * M - B) / ((K : ℝ) * M - 2 * A) < t) :
    (t + M) * A - t * M * ((K : ℝ) / 2) < B := by
  have hpos : 0 < (K : ℝ) * M - 2 * A := by linarith
  have hkey : 2 * (A * M - B) < t * ((K : ℝ) * M - 2 * A) := (div_lt_iff₀ hpos).mp ht
  nlinarith [hkey]

/-- **Pigeonhole / "cancellation" step** (Blanksby–Montgomery, Lemma 3).

Let `σ : ℕ → ℝ` be bounded above by `N log 2` on `{1,…,K}` and suppose that its Fejér-weighted
mean is at most `A` while its Fejér-weighted mean square is at least `B`:
`∑_{k=1}^K (1-k/(K+1)) σ_k ≤ A` and `B ≤ ∑_{k=1}^K (1-k/(K+1)) σ_k²`.
Then some `σ_k` is very negative: either `σ_k ≤ -N log 2` (trivial case), or
`σ_k ≤ 2(A·N log 2 − B)/(K·N log 2 − 2A)`.

This is the algebraic core: a bounded mean together with a large mean square forces large
negative values. -/
theorem sigma_pigeonhole {N K : ℕ} (σ : ℕ → ℝ) {A B : ℝ} (hK : 1 ≤ K) (hA : 0 < A)
    (hden : 2 * A < K * N * Real.log 2)
    (hub : ∀ k ∈ Finset.Icc 1 K, σ k ≤ N * Real.log 2)
    (hmean : ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / (K + 1)) * σ k ≤ A)
    (hms : B ≤ ∑ k ∈ Finset.Icc 1 K, (1 - (k : ℝ) / (K + 1)) * (σ k) ^ 2) :
    ∃ k ∈ Finset.Icc 1 K, σ k ≤ max (-(N : ℝ) * Real.log 2)
      (2 * (A * N * Real.log 2 - B) / (K * N * Real.log 2 - 2 * A)) := by
  obtain ⟨k0, hk0mem, hk0min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 K) σ (Finset.nonempty_Icc.mpr hK)
  refine ⟨k0, hk0mem, ?_⟩
  let M : ℝ := (N : ℝ) * Real.log 2
  have hKN : K * N * Real.log 2 = (K : ℝ) * M := by push_cast; ring
  have hMhub : ∀ k ∈ Finset.Icc 1 K, σ k ≤ M := by intro k hk; exact hub k hk
  have hdenM : 2 * A < (K : ℝ) * M := by rw [← hKN]; exact hden
  have hMneg : -(N : ℝ) * Real.log 2 = -M := by ring
  have hAM : A * N * Real.log 2 = A * M := by ring
  have hgoal_eq : max (-(N : ℝ) * Real.log 2)
        (2 * (A * N * Real.log 2 - B) / (K * N * Real.log 2 - 2 * A)) =
      max (-M) (2 * (A * M - B) / ((K : ℝ) * M - 2 * A)) := by
    rw [hMneg, hAM, hKN]
  rw [hgoal_eq]
  by_cases hle : σ k0 ≤ -M
  · exact le_trans hle (le_max_left _ _)
  · push_neg at hle
    refine le_trans ?_ (le_max_right _ _)
    by_contra hc
    push_neg at hc
    let w : ℕ → ℝ := fun k => 1 - (k : ℝ) / (K + 1)
    have hw : ∀ i ∈ Finset.Icc 1 K, 0 ≤ w i := by
      intro i hi
      obtain ⟨_, hi2⟩ := Finset.mem_Icc.mp hi
      have hcast : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hi2
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      show (0 : ℝ) ≤ 1 - (i : ℝ) / ((K : ℝ) + 1)
      have h1 : (i : ℝ) / ((K : ℝ) + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
    have hTM : (0 : ℝ) ≤ σ k0 + M := by linarith [hle]
    have hsq := weighted_sq_le (Finset.Icc 1 K) w σ hw hk0min hMhub hmean hTM
    have hwfejer : ∑ i ∈ Finset.Icc 1 K, w i = (K : ℝ) / 2 := fejer_sum K
    rw [hwfejer] at hsq
    have hfinal : (σ k0 + M) * A - σ k0 * M * ((K : ℝ) / 2) < B := final_algebra hdenM hc
    have hms' : B ≤ ∑ i ∈ Finset.Icc 1 K, w i * (σ i) ^ 2 := hms
    linarith [hms', hsq, hfinal]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sigmaLessThanSumLog -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

private noncomputable def bwLocal54_sigmaF {N : ℕ} (ε θ : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ j, Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖

private lemma bwLocal54_exp_arg_eq (k : ℕ) (x : ℝ) :
    Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(x:ℂ))
      = Complex.exp (Complex.I * ((2*Real.pi*(k:ℝ)*x : ℝ) : ℂ)) := by
  congr 1
  push_cast
  ring

private lemma bwLocal54_log_le_log_one_add {ε φ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Real.log ‖(1:ℂ) - (ε:ℂ) * Complex.exp (Complex.I * (φ:ℂ))‖ ≤ Real.log (1 + ε) := by
  have hnorm : ‖(ε:ℂ) * Complex.exp (Complex.I * (φ:ℂ))‖ = ε := by
    rw [norm_mul, Complex.norm_of_nonneg hε0]
    have hthis : Complex.exp (Complex.I * (φ:ℂ)) = Complex.exp ((φ:ℂ) * Complex.I) := by
      rw [mul_comm]
    rw [hthis, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpos : 0 < ‖(1:ℂ) - (ε:ℂ) * Complex.exp (Complex.I * (φ:ℂ))‖ := by
    rw [norm_pos_iff]
    intro h
    have h2 : (1:ℂ) = (ε:ℂ) * Complex.exp (Complex.I * (φ:ℂ)) := sub_eq_zero.mp h
    have h3 : (1:ℝ) = ε := by
      have hc := congrArg norm h2
      rw [norm_one, hnorm] at hc
      exact hc
    linarith
  refine Real.log_le_log hpos ?_
  calc ‖(1:ℂ) - (ε:ℂ) * Complex.exp (Complex.I * (φ:ℂ))‖
      ≤ ‖(1:ℂ)‖ + ‖(ε:ℂ) * Complex.exp (Complex.I * (φ:ℂ))‖ := norm_sub_le _ _
    _ = 1 + ε := by rw [norm_one, hnorm]

private lemma bwLocal54_sigmaF_le {N : ℕ} (ε θ : Fin N → ℝ) (k : ℕ)
    (hε0 : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j < 1) :
    bwLocal54_sigmaF ε θ k ≤ ∑ j, Real.log (1 + ε j) := by
  rw [bwLocal54_sigmaF]
  apply Finset.sum_le_sum
  intro j _
  rw [bwLocal54_exp_arg_eq k (θ j)]
  exact bwLocal54_log_le_log_one_add (le_of_lt (hε0 j)) (hε1 j)

private lemma bwLocal54_forty_three_48_le {ε : ℝ} (h : Real.exp (-(1/A0)) ≤ ε) : (43:ℝ)/48 ≤ ε := by
  have h1 := Real.add_one_le_exp (-(1/A0))
  have h1A0 : (1:ℝ)/A0 = 5/48 := by rw [show A0 = (48:ℝ)/5 from rfl]; norm_num
  rw [h1A0] at h h1
  linarith

private lemma bwLocal54_log_eps_add_nonneg {ε : ℝ} (hε : Real.exp (-(1/A0)) ≤ ε) (hε1 : ε < 1) :
    0 ≤ Real.log ε + Real.log (1 + ε) := by
  have h43 := bwLocal54_forty_three_48_le hε
  have hpos : 0 < ε := by linarith
  have hprod : 1 ≤ ε * (1 + ε) := by
    have h3 : (43:ℝ)/48 * (1 + 43/48) ≤ ε * (1 + ε) := by nlinarith [h43, hpos]
    have h4 : (1:ℝ) ≤ 43/48 * (1 + 43/48) := by norm_num
    linarith
  have hlog : Real.log (ε * (1+ε)) = Real.log ε + Real.log (1+ε) :=
    Real.log_mul (ne_of_gt hpos) (by positivity)
  rw [← hlog]
  exact Real.log_nonneg hprod

private lemma bwLocal54_half_le_log_one_add {ε : ℝ} (hε : Real.exp (-(1/A0)) ≤ ε) (hε1 : ε < 1) :
    (1:ℝ)/2 ≤ Real.log (1 + ε) := by
  have h43 := bwLocal54_forty_three_48_le hε
  have h2 : (1:ℝ) + 43/48 ≤ 1 + ε := by linarith
  have hexp : Real.exp 1 < ((91:ℝ)/48)^2 := by
    have h := Real.exp_one_lt_d9
    have h' : (2.7182818286:ℝ) < ((91:ℝ)/48)^2 := by norm_num
    linarith
  have hsq : ((91:ℝ)/48)^2 ≤ (1 + ε)^2 := by
    have h4 : (0:ℝ) ≤ (91:ℝ)/48 := by norm_num
    have h5 : (0:ℝ) ≤ 1 + ε := by linarith [h43]
    nlinarith [h2, h4, h5]
  have hle : Real.exp 1 ≤ (1 + ε)^2 := le_of_lt (lt_of_lt_of_le hexp hsq)
  have hlog := Real.log_le_log (Real.exp_pos 1) hle
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma bwLocal54_hnumEpsLocal {N : ℕ} (hN : 2 ≤ N) (ε : Fin N → ℝ)
    (hε0 : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j < 1)
    (hεlow : ∀ j, Real.exp (-(1/A0)) ≤ ε j)
    (hεhigh : ∀ j, ε j ≤ rhoP N)
    (hprod : Real.exp (-(2/A0)) ≤ ∏ j, ε j) :
    (∑ j, Real.log (1 + ε j)) * ((1/2) * ∑ j, Real.log (1/(1 - ε j)))
      + (∑ j, Real.log (ε j)) * ((1/2) * ∑ j, Real.log (1/(1 - ε j))
          - (∑ j, Real.log (1 + ε j)) * ((KK N : ℝ)/2))
      < ((KK N : ℝ) + 1)/4 * (∑ j, (ε j)^2)
          - (∑ j, ε j) * (∑ j, Real.log (1/(1 - ε j))) := by
  set Lp : ℝ := ∑ j, Real.log (1 + ε j) with hLp
  set L : ℝ := ∑ j, Real.log (1/(1 - ε j)) with hL
  set t : ℝ := ∑ j, Real.log (ε j) with ht
  set s1 : ℝ := ∑ j, ε j with hs1
  set s2 : ℝ := ∑ j, (ε j)^2 with hs2
  set x : ℝ := (N:ℝ) * Real.log (12*(N:ℝ)) with hx
  set K : ℝ := (KK N : ℝ) with hK
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hlog12pos : 0 < Real.log (12*(N:ℝ)) := Real.log_pos (by linarith)
  have hx_pos : 0 < x := by rw [hx]; exact mul_pos hNpos hlog12pos
  have hx_nn : 0 ≤ x := le_of_lt hx_pos
  have hK_nn : (0:ℝ) ≤ K := by rw [hK]; exact Nat.cast_nonneg _
  have hA0_1 : (1:ℝ)/A0 = 5/48 := by unfold A0; norm_num
  have hA0_2 : (2:ℝ)/A0 = 5/24 := by unfold A0; norm_num
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- (a) Lp ≤ N log 2
  have hLp_le : Lp ≤ (N:ℝ) * Real.log 2 := by
    rw [hLp]
    calc ∑ j, Real.log (1 + ε j) ≤ ∑ _j : Fin N, Real.log 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact Real.log_le_log (by linarith [hε0 j]) (by linarith [hε1 j])
      _ = (N:ℝ) * Real.log 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLp_nn : 0 ≤ Lp := by
    rw [hLp]
    exact Finset.sum_nonneg (fun j _ => Real.log_nonneg (by linarith [hε0 j]))
  -- (b) L ≥ 0, L ≤ x
  have hL_nn : 0 ≤ L := by
    rw [hL]
    apply Finset.sum_nonneg
    intro j _
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [hε1 j])]
    linarith [hε0 j]
  have hL_le : L ≤ x := by
    rw [hL, hx]
    calc ∑ j, Real.log (1/(1 - ε j)) ≤ ∑ _j : Fin N, Real.log (12*(N:ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          apply Real.log_le_log
          · exact div_pos one_pos (by linarith [hε1 j])
          · rw [div_le_iff₀ (by linarith [hε1 j])]
            have h12 : (0:ℝ) < 12*(N:ℝ) := by positivity
            have hle : (1:ℝ)/(12*(N:ℝ)) ≤ 1 - ε j := by
              have hh := hεhigh j; rw [rhoP] at hh; linarith
            have h3 : (12*(N:ℝ)) * ((1:ℝ)/(12*(N:ℝ))) ≤ (12*(N:ℝ))*(1 - ε j) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt h12)
            rw [mul_one_div, div_self (ne_of_gt h12)] at h3
            linarith
      _ = (N:ℝ) * Real.log (12*(N:ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- (c) s1 bounds
  have hs1_low : (N:ℝ) * Real.exp (-(1/A0)) ≤ s1 := by
    rw [hs1]
    calc (N:ℝ) * Real.exp (-(1/A0)) = ∑ _j : Fin N, Real.exp (-(1/A0)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j, ε j := Finset.sum_le_sum (fun j _ => hεlow j)
  have hs1_high : s1 ≤ (N:ℝ) := by
    rw [hs1]
    calc ∑ j, ε j ≤ ∑ _j : Fin N, (1:ℝ) := Finset.sum_le_sum (fun j _ => le_of_lt (hε1 j))
      _ = (N:ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- (d) s2 ≥ N exp(-2/A0)
  have hs2_low : (N:ℝ) * Real.exp (-(2/A0)) ≤ s2 := by
    rw [hs2]
    have hpt : ∀ j, Real.exp (-(2/A0)) ≤ (ε j)^2 := by
      intro j
      have h1 : (Real.exp (-(1/A0)))^2 ≤ (ε j)^2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (hεlow j) 2
      have h2 : (Real.exp (-(1/A0)))^2 = Real.exp (-(2/A0)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [h2] at h1
    calc (N:ℝ) * Real.exp (-(2/A0)) = ∑ _j : Fin N, Real.exp (-(2/A0)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j, (ε j)^2 := Finset.sum_le_sum (fun j _ => hpt j)
  -- (e) t bounds
  have ht_le : t ≤ 0 := by
    rw [ht]
    exact Finset.sum_nonpos (fun j _ => Real.log_nonpos (le_of_lt (hε0 j)) (le_of_lt (hε1 j)))
  have ht_low : -(2/A0) ≤ t := by
    rw [ht]
    have hprodlog : (∑ j, Real.log (ε j)) = Real.log (∏ j, ε j) := by
      rw [Real.log_prod (s := Finset.univ) (f := ε) (fun j _ => ne_of_gt (hε0 j))]
    rw [hprodlog]
    have := Real.log_le_log (Real.exp_pos (-(2/A0))) hprod
    rwa [Real.log_exp] at this
  -- (f) floor bounds
  have hK_le : K ≤ (54/5) * x := by
    rw [hK, hx]
    simp only [KK, B0]
    have hnn : (0:ℝ) ≤ 54/5 * ↑N * Real.log (12*↑N) :=
      mul_nonneg (mul_nonneg (by norm_num) hNpos.le) hlog12pos.le
    have hfl := Nat.floor_le hnn
    linarith
  have hK_ge : (54/5) * x ≤ K + 1 := by
    rw [hK, hx]
    simp only [KK, B0]
    have hfl := Nat.sub_one_lt_floor ((54/5) * (↑N) * Real.log (12*↑N))
    linarith
  -- bracket nonneg and upper bound
  have he_pos : (4:ℝ)/5 ≤ Real.exp (-(1/A0)) := by
    have h1 := mahler_num_exp.1
    have h2 : Real.exp (-(5/24)) ≤ Real.exp (-(1/A0)) := by
      apply Real.exp_le_exp.mpr
      rw [hA0_1]; norm_num
    linarith
  have hbr_nn : 0 ≤ s1 + (1/2)*Lp + (1/2)*t := by
    have h2e : 2 * (4/5:ℝ) ≤ (N:ℝ) * Real.exp (-(1/A0)) :=
      mul_le_mul hN2 he_pos (by norm_num) hNpos.le
    linarith [hs1_low, ht_low, h2e, hLp_nn, hA0_1, hA0_2]
  have hbr : s1 + (1/2)*Lp + (1/2)*t ≤ (N:ℝ) + (1/2)*((N:ℝ)*Real.log 2) := by
    linarith [hs1_high, hLp_le, ht_le]
  have hLL : L*(s1 + (1/2)*Lp + (1/2)*t) ≤ x*((N:ℝ) + (1/2)*((N:ℝ)*Real.log 2)) :=
    mul_le_mul hL_le hbr hbr_nn hx_nn
  -- t*Lp lower bound
  have h_tLp : -(2/A0) * ((N:ℝ)*Real.log 2) ≤ t*Lp := by
    have h1 : (-(2/A0))*Lp ≤ t*Lp := mul_le_mul_of_nonneg_right ht_low hLp_nn
    have hc : -(2/A0) ≤ 0 := by linarith [hA0_2]
    have h2 : (-(2/A0))*((N:ℝ)*Real.log 2) ≤ (-(2/A0))*Lp :=
      mul_le_mul_of_nonpos_left hLp_le hc
    linarith
  have hLk : -(1/A0) * ((N:ℝ)*Real.log 2) * K ≤ t*(Lp*(K/2)) := by
    have hK2 : (0:ℝ) ≤ K/2 := by linarith [hK_nn]
    have h1 : (-(2/A0) * ((N:ℝ)*Real.log 2)) * (K/2) ≤ (t*Lp) * (K/2) :=
      mul_le_mul_of_nonneg_right h_tLp hK2
    have h2 : (t*Lp)*(K/2) = t*(Lp*(K/2)) := by ring
    have h3 : (-(2/A0) * ((N:ℝ)*Real.log 2)) * (K/2) = -(1/A0) * ((N:ℝ)*Real.log 2) * K := by
      rw [hA0_2, hA0_1]; ring
    linarith [h1, h2, h3]
  -- (g) core numeric fact
  have hcore : 0 < (27/10)*Real.exp (-(5/24)) - (1 + (13/8)*Real.log 2) := by
    have h1 := mahler_num_exp.1
    have h2 := Real.log_two_lt_d9
    nlinarith [h1, h2]
  -- assemble
  have hexp_eq : Real.exp (-(2/A0)) = Real.exp (-(5/24)) := by
    congr 1; rw [hA0_2]
  have h1c : (27/10)*x ≤ (K+1)/4 := by linarith [hK_ge]
  have hA : (27/10)*x*((N:ℝ)*Real.exp (-(5/24))) ≤ (K+1)/4*s2 := by
    have ha : (27/10)*x*((N:ℝ)*Real.exp (-(2/A0))) ≤ (K+1)/4*((N:ℝ)*Real.exp (-(2/A0))) :=
      mul_le_mul_of_nonneg_right h1c (mul_nonneg hNpos.le (Real.exp_pos _).le)
    have hb : (K+1)/4*((N:ℝ)*Real.exp (-(2/A0))) ≤ (K+1)/4*s2 :=
      mul_le_mul_of_nonneg_left hs2_low (by linarith [hK_nn])
    have hc : (27/10)*x*((N:ℝ)*Real.exp (-(5/24))) = (27/10)*x*((N:ℝ)*Real.exp (-(2/A0))) := by
      rw [hexp_eq]
    rw [hc]; linarith
  have hC : -(9/8)*Real.log 2*((N:ℝ)*x) ≤ t*(Lp*(K/2)) := by
    have hc : -(1/A0) * ((N:ℝ)*Real.log 2) * ((54/5)*x) ≤
        -(1/A0) * ((N:ℝ)*Real.log 2) * K := by
      have hcoef : (0:ℝ) ≤ (1/A0) * ((N:ℝ)*Real.log 2) :=
        mul_nonneg (by rw [hA0_1]; norm_num) (mul_nonneg hNpos.le hlog2pos.le)
      nlinarith [hK_le, hcoef]
    have heq : -(1/A0) * ((N:ℝ)*Real.log 2) * ((54/5)*x) =
        -(9/8)*Real.log 2*((N:ℝ)*x) := by
      rw [hA0_1]; ring
    linarith [hc, hLk, heq]
  have hDlower : x*(N:ℝ)*((27/10)*Real.exp (-(5/24)) - (1 + (13/8)*Real.log 2))
      ≤ (K+1)/4*s2 - L*(s1 + (1/2)*Lp + (1/2)*t) + t*(Lp*(K/2)) := by
    have heq : x*(N:ℝ)*((27/10)*Real.exp (-(5/24)) - (1 + (13/8)*Real.log 2))
        = (27/10)*x*((N:ℝ)*Real.exp (-(5/24)))
          - x*((N:ℝ) + (1/2)*((N:ℝ)*Real.log 2))
          - (9/8)*Real.log 2*((N:ℝ)*x) := by ring
    rw [heq]
    linarith [hA, hLL, hC]
  have hpos : 0 < x*(N:ℝ)*((27/10)*Real.exp (-(5/24)) - (1 + (13/8)*Real.log 2)) :=
    mul_pos (mul_pos hx_pos hNpos) hcore
  have hDpos : 0 < (K+1)/4*s2 - L*(s1 + (1/2)*Lp + (1/2)*t) + t*(Lp*(K/2)) :=
    lt_of_lt_of_le hpos hDlower
  have hgoal : Lp * ((1/2)*L) + t*((1/2)*L - Lp*(K/2)) < (K+1)/4*s2 - s1*L := by
    have h := hDpos
    ring_nf at h ⊢
    linarith
  exact hgoal


theorem sigmaLessThanSumLog {N : ℕ} (hN : 2 ≤ N) (ε θ : Fin N → ℝ)
    (hε0 : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j < 1)
    (hεlow : ∀ j, Real.exp (-(1/A0)) ≤ ε j)
    (hεhigh : ∀ j, ε j ≤ rhoP N)
    (hprod : Real.exp (-(2/A0)) ≤ ∏ j, ε j) :
    ∃ k ∈ Finset.Icc 1 (KK N),
      (∑ j, Real.log ‖(1:ℂ) - (ε j : ℂ) * Complex.exp (2*Real.pi*Complex.I*(k:ℂ)*(θ j:ℂ))‖)
        < ∑ j, Real.log (ε j) := by
  classical
  obtain ⟨hK1, -, -, -⟩ := mahler_numeric hN
  by_contra hcon
  push_neg at hcon
  set K : ℕ := KK N with hKdef
  set t : ℝ := ∑ j, Real.log (ε j) with ht
  set Lp : ℝ := ∑ j, Real.log (1 + ε j) with hLp
  set L : ℝ := ∑ j, Real.log (1/(1 - ε j)) with hL
  set lam : ℝ := (1/2) * L with hlam
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hKpos : (0:ℝ) < (K:ℝ) := by
    have h1 : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK1
    linarith
  obtain ⟨k0, hk0mem, hk0min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 K) (bwLocal54_sigmaF ε θ) (Finset.nonempty_Icc.mpr hK1)
  set M0 : ℝ := bwLocal54_sigmaF ε θ k0 with hM0
  have hlow : t ≤ M0 := by
    rw [hM0]
    exact hcon k0 hk0mem
  have hupp : ∀ k ∈ Finset.Icc 1 K, bwLocal54_sigmaF ε θ k ≤ Lp := by
    intro k _
    rw [hLp]
    exact bwLocal54_sigmaF_le ε θ k hε0 hε1
  have hmin' : ∀ i ∈ Finset.Icc 1 K, M0 ≤ bwLocal54_sigmaF ε θ i := by
    intro i hi; rw [hM0]; exact hk0min i hi
  have hsum_nonneg : 0 ≤ t + Lp := by
    rw [ht, hLp, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg (fun j _ => bwLocal54_log_eps_add_nonneg (hεlow j) (hε1 j))
  have hTM : 0 ≤ M0 + Lp := by linarith
  have hw_nonneg : ∀ i ∈ Finset.Icc 1 K, 0 ≤ 1 - (i:ℝ)/((K:ℝ)+1) := by
    intro i hi
    have hi2 : i ≤ K := (Finset.mem_Icc.mp hi).2
    have hKp : (0:ℝ) < (K:ℝ) + 1 := by positivity
    rw [sub_nonneg, div_le_one hKp]
    have hcast : (i:ℝ) ≤ (K:ℝ) := by exact_mod_cast hi2
    linarith
  have hfejersum : ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) = (K:ℝ)/2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using fejer_sum K
  have hμ : ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) * bwLocal54_sigmaF ε θ k ≤ lam := by
    rw [hlam, hL]
    simpa only [bwLocal54_sigmaF] using logMoment_le ε θ K hε0 hε1
  have hsq : ((K:ℝ)+1)/4 * (∑ j, (ε j)^2) - (∑ j, ε j) * L
      ≤ ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) * (bwLocal54_sigmaF ε θ k)^2 := by
    rw [hL]
    simpa only [bwLocal54_sigmaF] using logMoment_sq_ge_lin ε θ K hK1 hε0 hε1
  have haffine : ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) * (bwLocal54_sigmaF ε θ k)^2
      ≤ Lp * lam + M0 * (lam - Lp * ((K:ℝ)/2)) := by
    have h := weighted_sq_le (Finset.Icc 1 K) (fun k => 1 - (k:ℝ)/((K:ℝ)+1)) (bwLocal54_sigmaF ε θ)
      (t := M0) (M := Lp) (A := lam) hw_nonneg hmin' hupp hμ hTM
    simp only [hfejersum] at h
    calc ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) * (bwLocal54_sigmaF ε θ k)^2
        ≤ (M0 + Lp) * lam - M0 * Lp * ((K:ℝ)/2) := h
      _ = Lp * lam + M0 * (lam - Lp * ((K:ℝ)/2)) := by ring
  have hmono : lam - Lp * ((K:ℝ)/2) ≤ 0 := by
    have hL_le : L ≤ (N:ℝ) * Real.log (12*(N:ℝ)) := by
      rw [hL]
      have hpt : ∀ j, Real.log (1/(1 - ε j)) ≤ Real.log (12*(N:ℝ)) := by
        intro j
        have hposj : (0:ℝ) < 1 - ε j := by linarith [hε1 j]
        refine Real.log_le_log (div_pos one_pos hposj) ?_
        rw [div_le_iff₀ hposj]
        have hle : (1:ℝ)/(12*(N:ℝ)) ≤ 1 - ε j := by
          have h := hεhigh j; rw [rhoP] at h; linarith
        have h12 : (0:ℝ) < 12*(N:ℝ) := by positivity
        have hmul : (12:ℝ)*(N:ℝ) * ((1:ℝ)/(12*(N:ℝ))) ≤ (12:ℝ)*(N:ℝ) * (1 - ε j) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt h12)
        have hone : (12:ℝ)*(N:ℝ) * ((1:ℝ)/(12*(N:ℝ))) = 1 := by
          rw [mul_one_div, div_self (ne_of_gt h12)]
        linarith
      calc ∑ j, Real.log (1/(1 - ε j)) ≤ ∑ j, Real.log (12*(N:ℝ)) :=
            Finset.sum_le_sum (fun j _ => hpt j)
        _ = (N:ℝ) * Real.log (12*(N:ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLp_ge : (N:ℝ)/2 ≤ Lp := by
      rw [hLp]
      have hpt : ∀ j, (1:ℝ)/2 ≤ Real.log (1 + ε j) :=
        fun j => bwLocal54_half_le_log_one_add (hεlow j) (hε1 j)
      calc (N:ℝ)/2 = ∑ j : Fin N, (1:ℝ)/2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ j, Real.log (1 + ε j) := Finset.sum_le_sum (fun j _ => hpt j)
    have hLam : (1:ℝ) ≤ Real.log (12*(N:ℝ)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h := Real.exp_one_lt_three
      linarith
    have hK_ge : (54/5) * (N:ℝ) * Real.log (12*(N:ℝ)) - 1 < (K:ℝ) := by
      have h := Nat.sub_one_lt_floor ((54/5) * (N:ℝ) * Real.log (12*(N:ℝ)))
      rw [hKdef]
      simpa only [KK, B0] using h
    have hkey : (N:ℝ) * Real.log (12*(N:ℝ)) ≤ (K:ℝ) * Lp := by
      have h1 : ((54/5) * (N:ℝ) * Real.log (12*(N:ℝ)) - 1) * ((N:ℝ)/2)
          ≤ (K:ℝ) * ((N:ℝ)/2) :=
        mul_le_mul_of_nonneg_right (le_of_lt hK_ge) (by positivity)
      have h2 : (K:ℝ) * ((N:ℝ)/2) ≤ (K:ℝ) * Lp :=
        mul_le_mul_of_nonneg_left hLp_ge (le_of_lt hKpos)
      have h4 : Real.log (12*(N:ℝ)) ≤ 2.7 * (N:ℝ) * Real.log (12*(N:ℝ)) - 0.5 := by
        nlinarith [hLam, hN2]
      have h5 : (N:ℝ) * Real.log (12*(N:ℝ))
          ≤ (N:ℝ) * (2.7 * (N:ℝ) * Real.log (12*(N:ℝ)) - 0.5) :=
        mul_le_mul_of_nonneg_left h4 (le_of_lt hNpos)
      linarith [h1, h2, h5]
    rw [hlam]
    linarith [hL_le, hkey]
  have hM0le : M0 * (lam - Lp * ((K:ℝ)/2)) ≤ t * (lam - Lp * ((K:ℝ)/2)) :=
    mul_le_mul_of_nonpos_right hlow hmono
  have hkey' : ((K:ℝ)+1)/4 * (∑ j, (ε j)^2) - (∑ j, ε j) * L
      ≤ Lp * lam + t * (lam - Lp * ((K:ℝ)/2)) := by
    calc ((K:ℝ)+1)/4 * (∑ j, (ε j)^2) - (∑ j, ε j) * L
        ≤ ∑ k ∈ Finset.Icc 1 K, (1 - (k:ℝ)/((K:ℝ)+1)) * (bwLocal54_sigmaF ε θ k)^2 := hsq
      _ ≤ Lp * lam + M0 * (lam - Lp * ((K:ℝ)/2)) := haffine
      _ ≤ Lp * lam + t * (lam - Lp * ((K:ℝ)/2)) := by linarith [hM0le]
  have hnum : Lp * lam + t * (lam - Lp * ((K:ℝ)/2))
      < ((K:ℝ)+1)/4 * (∑ j, (ε j)^2) - (∑ j, ε j) * L := by
    rw [hlam, hLp, hL, ht]
    rw [hKdef]
    exact bwLocal54_hnumEpsLocal hN ε hε0 hε1 hεlow hεhigh hprod
  linarith [hkey', hnum]

end Work.BW

end

/- SOURCE: Submission.Work.BW.rootOfUnity_of_quadratic_small -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If `α : ℂ` is a root of `X ^ 2 + t * X + s` with `s = ±1` and `(t, s)` among
the small pairs `(t, 1)` with `-2 ≤ t ≤ 2`, or `(0, -1)`, then `α` is a root of unity.
Concretely the possible roots are `±1`, `±i`, and the primitive third/sixth roots
of unity, all of which satisfy `α ^ 12 = 1`. -/
theorem rootOfUnity_of_quadratic_small (α : ℂ) (t s : ℤ)
    (hsmall : (s = 1 ∧ -2 ≤ t ∧ t ≤ 2) ∨ (s = -1 ∧ t = 0))
    (h : α ^ 2 + (t : ℂ) * α + (s : ℂ) = 0) :
    ∃ k : ℕ, 0 < k ∧ α ^ k = 1 := by
  rcases hsmall with ⟨hs, ht1, ht2⟩ | ⟨hs, ht⟩
  · -- s = 1, -2 ≤ t ≤ 2
    rw [hs] at h
    have ht : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht with h2 | h2 | h2 | h2 | h2
    · -- t = -2: (α - 1) ^ 2 = 0, so α = 1
      rw [h2] at h; push_cast at h
      refine ⟨2, by norm_num, ?_⟩
      have hsq : (α - 1) ^ 2 = 0 := by linear_combination h
      have h1 : α - 1 = 0 := by
        have : (α - 1) * (α - 1) = 0 := by simpa [pow_two] using hsq
        exact mul_self_eq_zero.mp this
      have hα : α = 1 := sub_eq_zero.mp h1
      rw [hα]; norm_num
    · -- t = -1: α ^ 2 - α + 1 = 0, so α ^ 6 = 1
      rw [h2] at h; push_cast at h
      refine ⟨6, by norm_num, ?_⟩
      have h6 : α ^ 6 - 1 = 0 := by
        linear_combination (α ^ 4 + α ^ 3 - α - 1) * h
      exact sub_eq_zero.mp h6
    · -- t = 0: α ^ 2 + 1 = 0, so α ^ 4 = 1
      rw [h2] at h; push_cast at h
      refine ⟨4, by norm_num, ?_⟩
      have h4 : α ^ 4 - 1 = 0 := by linear_combination (α ^ 2 - 1) * h
      exact sub_eq_zero.mp h4
    · -- t = 1: α ^ 2 + α + 1 = 0, so α ^ 3 = 1
      rw [h2] at h; push_cast at h
      refine ⟨3, by norm_num, ?_⟩
      have h3 : α ^ 3 - 1 = 0 := by linear_combination (α - 1) * h
      exact sub_eq_zero.mp h3
    · -- t = 2: (α + 1) ^ 2 = 0, so α = -1
      rw [h2] at h; push_cast at h
      refine ⟨2, by norm_num, ?_⟩
      have hsq : (α + 1) ^ 2 = 0 := by linear_combination h
      have h1 : α + 1 = 0 := by
        have : (α + 1) * (α + 1) = 0 := by simpa [pow_two] using hsq
        exact mul_self_eq_zero.mp this
      have hα : α = -1 := eq_neg_of_add_eq_zero_left h1
      rw [hα]; norm_num
  · -- s = -1, t = 0: α ^ 2 - 1 = 0, so α ^ 2 = 1
    rw [hs, ht] at h; push_cast at h
    refine ⟨2, by norm_num, ?_⟩
    have h2 : α ^ 2 - 1 = 0 := by linear_combination h
    exact sub_eq_zero.mp h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.false_of_quadratic_factor_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.unusedVariables false

namespace Work.BW

/-- If `α * β = ±1` and the "height" `max 1 ‖α‖ * max 1 ‖β‖` is at most `1 + c` with
`c < 1/5`, then `‖α - β‖ ^ 2 < 5`.  Indeed, writing `A = max 1 ‖α‖`, `B = max 1 ‖β‖`,
we have `A, B ≥ 1`, whence `A + B ≤ A * B + 1 ≤ 2 + c` and `0 ≤ c`; thus
`‖α - β‖ ≤ ‖α‖ + ‖β‖ ≤ A + B ≤ 2 + c < 11/5`, giving `‖α - β‖ ^ 2 < 121/25 < 5`. -/
theorem normSq_sub_lt_five (α β : ℂ) (c : ℝ) (hc : c < 1 / 5)
    (hM : max 1 ‖α‖ * max 1 ‖β‖ ≤ 1 + c) : ‖α - β‖ ^ 2 < 5 := by
  have hx1 : (1 : ℝ) ≤ max 1 ‖α‖ := le_max_left _ _
  have hy1 : (1 : ℝ) ≤ max 1 ‖β‖ := le_max_left _ _
  have hxle : ‖α‖ ≤ max 1 ‖α‖ := le_max_right _ _
  have hyle : ‖β‖ ≤ max 1 ‖β‖ := le_max_right _ _
  have hAB1 : (1 : ℝ) ≤ max 1 ‖α‖ * max 1 ‖β‖ := by
    have := mul_le_mul hx1 hy1 (by norm_num) (by linarith)
    simpa using this
  have hc0 : 0 ≤ c := by linarith
  have hsum : max 1 ‖α‖ + max 1 ‖β‖ ≤ 2 + c := by
    have h : max 1 ‖α‖ + max 1 ‖β‖ ≤ max 1 ‖α‖ * max 1 ‖β‖ + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]
    linarith
  have hnorm : ‖α - β‖ ≤ 2 + c := by
    have h1 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le α β
    linarith
  have h2 : (2 + c) ^ 2 < 5 := by nlinarith [hc, hc0]
  have h1 : ‖α - β‖ ^ 2 ≤ (2 + c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith

theorem false_of_quadratic_factor_bound (α β : ℂ) (c : ℝ) (hc : c < 1 / 5)
    (hprod : α * β = 1 ∨ α * β = -1)
    (hM : max 1 ‖α‖ * max 1 ‖β‖ ≤ 1 + c)
    (hd : 5 ≤ ‖α - β‖ ^ 2) : False :=
  absurd hd (not_le.mpr (normSq_sub_lt_five α β c hc hM))

end Work.BW

end

/- SOURCE: Submission.Work.BW.quadratic_case -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- A monic integer polynomial of degree `2` is determined by its two lowest coefficients. -/
private lemma bwLocal57_eq_quadratic_of_monic_natDegree_two (P : Polynomial ℤ) (hP : P.Monic)
    (hdeg : P.natDegree = 2) : P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext n
  match n with
  | 0 => rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  | 1 => rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  | 2 =>
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      rw [← hdeg, Polynomial.coeff_natDegree, hP.leadingCoeff]
  | k+3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      rw [if_neg (show ¬ (k + 3 = 2) by omega), if_neg (show ¬ (1 = k + 3) by omega),
        if_neg (show ¬ (k + 3 = 0) by omega)]
      ring

/-- **The degree-`2` case.** A monic irreducible quadratic `P ∈ ℤ[X]` with
`M(P) ≤ 1 + 1/(104 log 12)` has only roots of unity.

Proof: `M(P) < 2` forces `|P.coeff 0| = 1`, so `P = X² - tX + s` with `s = ±1` and `t ∈ ℤ`.  If the
roots are non-real then `|t| ≤ 1`, whence `P ∈ {X²±1, X²±X+1}` is cyclotomic; if they are real
then `P = X² - tX + s` with `|t| ≥ 3` (as `t = ±2` gives the double root `±1`, i.e. degree `< 2`),
and the largest root has modulus `≥ (3+√5)/2 > 1.618 > 1 + 1/(104 log 12)`. -/
theorem quadratic_case (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : P.natDegree = 2)
    (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 1 + 1/(52 * (2:ℝ) * Real.log 12)) :
    ∀ {α : ℂ}, (P.map (Int.castRingHom ℂ)).IsRoot α → ∃ k : ℕ, 0 < k ∧ α ^ k = 1 := by
  intro α hα
  -- The constant coefficient does not vanish (a root of an irreducible polynomial of degree `> 1`).
  have hs_ne : P.coeff 0 ≠ 0 := (roots_facts P hP hirr (by omega)).2.2.2
  -- ## numeric preparation
  have hlog12 : 1 < Real.log 12 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 12)]
    linarith [Real.exp_one_lt_three]
  have hc : 1/(52 * (2:ℝ) * Real.log 12) < 1/5 := by
    have h2 : (52:ℝ) * 2 * Real.log 12 = 104 * Real.log 12 := by norm_num
    rw [h2]
    refine one_div_lt_one_div_of_lt (by norm_num) ?_
    linarith
  -- ## the quadratic presentation of `P` and of its image `Q`
  have hPq : P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) :=
    bwLocal57_eq_quadratic_of_monic_natDegree_two P hP hdeg
  have hQq : (P.map (Int.castRingHom ℂ))
      = X^2 + C ((P.coeff 1 : ℤ) : ℂ) * X + C ((P.coeff 0 : ℤ) : ℂ) := by
    conv_lhs => rw [hPq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Int.coe_castRingHom]
  -- ## the equation satisfied by a root
  have heval : α^2 + ((P.coeff 1 : ℤ) : ℂ) * α + ((P.coeff 0 : ℤ) : ℂ) = 0 := by
    have h : (P.map (Int.castRingHom ℂ)).eval α = 0 := Polynomial.IsRoot.def.mp hα
    rw [hQq] at h
    simpa using h
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h : ((P.coeff 0 : ℤ) : ℂ) = 0 := by simpa using heval
    exact hs_ne (by exact_mod_cast h)
  -- ## the second root
  set β : ℂ := ((P.coeff 0 : ℤ) : ℂ) / α with hβdef
  have hαβ : α * β = ((P.coeff 0 : ℤ) : ℂ) := by
    rw [hβdef, div_eq_mul_inv, mul_comm α, mul_assoc, inv_mul_cancel₀ hα0, mul_one]
  have hsum : α + β = -((P.coeff 1 : ℤ) : ℂ) := by
    have h3 : α * (α + ((P.coeff 1 : ℤ) : ℂ) + β) = 0 := by
      have h4 : α * (α + ((P.coeff 1 : ℤ) : ℂ) + β)
          = α^2 + ((P.coeff 1 : ℤ) : ℂ) * α + α * β := by ring
      rw [h4, hαβ]; exact heval
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hα0
    · linear_combination h
  have hfac : (P.map (Int.castRingHom ℂ)) = (X - C α) * (X - C β) := by
    have ht : ((P.coeff 1 : ℤ) : ℂ) = -(α + β) := by rw [hsum, neg_neg]
    have hs : ((P.coeff 0 : ℤ) : ℂ) = α * β := by rw [hαβ]
    rw [hQq, ht, hs]
    simp only [Polynomial.C_add, Polynomial.C_neg, Polynomial.C_mul]
    ring
  -- ## Mahler measure as a product over the two roots
  have hMfac : (P.map (Int.castRingHom ℂ)).mahlerMeasure = max 1 ‖α‖ * max 1 ‖β‖ := by
    rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C]
  have hM' : max 1 ‖α‖ * max 1 ‖β‖ ≤ 1 + 1/(52 * (2:ℝ) * Real.log 12) := hMfac ▸ hM
  -- ## the constant coefficient is `±1`
  have hs_le : ‖((P.coeff 0 : ℤ) : ℂ)‖ ≤ 1 + 1/(52 * (2:ℝ) * Real.log 12) := by
    calc ‖((P.coeff 0 : ℤ) : ℂ)‖ = ‖α * β‖ := by rw [hαβ]
      _ = ‖α‖ * ‖β‖ := norm_mul α β
      _ ≤ max 1 ‖α‖ * max 1 ‖β‖ :=
          mul_le_mul (le_max_right 1 ‖α‖) (le_max_right 1 ‖β‖) (norm_nonneg β) (by positivity)
      _ ≤ 1 + 1/(52 * (2:ℝ) * Real.log 12) := hM'
  have hs_cases : P.coeff 0 = 1 ∨ P.coeff 0 = -1 := by
    have h1 : |(((P.coeff 0 : ℤ)) : ℝ)| < 2 := by
      rw [Complex.norm_intCast] at hs_le
      linarith
    have h2 : (-2 : ℝ) < (((P.coeff 0 : ℤ)) : ℝ) := (abs_lt.mp h1).1
    have h3 : (((P.coeff 0 : ℤ)) : ℝ) < 2 := (abs_lt.mp h1).2
    have h2' : (-2 : ℤ) < P.coeff 0 := by exact_mod_cast h2
    have h3' : P.coeff 0 < 2 := by exact_mod_cast h3
    omega
  -- ## the discriminant of the two roots is bounded by the Mahler measure bound
  have hdiff : (α - β)^2 = ((P.coeff 1 : ℤ) : ℂ)^2 - 4 * ((P.coeff 0 : ℤ) : ℂ) := by
    have h4 : (α - β)^2 = (α + β)^2 - 4 * (α * β) := by ring
    rw [h4, hsum, hαβ]; ring
  have hkey : ¬ (5 ≤ (P.coeff 1)^2 - 4 * (P.coeff 0)) := by
    intro h5
    have hnorm : ‖α - β‖^2 = |(((P.coeff 1)^2 - 4 * (P.coeff 0) : ℤ) : ℝ)| := by
      rw [← Complex.norm_pow, hdiff]
      have hcast : ((P.coeff 1 : ℤ) : ℂ)^2 - 4 * ((P.coeff 0 : ℤ) : ℂ)
          = (((P.coeff 1)^2 - 4 * (P.coeff 0) : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_intCast]
    have hd : 5 ≤ ‖α - β‖^2 := by
      rw [hnorm]
      have h6 : (5:ℝ) ≤ (((P.coeff 1)^2 - 4 * (P.coeff 0) : ℤ) : ℝ) := by exact_mod_cast h5
      rw [abs_of_nonneg (by linarith)]; exact h6
    have hprod : α * β = 1 ∨ α * β = -1 := by
      rcases hs_cases with h | h
      · left; rw [hαβ, h]; norm_num
      · right; rw [hαβ, h]; norm_num
    exact false_of_quadratic_factor_bound α β _ hc hprod hM' hd
  -- ## conclusion
  rcases hs_cases with hs1 | hs1
  · have ht : -2 ≤ P.coeff 1 ∧ P.coeff 1 ≤ 2 := by
      have h9 : (P.coeff 1)^2 < (9:ℤ) := by
        have h4 : ¬ (5 ≤ (P.coeff 1)^2 - 4) := by rw [hs1] at hkey; simpa using hkey
        omega
      have habs : |P.coeff 1| < (3:ℤ) := by
        have h3 : |P.coeff 1|^2 < (3:ℤ)^2 := by rw [sq_abs]; norm_num; exact h9
        simpa using (sq_lt_sq.mp h3)
      have hlt := abs_lt.mp habs
      constructor <;> omega
    exact rootOfUnity_of_quadratic_small α (P.coeff 1) (P.coeff 0) (Or.inl ⟨hs1, ht.1, ht.2⟩) heval
  · have ht0 : P.coeff 1 = 0 := by
      have h4 : ¬ (5 ≤ (P.coeff 1)^2 + 4) := by rw [hs1] at hkey; simpa using hkey
      have h9 : (P.coeff 1)^2 = 0 := by
        have h11 : (P.coeff 1)^2 ≤ 0 := by omega
        exact le_antisymm h11 (sq_nonneg _)
      exact sq_eq_zero_iff.mp h9
    exact rootOfUnity_of_quadratic_small α (P.coeff 1) (P.coeff 0) (Or.inr ⟨hs1, ht0⟩) heval

end Work.BW

end

/- SOURCE: Submission.Work.BW.pow_eq_one_of_prod_roots_vanishes -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Work.BW

open Polynomial

/-- **Conclusion of the argument.** Let `P ∈ ℤ[X]` be monic irreducible of degree `> 1` and let
`α` be one of its complex roots.  If for some `k ≥ 1` the product `∏_z (z^k - 1)` over the roots
`z` of `P` vanishes, then `α^k = 1`.

Indeed `z^k = 1` for some root `z`, so `minpoly ℚ z` divides `X^k - 1`; since `P` is monic
irreducible over `ℤ` (hence over `ℚ`, by Gauss) and both `α` and `z` are roots of `P`, they have
the same minimal polynomial, so `X^k - 1` also annihilates `α`. -/
theorem pow_eq_one_of_prod_roots_vanishes (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree) {α : ℂ}
    (hα : (P.map (Int.castRingHom ℂ)).IsRoot α) {k : ℕ} (hk : 1 ≤ k)
    (h0 : ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k - 1)).prod = 0) :
    α ^ k = 1 := by
  -- `P` viewed over `ℚ`, and the bridge between being a complex root of the `ℂ`-image of `P`
  -- and being annihilated by the image of `P` in `ℚ[X]`.
  have key : ∀ x : ℂ,
      (P.map (Int.castRingHom ℂ)).IsRoot x ↔ Polynomial.aeval x (P.map (Int.castRingHom ℚ)) = 0 := by
    intro x
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    have heq : (P.map (Int.castRingHom ℂ)).eval x
        = Polynomial.aeval x (P.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      congr 1
      rw [← hcomp, Polynomial.map_map]
    rw [Polynomial.IsRoot.def, heq]
  -- The vanishing product has a zero factor: some complex root `z` of `P` satisfies `z^k = 1`.
  obtain ⟨z, hzmem, hz0⟩ :
      ∃ z ∈ (P.map (Int.castRingHom ℂ)).roots, z ^ k - 1 = 0 := by
    have hmem : (0 : ℂ) ∈ (P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k - 1) :=
      Multiset.prod_eq_zero_iff.mp h0
    obtain ⟨z, hz, hzz⟩ := Multiset.mem_map.mp hmem
    exact ⟨z, hz, hzz⟩
  have hzk : z ^ k = 1 := sub_eq_zero.mp hz0
  have hmap_ne : P.map (Int.castRingHom ℂ) ≠ 0 := (hP.map (Int.castRingHom ℂ)).ne_zero
  have hzroot : (P.map (Int.castRingHom ℂ)).IsRoot z := (Polynomial.mem_roots hmap_ne).mp hzmem
  have hzₐ : Polynomial.aeval z (P.map (Int.castRingHom ℚ)) = 0 := (key z).mp hzroot
  -- Gauss's lemma: `P` stays irreducible after extending scalars from `ℤ` to `ℚ`.
  have hcompZ : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have hirrQ : Irreducible (P.map (Int.castRingHom ℚ)) := by
    rw [← hcompZ]
    exact (hP.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
  have hmonicQ : (P.map (Int.castRingHom ℚ)).Monic := hP.map _
  -- `z` and `α` have the same minimal polynomial over `ℚ`, namely the image of `P`.
  have hmin : minpoly ℚ z = P.map (Int.castRingHom ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirrQ hzₐ hmonicQ).symm
  -- Hence `X^k - 1` is a multiple of that minimal polynomial.
  have hdvd : P.map (Int.castRingHom ℚ) ∣ (Polynomial.X ^ k - 1 : Polynomial ℚ) := by
    rw [← hmin]
    exact minpoly.dvd ℚ z (by rw [map_sub, map_pow, aeval_X, aeval_one, hzk, sub_self])
  obtain ⟨S, hS⟩ := hdvd
  -- And `α`, also a root of `P`, is thereby annihilated by `X^k - 1`.
  have hαₐ : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := (key α).mp hα
  have hzX : Polynomial.aeval α (Polynomial.X ^ k - 1 : Polynomial ℚ) = 0 := by
    rw [hS, map_mul, hαₐ, zero_mul]
  rw [map_sub, map_pow, aeval_X, aeval_one] at hzX
  exact sub_eq_zero.mp hzX

end Work.BW

end

/- SOURCE: Submission.Work.BW.pair_decomposition -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The multiset of images of `Fin.cons a f` over `Finset.univ` is the cons of `a` with the
multiset of images of `f`. -/
theorem univ_val_map_fin_cons {α : Type*} (n : ℕ) (a : α) (f : Fin n → α) :
    (Finset.univ : Finset (Fin (n+1))).val.map (Fin.cons a f)
      = a ::ₘ (Finset.univ : Finset (Fin n)).val.map f := by
  simp only [Finset.val_univ_fin, Multiset.map_coe]
  rw [List.finRange_succ, List.map_cons, ← Multiset.cons_coe, Fin.cons_zero, Multiset.cons_inj_right]
  rw [Multiset.coe_eq_coe]
  have h : (Fin.cons a f ∘ Fin.succ) = f := funext fun i => by simp [Fin.cons_succ]
  rw [List.map_map, h]

/-- **Pair decomposition of an inversion-closed multiset** (with matching multiplicities).  A
multiset of nonzero complex numbers satisfying `R.map (·⁻¹) = R` and containing no self-inverse
element is the disjoint union of `N` chosen elements `w j` (each of modulus `≤ 1`) and their
inverses. -/
theorem pair_decomposition (R : Multiset ℂ) (h0 : ∀ z ∈ R, z ≠ 0)
    (hmult : R.map (fun z => z⁻¹) = R) (hfix : ∀ z ∈ R, z⁻¹ ≠ z) :
    ∃ (N : ℕ) (w : Fin N → ℂ), (∀ j, ‖w j‖ ≤ 1) ∧ R.card = 2 * N ∧
      R = (Finset.univ : Finset (Fin N)).val.map w
            + (Finset.univ : Finset (Fin N)).val.map (fun j => (w j)⁻¹) := by
  classical
  have main : ∀ n, ∀ R : Multiset ℂ, R.card = n → (∀ z ∈ R, z ≠ 0) →
      R.map (fun z => z⁻¹) = R → (∀ z ∈ R, z⁻¹ ≠ z) →
      ∃ (N : ℕ) (w : Fin N → ℂ), (∀ j, ‖w j‖ ≤ 1) ∧ R.card = 2 * N ∧
        R = (Finset.univ : Finset (Fin N)).val.map w
              + (Finset.univ : Finset (Fin N)).val.map (fun j => (w j)⁻¹) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R hcard h0 hmult hfix
      by_cases hR : R = 0
      · rw [hR]
        exact ⟨0, Fin.elim0, by intro j; exact j.elim0, by simp, by simp⟩
      · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hR
        have hz'ne : z⁻¹ ≠ z := hfix z hz
        have hz'mem : z⁻¹ ∈ R := by
          rw [← hmult]
          exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
        set R2 : Multiset ℂ := (R.erase z).erase z⁻¹ with hR2def
        have h1 : z ::ₘ R.erase z = R := Multiset.cons_erase hz
        have hz'in : z⁻¹ ∈ R.erase z := (Multiset.mem_erase_of_ne hz'ne).mpr hz'mem
        have h2 : z⁻¹ ::ₘ R2 = R.erase z := by
          rw [hR2def]; exact Multiset.cons_erase hz'in
        have hRdecomp : z ::ₘ z⁻¹ ::ₘ R2 = R := by rw [h2]; exact h1
        have hmult2 : R2.map (fun z => z⁻¹) = R2 := by
          have key : (z ::ₘ z⁻¹ ::ₘ R2).map (fun z => z⁻¹) = (z ::ₘ z⁻¹ ::ₘ R2) := by
            rw [hRdecomp, hmult]
          rw [Multiset.map_cons, Multiset.map_cons, inv_inv, Multiset.cons_swap z⁻¹ z,
              Multiset.cons_inj_right, Multiset.cons_inj_right] at key
          exact key
        have h02 : ∀ x ∈ R2, x ≠ 0 := fun x hx =>
          h0 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
        have hfix2 : ∀ x ∈ R2, x⁻¹ ≠ x := fun x hx =>
          hfix x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
        have hcard2 : R.card = R2.card + 2 := by
          rw [← hRdecomp, Multiset.card_cons, Multiset.card_cons]
        have hlt : R2.card < n := by omega
        obtain ⟨N2, w2, hnorm2, hcardR2, hdecomp2⟩ := ih R2.card hlt R2 rfl h02 hmult2 hfix2
        set p : ℂ := if ‖z‖ ≤ 1 then z else z⁻¹ with hpdef
        have hpnorm : ‖p‖ ≤ 1 := by
          rw [hpdef]
          split_ifs with hle
          · exact hle
          · rw [norm_inv]
            exact le_of_lt (inv_lt_one_of_one_lt₀ (lt_of_not_ge hle))
        have hpz : p ::ₘ p⁻¹ ::ₘ ((Finset.univ : Finset (Fin N2)).val.map w2
              + (Finset.univ : Finset (Fin N2)).val.map (fun i => (w2 i)⁻¹))
            = z ::ₘ z⁻¹ ::ₘ ((Finset.univ : Finset (Fin N2)).val.map w2
              + (Finset.univ : Finset (Fin N2)).val.map (fun i => (w2 i)⁻¹)) := by
          rw [hpdef]
          split_ifs with hle
          · rfl
          · rw [inv_inv]
            exact Multiset.cons_swap z⁻¹ z _
        refine ⟨N2 + 1, Fin.cons p w2, ?_, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ ?_ j
          · simpa [Fin.cons_zero] using hpnorm
          · intro i; simpa [Fin.cons_succ] using hnorm2 i
        · rw [hcard2, hcardR2]; ring
        · rw [← hRdecomp, hdecomp2]
          rw [univ_val_map_fin_cons N2 p w2]
          rw [show (fun j : Fin (N2+1) => ((Fin.cons p w2 : Fin (N2+1) → ℂ) j)⁻¹)
                = (Fin.cons p⁻¹ (fun i => (w2 i)⁻¹) : Fin (N2+1) → ℂ) from by
            funext j
            refine Fin.cases ?_ ?_ j
            · simp [Fin.cons_zero]
            · intro i; simp [Fin.cons_succ]]
          rw [univ_val_map_fin_cons N2 p⁻¹ (fun i => (w2 i)⁻¹)]
          rw [Multiset.cons_add, Multiset.add_cons]
          exact hpz.symm
  exact main R.card R rfl h0 hmult hfix

end Work.BW

end

/- SOURCE: Submission.Work.BW.blanksby_montgomery -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-! ## Blanksby–Montgomery, Theorem 1

Explicit lower bound for the Mahler measure of a non-cyclotomic algebraic integer
(P. E. Blanksby, H. L. Montgomery, *Algebraic integers near the unit circle*,
Acta Arith. **18** (1971), 355–369).

## Proof architecture

Let `P ∈ ℤ[X]` be monic irreducible of degree `n = 2N > 1` with Mahler measure
`M ≤ 1 + 1/(52 n log 6n)` and let `R = (P.map ℂ).roots`.

1. `quadratic_case` disposes of `n = 2`.
2. `mahlerInversionClosed` (reciprocity below the threshold, via the power-sum argument of
   `nonreciprocal_measure_gt`) shows that `R` is closed under `z ↦ z⁻¹`; with
   `root_inv_ne_self` (no root is `±1`) and separability, `multiset_map_inv_eq_self` turns this
   into `R.map (·⁻¹) = R`.
3. `pair_decomposition` writes `R` as the `N` inverse pairs `{w_j, w_j⁻¹}` with `‖w_j‖ ≤ 1`,
   `n = 2N`, and `prod_norm_eq_inv_mahler` gives `∏_j ‖w_j‖ = M⁻¹`.
4. With `ρ' = 1 - 1/(12N)`, `K = ⌊(54/5) N log 12N⌋`, `ε_j = min ρ' (‖w_j‖^K)`:
   `bm_eps_bounds` supplies `exp(-1/A0) ≤ ε_j ≤ ρ'` and `exp(-2/A0) ≤ ∏_j ε_j`;
   `sigmaLessThanSumLog` (Blanksby–Montgomery's Lemmas 2 and 3, using the Fejér moment
   inequalities `logMoment_le`, `logMoment_sq_ge_lin`, the pigeonhole `sigma_pigeonhole` and the
   explicit numerics `mahler_numeric`) produces `1 ≤ k ≤ K` with `σ_k < ∑_j log ε_j`.
5. `bm_prod_norm_lt_one` then gives `∏_{z ∈ R} ‖z^k - 1‖ < 1`; since
   `∏_{z ∈ R} (z^k - 1)` is a rational integer (`roots_facts`), it vanishes, and
   `pow_eq_one_of_prod_roots_vanishes` concludes `α^k = 1`.
-/

/-- Separability of the `ℂ`-image of a monic irreducible integer polynomial. -/
private lemma bwLocal60_separable_map_int_roots (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree) : (P.map (Int.castRingHom ℂ)).Separable := by
  have heq : ((algebraMap ℤ ℚ : ℤ →+* ℚ)) = Int.castRingHom ℚ := by ext n; simp
  have hirrQ : Irreducible (P.map (Int.castRingHom ℚ)) := by
    have h := (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
      (R := ℤ) (K := ℚ) hP).mp hirr
    rwa [heq] at h
  have hsepQ : (P.map (Int.castRingHom ℚ)).Separable := hirrQ.separable
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
    ext n; simp
  have hmap : (P.map (Int.castRingHom ℂ))
      = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map, hcomp]
  rw [hmap]
  exact Separable.map hsepQ (f := algebraMap ℚ ℂ)

/-- Writing a nonzero complex number as `‖w‖ · exp (2π i θ)` with `θ = arg w / (2π)`. -/
private lemma bwLocal60_theta_arg (w : ℂ) (hw : w ≠ 0) :
    w = (‖w‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((w.arg / (2 * Real.pi) : ℝ) : ℂ)) := by
  have h1 : w / ((‖w‖ : ℝ) : ℂ) = Complex.exp (((w.arg : ℂ)) * Complex.I) :=
    div_norm_eq_exp_arg w hw
  have harg : ((w.arg : ℂ)) * Complex.I
      = 2 * (Real.pi : ℂ) * Complex.I * (((w.arg / (2 * Real.pi) : ℝ)) : ℂ) := by
    push_cast
    field_simp
  have hne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (norm_pos_iff.mpr hw))
  calc w = ((‖w‖ : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := by
        rw [mul_div_cancel₀ w hne]
    _ = ((‖w‖ : ℝ) : ℂ) * Complex.exp (((w.arg : ℂ)) * Complex.I) := by rw [h1]
    _ = (‖w‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((w.arg / (2 * Real.pi) : ℝ) : ℂ)) := by
        rw [harg]

/-- **Blanksby–Montgomery (Acta Arith. 18 (1971), 355–369), Theorem 1** (an explicit lower bound
for the Mahler measure of a non-cyclotomic algebraic integer).

If `P ∈ ℤ[X]` is monic, irreducible, of degree `n > 1`, and its Mahler measure is at most
`1 + 1/(52 n log 6n)`, then every complex root of `P` is a root of unity. -/
theorem blanksby_montgomery (P : Polynomial ℤ) (hP : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 < P.natDegree)
    (hM : (Polynomial.map (Int.castRingHom ℂ) P).mahlerMeasure ≤
      1 + 1 / (52 * (P.natDegree : ℝ) * Real.log (6 * (P.natDegree : ℝ))))
    {α : ℂ} (hα : (Polynomial.map (Int.castRingHom ℂ) P).IsRoot α) :
    ∃ k : ℕ, 0 < k ∧ α ^ k = 1 := by
  rcases eq_or_ne P.natDegree 2 with h2 | h2
  · -- degree `2`
    refine quadratic_case P hP hirr h2 ?_ hα
    rw [h2] at hM
    have h62 : (6 : ℝ) * ((2 : ℕ) : ℝ) = 12 := by norm_num
    rw [h62] at hM
    convert hM using 1 <;> norm_num
  · have hn3 : 3 ≤ P.natDegree := by omega
    set Q : ℂ[X] := P.map (Int.castRingHom ℂ) with hQ
    have hQne : Q ≠ 0 := (hP.map (Int.castRingHom ℂ)).ne_zero
    have hcardQ : Q.roots.card = P.natDegree := by
      have h1 : Q.roots.card = Q.natDegree :=
        (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits Q)
      rw [h1, hQ,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) P]
    have hroot_ne : ∀ z ∈ Q.roots, z ≠ 0 := by
      obtain ⟨h1, -, -, -⟩ := roots_facts P hP hirr hdeg
      intro z hz
      exact h1 z (by rwa [hQ] at hz)
    have hroot_fix : ∀ z ∈ Q.roots, z⁻¹ ≠ z := by
      intro z hz
      exact root_inv_ne_self P hP hirr hdeg ((Polynomial.mem_roots hQne).mp hz)
    have hinv : ∀ z ∈ Q.roots, z⁻¹ ∈ Q.roots := by
      intro z hz
      have hz' : (P.map (Int.castRingHom ℂ)).IsRoot z :=
        (Polynomial.mem_roots hQne).mp (by rwa [hQ] at hz)
      rw [hQ]
      exact (Polynomial.mem_roots (hP.map (Int.castRingHom ℂ)).ne_zero).mpr
        (mahlerInversionClosed P hP hirr hdeg hM hz')
    have hnodup : Q.roots.Nodup :=
      Polynomial.nodup_roots (bwLocal60_separable_map_int_roots P hP hirr hdeg)
    have hmult : Q.roots.map (fun z => z⁻¹) = Q.roots :=
      multiset_map_inv_eq_self Q.roots hroot_ne hnodup hinv
    obtain ⟨N, w, hwnorm, hcardN, hR⟩ :=
      pair_decomposition Q.roots hroot_ne hmult hroot_fix
    have hdeg2N : P.natDegree = 2 * N := by rw [← hcardQ]; exact hcardN
    have hN2 : 2 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have hwmem : ∀ j : Fin N, w j ∈ Q.roots := by
      intro j
      rw [hR]
      exact Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hw0 : ∀ j, w j ≠ 0 := fun j => hroot_ne (w j) (hwmem j)
    have hprod : (∏ j, ‖w j‖)⁻¹ = Q.mahlerMeasure := by
      rw [hQ]
      exact prod_norm_eq_inv_mahler P hP hwnorm hw0 hR
    let θ : Fin N → ℝ := fun j => (w j).arg / (2 * Real.pi)
    have hwθ : ∀ j, w j = (‖w j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ j)) := by
      intro j
      exact bwLocal60_theta_arg (w j) (hw0 j)
    let ε : Fin N → ℝ := fun j => min (rhoP N) (‖w j‖ ^ (KK N))
    obtain ⟨hεlow, hεhigh, hεprod⟩ :=
      bm_eps_bounds P hP (by rw [← hQ]; exact hM) hN2 hdeg2N w hwnorm hprod
    have hε0 : ∀ j, 0 < ε j := fun j => lt_of_lt_of_le (Real.exp_pos _) (hεlow j)
    have hε1 : ∀ j, ε j < 1 := by
      intro j
      have h1 : rhoP N < 1 := by
        rw [rhoP]
        have h2 : (0 : ℝ) < 1 / (12 * (N : ℝ)) := by
          have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          positivity
        linarith
      exact lt_of_le_of_lt (hεhigh j) h1
    obtain ⟨k, hkIcc, hσ⟩ := sigmaLessThanSumLog hN2 ε θ hε0 hε1 hεlow hεhigh hεprod
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
    have hkK : k ≤ KK N := (Finset.mem_Icc.mp hkIcc).2
    have hprodlt : ((P.map (Int.castRingHom ℂ)).roots.map (fun u => ‖u ^ k - 1‖)).prod < 1 := by
      rw [← hQ]
      exact bm_prod_norm_lt_one P hP hN1 w θ hw0 hwnorm hwθ hR hk1 hkK hσ
    -- the product `∏_{z ∈ R} (z^k - 1)` is a rational integer of modulus `< 1`, hence vanishes
    obtain ⟨m, hm⟩ := (roots_facts P hP hirr hdeg).2.2.1 k hk1
    have hnorm_le : ‖((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k - 1)).prod‖
        ≤ ((P.map (Int.castRingHom ℂ)).roots.map (fun z => ‖z ^ k - 1‖)).prod := by
      induction (P.map (Int.castRingHom ℂ)).roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    have hm0 : m = 0 := by
      have h1 : ‖(m : ℂ)‖ < 1 := by
        rw [show (m : ℂ) = ((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ k - 1)).prod
          from hm.symm]
        exact lt_of_le_of_lt hnorm_le hprodlt
      have h2 : |(m : ℝ)| < 1 := by simpa using h1
      have h3 : ((m.natAbs : ℕ) : ℝ) < 1 := by simpa [Int.cast_abs] using h2
      have h3' : m.natAbs < 1 := by exact_mod_cast h3
      exact Int.natAbs_eq_zero.mp (Nat.lt_one_iff.mp h3')
    exact ⟨k, hk1, pow_eq_one_of_prod_roots_vanishes P hP hirr hdeg hα hk1
      (by rw [hm, hm0]; simp)⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.lehmer_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker-Wüstholz drive). Route design: BW = Baker-Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# lehmer_bound - BW L5 (p. 28-29), 3-6k lines, medium risk

**Claim.** Take `β ≠ 0` and `ℓ ≠ 0` with `exp ℓ = φβ`. Then `1 < c'·max(h(β), |ℓ|)` with
`c' = 60 d log(6d)`. Since `h'` is BW's modified height, this is equivalent to `h'(β) < c' h̄(β)`.

**Proof (BW).** Split into three cases.
* **`β` not an algebraic integer.** The leading coefficient is `≥ 2`, so `h(β) ≥ log 2`.
* **`β` a root of unity of order `k`.** Every logarithm of `φβ` has `|ℓ| ≥ 2π/k`, including
  `ℓ ∈ 2πiℤ` when `β = 1`, and `φ(k) ≤ d`.
  * The elementary bound `φ(k) ≥ k/(log₂k + 1)` suffices: `∏_{p|k}(1-1/p) ≥ 1/(ω+1)` and
    `ω ≤ log₂ k`.
* **`β` an algebraic integer, not a root of unity, of degree `δ ≤ d`.**
  * Then `h(β) = (d/δ) log M(β) ≥ log M(β)`.
  * Blanksby-Montgomery gives `M > 1 + 1/(52δ log 6δ)`.

**Only this much is needed downstream.** `kummer_reduction` takes the constant `c'` as a
hypothesis, and `bw_independent` then needs `log(c'^n n!) < n·X(n,d)`. That holds with large
room for **any** `c' ≤ 10⁸·d·log(6d)`. So instead of Blanksby-Montgomery (Fourier analysis),
use an elementary Dobrowolski-type bound: Dobrowolski 1979, or the Cantor-Straus
confluent-Vandermonde proof, or Voutier's explicit version. A bound of the form
`log M(β) ≥ 1/(K δ log 6δ)` with `K ≤ 10⁸` suffices. If you change the constant, restate this
lemma with it.

**Assets.**
* Mathlib `MahlerMeasure` (in `NumberTheory/MahlerMeasure.lean`):
  `pow_eq_one_of_mahlerMeasure_eq_one` (Kronecker).
* `NumberField.Embeddings` also has Kronecker.
* A bridge `logHeight₁ β = (d/δ) log M(minpoly)` is needed and is not in Mathlib.

**Do not** use a `1/δ²`-quality bound: it fails for `d ≳ 10¹⁰` (see DESIGN §5).
-/

/-
This file proves `Work.BW.lehmer_bound` from three auxiliary statements proved in sibling nodes:
* `Work.BW.blanksby_montgomery` (Blanksby-Montgomery, Acta Arith. 18 (1971), Theorem 1);
* `Work.BW.mahlerMeasure_minpoly_le_logHeight1` (the Mahler-measure/height bridge);
* `Work.BW.isPrimitiveRoot_order_lt` (the order of a root of unity vs. the degree).
All three are imported (and proved).  The file itself reduces `Work.BW.lehmer_bound` to them by a
three-way case split on `β` (root of unity / algebraic integer / not an algebraic integer).
-/

namespace Work.BW

open NumberField

/-! ## Auxiliary lemmas: the archimedean part of the height -/

/-- The archimedean part of the relative height is the sum over the complex embeddings:
`∑_{v | ∞} mult_v · log⁺(v x) = ∑_{φ : K →+* ℂ} log⁺ ‖φ x‖`. -/
theorem sum_posLog_embeddings_eq {K : Type*} [Field K] [NumberField K] (x : K) :
    ∑ φ : K →+* ℂ, Real.posLog ‖φ x‖ =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : K →+* ℂ => InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∀ φ ∈ (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w),
      Real.posLog ‖φ x‖ = Real.posLog (w x) := by
    intro φ hφ
    rw [Finset.mem_filter] at hφ
    rw [← hφ.2]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, InfinitePlace.card_filter_mk_eq w, nsmul_eq_mul]

/-- The sum of `log⁺ ‖φ x‖` over the complex embeddings is at most the relative height. -/
theorem sum_posLog_embeddings_le_logHeight1 {K : Type*} [Field K] [NumberField K] (x : K) :
    ∑ φ : K →+* ℂ, Real.posLog ‖φ x‖ ≤ Height.logHeight₁ x := by
  rw [sum_posLog_embeddings_eq x, NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => Real.posLog_nonneg)

/-- The number of complex embeddings of a number field is its degree. -/
theorem card_embeddings (K : Type*) [Field K] [NumberField K] :
    Fintype.card (K →+* ℂ) = Module.finrank ℚ K :=
  NumberField.Embeddings.card K ℂ

/-- A rational integer `m` of modulus at least `2`, viewed in a number field of degree `d`,
has relative height at least `log 2`. -/
theorem log_two_le_logHeight1_intCast {K : Type*} [Field K] [NumberField K] (m : ℤ)
    (hm : 2 ≤ |m|) : Real.log 2 ≤ Height.logHeight₁ (m : K) := by
  classical
  have h1 := sum_posLog_embeddings_le_logHeight1 (K := K) (m : K)
  have h2 : ∀ φ : K →+* ℂ, Real.posLog ‖φ (m : K)‖ = Real.posLog |(m : ℝ)| := by
    intro φ
    rw [map_intCast, Complex.norm_intCast]
  rw [Finset.sum_congr rfl fun φ _ => h2 φ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_embeddings] at h1
  have hm' : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
  have hpos : Real.posLog |(m : ℝ)| = Real.log |(m : ℝ)| :=
    Real.posLog_eq_log (by simpa using (le_trans (by norm_num : (1:ℝ) ≤ 2) hm'))
  rw [hpos] at h1
  have hlog2 : Real.log 2 ≤ Real.log |(m : ℝ)| := Real.log_le_log (by norm_num) hm'
  have hd : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  nlinarith [h1, hlog2, hd, Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

/-- `1 ≤ [K : ℚ]` as a real number. -/
theorem one_le_finrank {K : Type*} [Field K] [NumberField K] :
    (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos (R := ℚ) (M := K))

/-- `log x ≥ 1 - 1/x` for `x > 0`. -/
theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

/-! ## The minimal polynomial of an algebraic integer has degree at most `[K : ℚ]` -/

theorem natDegree_minpoly_int_le_finrank {K : Type*} [Field K] [NumberField K] (β : K)
    (hint : IsIntegral ℤ β) :
    (minpoly ℤ β).natDegree ≤ Module.finrank ℚ K := by
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (S := K) ℚ hint
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int (minpoly ℤ β), ← h]
  exact minpoly.natDegree_le β

/-! ## The case `β` not an algebraic integer -/

/-- If `β` is not an algebraic integer then its relative height is at least `log 2`. -/
theorem log_two_le_logHeight1_of_not_isIntegral {K : Type*} [Field K] [NumberField K] (β : K)
    (hint : ¬ IsIntegral ℤ β) : Real.log 2 ≤ Height.logHeight₁ β := by
  obtain ⟨n, hn0, hnle, hnint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hint (by simpa using hnint)
  have hn2 : 2 ≤ n := by omega
  have h : Height.logHeight₁ β = Real.log (Height.mulHeight₁ β) := rfl
  rw [h]
  exact Real.log_le_log (by norm_num)
    (le_trans (by exact_mod_cast hn2 : (2:ℝ) ≤ (n:ℝ)) hnle)

/-! ## The case `β` is a root of unity -/

/-- If `β` is a primitive `n`-th root of unity then every logarithm of `φ β` has modulus
at least `2π/n`. -/
theorem two_pi_div_le_norm_of_isPrimitiveRoot {K : Type*} [Field K] (φ : K →+* ℂ) (β : K)
    (ℓ : ℂ) (hℓ : Complex.exp ℓ = φ β) (hℓ0 : ℓ ≠ 0) (n : ℕ) (hn : 0 < n)
    (hprim : IsPrimitiveRoot β n) : (2 * Real.pi : ℝ) / n ≤ ‖ℓ‖ := by
  have hpoweq : (φ β) ^ n = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  have hexp : Complex.exp (ℓ * (n : ℂ)) = 1 := by
    rw [mul_comm ℓ (n : ℂ), Complex.exp_nat_mul, hℓ, hpoweq]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at hm
    rcases mul_eq_zero.mp hm with h | h
    · exact hℓ0 h
    · exact hnne h
  have hnrm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  have hnorm : ‖ℓ‖ * (n : ℝ) = |(m : ℝ)| * (2 * Real.pi) := by
    have h1 : ‖ℓ * (n : ℂ)‖ = ‖(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ := by rw [hm]
    rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_intCast] at h1
    rw [hnrm] at h1
    exact h1
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have hpos : (0:ℝ) < |(m : ℝ)| := by rw [abs_pos]; exact_mod_cast hm0
    exact_mod_cast hpos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  nlinarith [Real.pi_pos]

/-! ## Algebraic integers that are not roots of unity (Blanksby–Montgomery) -/

/-- For `β ≠ 0` an algebraic integer that is not a root of unity,
`1 < 60 d log(6d) · logHeight₁ β`, `d = [K : ℚ]`. -/
theorem one_lt_sixty_mul_logHeight1_of_not_rootOfUnity {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (β : K) (hβ : β ≠ 0) (hint : IsIntegral ℤ β)
    (hnot : ∀ k : ℕ, 0 < k → β ^ k ≠ 1) :
    1 < 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ)) *
      Height.logHeight₁ β := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hddef
  set n : ℝ := ((minpoly ℤ β).natDegree : ℝ) with hndef
  rcases Nat.lt_or_ge (minpoly ℤ β).natDegree 2 with hnlt | hnge
  · -- degree `1`: `β` is a rational integer of modulus at least `2`
    have hdeg1 : (minpoly ℤ β).natDegree = 1 := by
      have h1 : (minpoly ℤ β).natDegree ≤ 1 := by omega
      have h2 : 1 ≤ (minpoly ℤ β).natDegree := by
        have h := minpoly.natDegree_pos hint
        omega
      exact le_antisymm h1 h2
    have hmonic : (minpoly ℤ β).Monic := minpoly.monic hint
    have hX : minpoly ℤ β = Polynomial.X + Polynomial.C ((minpoly ℤ β).coeff 0) :=
      hmonic.eq_X_add_C hdeg1
    have haev := minpoly.aeval ℤ β
    rw [hX] at haev
    simp only [map_add] at haev
    have hβeq : β = ((-(minpoly ℤ β).coeff 0 : ℤ) : K) := by
      simpa using eq_neg_of_add_eq_zero_left haev
    have hm0 : (-(minpoly ℤ β).coeff 0 : ℤ) ≠ 0 := by
      intro h
      exact hβ (by rw [hβeq, h, Int.cast_zero])
    have hm1 : (-(minpoly ℤ β).coeff 0 : ℤ) ≠ 1 := by
      intro h
      exact hnot 1 one_pos (by rw [hβeq, h]; norm_num)
    have hmneg1 : (-(minpoly ℤ β).coeff 0 : ℤ) ≠ -1 := by
      intro h
      exact hnot 2 (by norm_num) (by rw [hβeq, h]; norm_num)
    have hm2 : 2 ≤ |(-(minpoly ℤ β).coeff 0 : ℤ)| := by
      rcases lt_trichotomy (-(minpoly ℤ β).coeff 0 : ℤ) 0 with h | h | h
      · rw [abs_of_neg h]; omega
      · omega
      · rw [abs_of_pos h]; omega
    have h2 := log_two_le_logHeight1_intCast (K := K) (-(minpoly ℤ β).coeff 0) hm2
    rw [hβeq]
    have hd1 : (1:ℝ) ≤ d := by
      rw [hddef]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
      have h := one_sub_inv_le_log (show (0:ℝ) < 2 by norm_num)
      norm_num at h
      linarith
    have hlog6 : (5/6 : ℝ) ≤ Real.log 6 := by
      have h := one_sub_inv_le_log (show (0:ℝ) < 6 by norm_num)
      norm_num at h
      linarith
    have hlog6d : Real.log 6 ≤ Real.log (6 * d) := Real.log_le_log (by norm_num) (by nlinarith)
    have hlog6d' : (5/6 : ℝ) ≤ Real.log (6 * d) := le_trans hlog6 hlog6d
    have hH : (1/2 : ℝ) ≤ Height.logHeight₁ ((-(minpoly ℤ β).coeff 0 : ℤ) : K) := le_trans hlog2 h2
    have hprod : 60 * (1:ℝ) * (5/6) * (1/2)
        ≤ 60 * d * Real.log (6 * d) * Height.logHeight₁ ((-(minpoly ℤ β).coeff 0 : ℤ) : K) := by
      gcongr
    linarith [hprod]
  · -- degree at least `2`: Blanksby–Montgomery
    have hn2 : 2 ≤ (minpoly ℤ β).natDegree := hnge
    have hn2' : (2:ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn2
    have hnpos : 0 < n := by linarith
    have hnle : n ≤ d := by
      rw [hddef, hndef]
      exact_mod_cast natDegree_minpoly_int_le_finrank β hint
    have hd1 : (1:ℝ) ≤ d := by
      rw [hddef]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hlog6dpos : 0 < Real.log (6 * d) := Real.log_pos (by nlinarith)
    have hlog6npos : 0 < Real.log (6 * n) := Real.log_pos (by nlinarith)
    have hlogle : Real.log (6 * n) ≤ Real.log (6 * d) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    set x : ℝ := 1 / (52 * n * Real.log (6 * n)) with hxdef
    have hxpos : 0 < x := by rw [hxdef]; positivity
    -- the root condition for `φ β`
    have hroot : (Polynomial.map (Int.castRingHom ℂ) (minpoly ℤ β)).IsRoot (φ β) := by
      have hae : (Polynomial.aeval β) (minpoly ℤ β) = 0 := minpoly.aeval ℤ β
      have hroot1 : (Polynomial.map (algebraMap ℤ K) (minpoly ℤ β)).IsRoot β := by
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
        rw [← Polynomial.aeval_def]
        exact hae
      have hroot2 : (Polynomial.map φ (Polynomial.map (algebraMap ℤ K) (minpoly ℤ β))).IsRoot (φ β) :=
        hroot1.map (f := φ)
      rwa [Polynomial.map_map, show φ.comp (algebraMap ℤ K) = Int.castRingHom ℂ from
        RingHom.ext fun z => by simp] at hroot2
    -- Blanksby–Montgomery: `M > 1 + 1/(52 n log 6n)`
    have hBM : 1 + x < ((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure := by
      by_contra hcon
      rw [not_lt] at hcon
      have hcond : (Polynomial.map (Int.castRingHom ℂ) (minpoly ℤ β)).mahlerMeasure ≤
          1 + 1 / (52 * ((minpoly ℤ β).natDegree : ℝ) *
            Real.log (6 * ((minpoly ℤ β).natDegree : ℝ))) := by
        simpa [hxdef, hndef] using hcon
      obtain ⟨k, hk, hαk⟩ := blanksby_montgomery (minpoly ℤ β) (minpoly.monic hint)
        (minpoly.irreducible hint) hn2 hcond hroot
      exact hnot k hk (φ.injective (by rw [map_pow, hαk, map_one]))
    -- the height bridge
    have hbridge := mahlerMeasure_minpoly_le_logHeight1 β hint
    have hlogh : x * (1 - x) ≤ Height.logHeight₁ β := by
      have hlt : Real.log (1 + x) <
          Real.log ((minpoly ℤ β).map (Int.castRingHom ℂ)).mahlerMeasure :=
        Real.log_lt_log (by linarith) hBM
      have hlogx : x * (1 - x) ≤ Real.log (1 + x) := by
        have hx1' : 0 < 1 + x := by linarith
        have hlog : x / (1 + x) ≤ Real.log (1 + x) := by
          have h := Real.log_le_sub_one_of_pos (show 0 < (1 + x)⁻¹ by positivity)
          rw [Real.log_inv] at h
          have h2 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
            field_simp
            ring
          linarith
        have h2 : x * (1 - x) ≤ x / (1 + x) := by
          rw [le_div_iff₀ hx1']
          nlinarith [sq_nonneg x, mul_nonneg hxpos.le hxpos.le,
            mul_nonneg (mul_nonneg hxpos.le hxpos.le) hxpos.le]
        linarith
      linarith
    -- numerical comparison
    have hlog12 : (11/12 : ℝ) ≤ Real.log 12 := by
      have h := one_sub_inv_le_log (show (0:ℝ) < 12 by norm_num)
      norm_num at h
      linarith
    have hx95 : x ≤ 1 / 95 := by
      rw [hxdef]
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 95)
      have hlog : (11/12 : ℝ) ≤ Real.log (6 * n) :=
        le_trans hlog12 (Real.log_le_log (by norm_num) (by nlinarith))
      have hml : (2:ℝ) * (11/12) ≤ n * Real.log (6 * n) :=
        mul_le_mul hn2' hlog (by norm_num) (by linarith)
      nlinarith
    have hA1 : 1 ≤ (d / n) * (Real.log (6 * d) / Real.log (6 * n)) := by
      have h1 : 1 ≤ d / n := (one_le_div hnpos).mpr hnle
      have h2 : 1 ≤ Real.log (6 * d) / Real.log (6 * n) := (one_le_div hlog6npos).mpr hlogle
      have h3 := mul_le_mul h1 h2 zero_le_one (by positivity : (0:ℝ) ≤ d / n)
      linarith
    have hAx : 60 * d * Real.log (6 * d) * (x * (1 - x))
        = (60/52) * ((d / n) * (Real.log (6 * d) / Real.log (6 * n))) * (1 - x) := by
      rw [hxdef]
      field_simp
    have hkey : 1 < 60 * d * Real.log (6 * d) * (x * (1 - x)) := by
      rw [hAx]
      nlinarith [hA1, hx95, hxpos]
    have hfin : 60 * d * Real.log (6 * d) * (x * (1 - x))
        ≤ 60 * d * Real.log (6 * d) * Height.logHeight₁ β :=
      mul_le_mul_of_nonneg_left hlogh (by positivity)
    exact lt_of_lt_of_le hkey hfin

/-! ## Roots of unity -/

/-- If `β ≠ 0` is a root of unity then `1 < 60 d log(6d) · max (h β) ‖ℓ‖` for every logarithm
`ℓ ≠ 0` of `φ β`. -/
theorem one_lt_sixty_mul_of_rootOfUnity {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (β : K) (ℓ : ℂ) (hℓ : Complex.exp ℓ = φ β) (hℓ0 : ℓ ≠ 0)
    (hru : ∃ k : ℕ, 0 < k ∧ β ^ k = 1) :
    1 < 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ)) *
      max (Height.logHeight₁ β) ‖ℓ‖ := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hddef
  obtain ⟨k, hk, hβk⟩ := hru
  have hk0 : 0 < orderOf β := by
    have hdvd : orderOf β ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hβk
    rcases Nat.eq_zero_or_pos (orderOf β) with h | h
    · rw [h] at hdvd
      have : k = 0 := Nat.eq_zero_of_zero_dvd hdvd
      omega
    · exact h
  have hprim : IsPrimitiveRoot β (orderOf β) := IsPrimitiveRoot.orderOf β
  have hℓb := two_pi_div_le_norm_of_isPrimitiveRoot φ β ℓ hℓ hℓ0 (orderOf β) hk0 hprim
  have hkb := isPrimitiveRoot_order_lt β (orderOf β) hk0 hprim
  have hkb' : ((orderOf β : ℕ) : ℝ) < 120 * Real.pi * d * Real.log (6 * d) := by
    rw [hddef] at *
    exact hkb
  have hdpos : 0 < d := by
    rw [hddef]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlogpos : 0 < Real.log (6 * d) := by
    apply Real.log_pos
    rw [hddef]
    have := one_le_finrank (K := K)
    linarith
  have hcpos : 0 < 60 * d * Real.log (6 * d) := by positivity
  have hk0' : (0:ℝ) < (orderOf β : ℕ) := by exact_mod_cast hk0
  have h2 : 1 / (60 * d * Real.log (6 * d)) < 2 * Real.pi / (orderOf β : ℕ) := by
    rw [div_lt_div_iff₀ hcpos hk0']
    nlinarith [hkb', Real.pi_pos]
  have h1 : (1:ℝ) = 60 * d * Real.log (6 * d) * (1 / (60 * d * Real.log (6 * d))) := by
    rw [mul_one_div, div_self (ne_of_gt hcpos)]
  calc 1 = 60 * d * Real.log (6 * d) * (1 / (60 * d * Real.log (6 * d))) := h1
    _ < 60 * d * Real.log (6 * d) * (2 * Real.pi / (orderOf β : ℕ)) :=
        mul_lt_mul_of_pos_left h2 hcpos
    _ ≤ 60 * d * Real.log (6 * d) * ‖ℓ‖ := mul_le_mul_of_nonneg_left hℓb hcpos.le
    _ ≤ 60 * d * Real.log (6 * d) * max (Height.logHeight₁ β) ‖ℓ‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hcpos.le

/-- BW L5 in the form used: if `ℓ ≠ 0` is a logarithm of `φ β` then
`1 < c' · max(h(β), |ℓ|)` with `c' = 60 d log(6d)` (Blanksby–Montgomery; roots of unity by
`|ℓ| ≥ 2π/k`). Equivalent to `h'(β) < c' h̄(β)`. -/
theorem lehmer_bound {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (β : K)
    (hβ : β ≠ 0) (ℓ : ℂ) (hℓ : Complex.exp ℓ = φ β) (hℓ0 : ℓ ≠ 0) :
    1 < 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * Module.finrank ℚ K) *
      max (Height.logHeight₁ β) ‖ℓ‖ := by
  have cnonneg : (0:ℝ) ≤ 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ)) := by
    refine mul_nonneg (by positivity) ?_
    apply Real.log_nonneg
    linarith [one_le_finrank (K := K)]
  by_cases hru : ∃ k : ℕ, 0 < k ∧ β ^ k = 1
  · exact one_lt_sixty_mul_of_rootOfUnity φ β ℓ hℓ hℓ0 hru
  · simp only [not_exists, not_and] at hru
    by_cases hint : IsIntegral ℤ β
    · have h := one_lt_sixty_mul_logHeight1_of_not_rootOfUnity φ β hβ hint hru
      have hmax : Height.logHeight₁ β ≤ max (Height.logHeight₁ β) ‖ℓ‖ := le_max_left _ _
      have := mul_le_mul_of_nonneg_left hmax cnonneg
      linarith
    · have h2 := log_two_le_logHeight1_of_not_isIntegral β hint
      have hd1 : (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
      have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
        have h := one_sub_inv_le_log (show (0:ℝ) < 2 by norm_num)
        norm_num at h
        linarith
      have hlog6 : (5/6 : ℝ) ≤ Real.log 6 := by
        have h := one_sub_inv_le_log (show (0:ℝ) < 6 by norm_num)
        norm_num at h
        linarith
      have hlog6d : Real.log 6 ≤ Real.log (6 * (Module.finrank ℚ K : ℝ)) :=
        Real.log_le_log (by norm_num) (by nlinarith)
      have hmax : Real.log 2 ≤ max (Height.logHeight₁ β) ‖ℓ‖ := le_trans h2 (le_max_left _ _)
      have hkey : 1 < 60 * (Module.finrank ℚ K : ℝ) * Real.log (6 * (Module.finrank ℚ K : ℝ))
          * Real.log 2 := by
        nlinarith [hd1, hlog6, hlog6d, hlog2]
      have := mul_le_mul_of_nonneg_left hmax cnonneg
      linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.kummer_residue -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Symmetric residue modulo a power of two: for every integer `a` there are `r, s ∈ ℤ` with
`a = r + 2^(k+1) * s` and `|r| ≤ 2^k`. -/
theorem kummer_residue (k : ℕ) (a : ℤ) :
    ∃ (r s : ℤ), a = r + 2 ^ (k + 1) * s ∧ |r| ≤ 2 ^ k := by
  -- Work with the modulus `N = 2^(k+1) = 2^k + 2^k`.
  set N : ℤ := 2 ^ (k + 1) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; positivity
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hN : N = 2 ^ k + 2 ^ k := by rw [hNdef, pow_succ]; ring
  -- Euclidean decomposition `a = m + N * q` with `0 ≤ m < N`.
  set m : ℤ := a % N with hmdef
  set q : ℤ := a / N with hqdef
  have ha : a = m + N * q := by
    rw [hmdef, hqdef]; exact (Int.emod_add_mul_ediv a N).symm
  have hm0 : 0 ≤ m := by rw [hmdef]; exact Int.emod_nonneg a hNne
  have hmlt : m < N := by rw [hmdef]; exact Int.emod_lt_of_pos a hNpos
  by_cases hle : m ≤ 2 ^ k
  · -- Already in the symmetric range.
    refine ⟨m, q, ha, ?_⟩
    rw [abs_of_nonneg hm0]; exact hle
  · -- Shift down by the modulus into the symmetric range.
    have hgt : 2 ^ k < m := not_le.mp hle
    refine ⟨m - N, q + 1, ?_, ?_⟩
    · rw [ha]; ring
    · have hneg : m - N < 0 := by omega
      rw [abs_of_neg hneg]
      have h2 : N - m < 2 ^ k := by omega
      omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.kummer_state -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Baker–Wüstholz §9: the Kummer reduction

`Work.BW.kummer_reduction`: given `ℚ`-linearly independent principal logarithms `log (φ (α i))`
and a Lehmer-type constant `c' > 1`, there are `v : ℕ`, an integral matrix `L` invertible over
`ℚ`, `α' j ∈ K` and `σ j > 0` with `BH φ α b v (c'^n n!) n L α' σ`.

The proof follows BW §9: an induction on the level `v` produces states `(ν, m, β)` with
`exp (2^{-v} ∑_i m_ij log (φ (α i))) = φ (β_j)`; as long as the Kummer condition fails one
column can be replaced (Kummer descent), and Minkowski's second inequality combined with the
height lower bound `hLeh` bounds `v`.  At the stopping state one of two constructions gives `BH`.
-/

namespace Work.BW

open Complex

variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}

/-- BW's modified height `h'(β)`. -/
noncomputable abbrev hp (φ : K →+* ℂ) (β : K) : ℝ := BakerWustholz.modifiedHeight φ β

lemma hp_def (φ : K →+* ℂ) (β : K) :
    hp φ β = max (Height.logHeight₁ β / (Module.finrank ℚ K : ℝ))
      (max (‖Complex.log (φ β)‖ / (Module.finrank ℚ K : ℝ))
        (1 / (Module.finrank ℚ K : ℝ))) := rfl

lemma one_div_finrank_le_hp (φ : K →+* ℂ) (β : K) :
    1 / (Module.finrank ℚ K : ℝ) ≤ hp φ β := by
  rw [hp_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma hp_pos (φ : K →+* ℂ) (β : K) : 0 < hp φ β := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact lt_of_lt_of_le (div_pos one_pos hd) (one_div_finrank_le_hp φ β)

lemma logHeight_div_le_hp (φ : K →+* ℂ) (β : K) :
    Height.logHeight₁ β / (Module.finrank ℚ K : ℝ) ≤ hp φ β := by
  rw [hp_def]; exact le_max_left _ _

lemma log_div_le_hp (φ : K →+* ℂ) (β : K) :
    ‖Complex.log (φ β)‖ / (Module.finrank ℚ K : ℝ) ≤ hp φ β := by
  rw [hp_def]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- BW §9: `σ_j = max (h'(α_j)) ((j+1)/2 * h'(α_j))` (with `j` the zero-based index). -/
noncomputable def sig (φ : K →+* ℂ) (α : Fin n → K) (j : Fin n) : ℝ :=
  max (hp φ (α j)) ((((j : ℝ) + 1) / 2) * hp φ (α j))

lemma hp_le_sig (φ : K →+* ℂ) (α : Fin n → K) (j : Fin n) :
    hp φ (α j) ≤ sig φ α j := le_max_left _ _

lemma half_mul_hp_le_sig (φ : K →+* ℂ) (α : Fin n → K) (j : Fin n) :
    (((j : ℝ) + 1) / 2) * hp φ (α j) ≤ sig φ α j := le_max_right _ _

lemma sig_pos (φ : K →+* ℂ) (α : Fin n → K) (j : Fin n) : 0 < sig φ α j :=
  lt_of_lt_of_le (hp_pos φ (α j)) (hp_le_sig φ α j)

/-- State of the BW §9 induction at level `s.v`. -/
structure KSt (K : Type*) [Field K] (n : ℕ) where
  /-- level -/
  v : ℕ
  /-- exponents `ν_j` -/
  nu : Fin n → ℕ
  /-- integral matrix `m` -/
  m : Matrix (Fin n) (Fin n) ℤ
  /-- elements `α_j^{(ν)}` -/
  β : Fin n → K

/-- The inductive invariant of BW §9. -/
structure Inv (φ : K →+* ℂ) (α : Fin n → K) (s : KSt K n) : Prop where
  beta_ne : ∀ j, s.β j ≠ 0
  sum_nu : ∑ j, s.nu j = s.v
  tri : ∀ i j, j < i → s.m i j = 0
  diag : ∀ j, s.m j j = (2 : ℤ) ^ (s.v - s.nu j)
  exp_eq : ∀ j, Complex.exp (((2 : ℂ) ^ s.v)⁻¹ *
      ∑ i, (s.m i j : ℂ) * Complex.log (φ (α i))) = φ (s.β j)
  colsum : ∀ j, ∑ i, |(s.m i j : ℝ)| * hp φ (α i) ≤ (2 : ℝ) ^ s.v * sig φ α j

lemma Inv.nu_le {φ : K →+* ℂ} {α : Fin n → K} {s : KSt K n}
    (h : Inv φ α s) (j : Fin n) : s.nu j ≤ s.v := by
  have hsum := h.sum_nu
  calc s.nu j ≤ ∑ j, s.nu j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = s.v := hsum

/-- The initial state: `α_j^{(0)} = α_j`, `m = 1`, `v = ν = 0`. -/
def S0 (α : Fin n → K) : KSt K n :=
  ⟨0, fun _ => 0, fun i j => if i = j then 1 else 0, α⟩

lemma S0_m (α : Fin n → K) (i j : Fin n) :
    (S0 α).m i j = if i = j then 1 else 0 := rfl

lemma S0_v (α : Fin n → K) : (S0 α).v = 0 := rfl

lemma S0_beta (α : Fin n → K) : (S0 α).β = α := rfl

lemma S0_nu (α : Fin n → K) : (S0 α).nu = fun _ => 0 := rfl

lemma inv_S0 (φ : K →+* ℂ) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) : Inv φ α (S0 α) := by
  have hnm : ∀ (j : Fin n), ((S0 α).m j j) = 1 := by
    intro j; rw [S0_m]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [S0_beta]; exact hα j
  · simp [S0]
  · intro i j hij
    rw [S0_m]
    simp only [if_neg (ne_of_gt hij)]
  · intro j
    have hd : (S0 α).v - (S0 α).nu j = 0 := by simp [S0]
    rw [hd, hnm j]; norm_num
  · intro j
    have hsum : (∑ i, ((S0 α).m i j : ℂ) * Complex.log (φ (α i)))
        = Complex.log (φ (α j)) := by
      rw [Finset.sum_eq_single j]
      · rw [S0_m]; simp
      · intro i _ hij; rw [S0_m]; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [S0_v, hsum]
    simp only [pow_zero, inv_one, one_mul]
    rw [S0_beta]
    exact Complex.exp_log (by simpa using hα j)
  · intro j
    have hsum : (∑ i, |((S0 α).m i j : ℝ)| * hp φ (α i)) = hp φ (α j) := by
      rw [Finset.sum_eq_single j]
      · rw [S0_m]; simp
      · intro i _ hij; rw [S0_m]; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [S0_v, hsum]
    simpa using hp_le_sig φ α j

open scoped Classical

/-- The number of `i : Fin n` with `i ≤ k` is `k + 1`. -/
lemma card_filter_le {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≤ k)).card = (k : ℕ) + 1 := by
  rw [← Finset.card_range ((k : ℕ) + 1)]
  refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (by exact_mod_cast hi)
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    simp only [Finset.mem_range] at hm
    have hmk : m ≤ (k : ℕ) := Nat.lt_succ_iff.mp hm
    have hmn : m < n := lt_of_le_of_lt hmk k.isLt
    refine ⟨⟨m, hmn⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact_mod_cast hmk

/-- One Kummer descent step: from a state satisfying `Inv` in which the Kummer condition fails,
produce a state at level `v+1` again satisfying `Inv`. -/
theorem step_exists (φ : K →+* ℂ) (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (hsort : ∀ i j : Fin n, i ≤ j → hp φ (α i) ≤ hp φ (α j))
    (s : KSt K n) (hs : Inv φ α s) (hK : ¬ KummerCond s.β) :
    ∃ s' : KSt K n, Inv φ α s' ∧ s'.v = s.v + 1 := by
  classical
  -- Kummer-failing data
  obtain ⟨e, γ, he, hγ⟩ : ∃ (e : Fin n → Fin 2) (γ : K),
      e ≠ 0 ∧ γ ^ 2 = ∏ i, (s.β i) ^ ((e i : ℕ)) := by
    by_contra hcon
    push_neg at hcon
    refine hK fun e he hsq => ?_
    obtain ⟨γ, hγ⟩ := hsq
    exact hcon e γ he (by rw [pow_two]; exact hγ.symm)
  -- the largest index with `e k ≠ 0`
  obtain ⟨k, hkmem, hkle⟩ : ∃ k : Fin n, e k ≠ 0 ∧ ∀ i, e i ≠ 0 → i ≤ k := by
    set S := Finset.univ.filter (fun i : Fin n => e i ≠ 0) with hSdef
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      refine he (funext fun i => ?_)
      have : i ∉ S := by rw [hemp]; simp
      simpa [hSdef] using this
    refine ⟨S.max' hSne, ?_, ?_⟩
    · simpa [hSdef] using Finset.max'_mem S hSne
    · intro i hi
      exact Finset.le_max' S i (by simp [hSdef, hi])
  have hek1 : e k = 1 := by
    have h2 : (e k : ℕ) ≠ 0 := fun h => hkmem (by ext; simpa using h)
    have h3 : (e k : ℕ) = 1 := by have := (e k).isLt; omega
    exact Fin.ext h3
  have hek : (e k : ℤ) = 1 := by rw [hek1]; rfl
  have hkgt : ∀ i, k < i → e i = 0 := by
    intro i hi
    by_contra hne
    exact absurd (hkle i hne) (not_le.mpr hi)
  -- the integer vector `A`
  set A : Fin n → ℤ := fun a => ∑ i, (e i : ℤ) * s.m a i with hAdef
  have hA_zero : ∀ a, k < a → A a = 0 := by
    intro a ha
    simp only [hAdef]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hik : i ≤ k
    · have h1 : s.m a i = 0 := hs.tri a i (lt_of_le_of_lt hik ha)
      simp [h1]
    · have h1 : e i = 0 := hkgt i (not_le.mp hik)
      simp [h1]
  have hA_k : A k = s.m k k := by
    simp only [hAdef]
    have h1 : (∑ i, (e i : ℤ) * s.m k i) = (e k : ℤ) * s.m k k := by
      rw [Finset.sum_eq_single k]
      · intro i _ hik
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · have h2 : s.m k i = 0 := hs.tri k i hlt
          simp [h2]
        · have h2 : e i = 0 := hkgt i hgt
          simp [h2]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h1, hek, one_mul]
  -- residues of `A` mod `2^(v+1)`, with the `k`-th coordinate left equal to `A k`
  choose r r' hr using fun a => kummer_residue s.v (A a)
  have hr' : ∀ a, A a = r a + 2 ^ (s.v + 1) * r' a ∧ |r a| ≤ 2 ^ s.v := hr
  set t : Fin n → ℤ := fun a => if a = k then 0 else r' a with htdef
  set m' : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if j = k then (if i = k then A k else r i) else 2 * s.m i j with hm'def
  have ht_spec : ∀ a, 2 ^ (s.v + 1) * t a = A a - m' a k := by
    intro a
    by_cases hak : a = k
    · subst hak
      simp [htdef, hm'def, hA_k]
    · have hm : m' a k = r a := by simp [hm'def, hak]
      have ht : t a = r' a := by simp [htdef, hak]
      rw [hm, ht]
      have := (hr' a).1
      linarith
  have hr_zero : ∀ a, k < a → m' a k = 0 := by
    intro a ha
    have hAc : A a = 0 := hA_zero a ha
    have hm : m' a k = r a := by
      simp only [hm'def, if_true, if_neg (ne_of_gt ha)]
    rw [hm]
    have h1 := (hr' a).1
    have h2 : |r a| ≤ 2 ^ s.v := (hr' a).2
    have h3 : r a = -(2 : ℤ) ^ (s.v + 1) * r' a := by linarith
    have hr'a : r' a = 0 := by
      by_contra hne
      have h4 : (1 : ℤ) ≤ |r' a| := by have := abs_pos.mpr hne; omega
      have h5 : (2 : ℤ) ^ (s.v + 1) ≤ |r a| := by
        rw [h3, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℤ) ≤ (2:ℤ) ^ (s.v+1))]
        exact le_mul_of_one_le_right (by positivity) h4
      have h6 : (2 : ℤ) ^ s.v < (2 : ℤ) ^ (s.v + 1) := by
        rw [pow_succ]
        have hp := pow_pos (by norm_num : (0:ℤ) < 2) s.v
        nlinarith
      omega
    rw [h3, hr'a]; ring

  -- the log vectors and the square-root element
  set L : Fin n → ℂ := fun a => Complex.log (φ (α a)) with hLdef
  set lam : Fin n → ℂ := fun i => ((2:ℂ)^s.v)⁻¹ * ∑ a, (s.m a i : ℂ) * L a with hlamdef
  set w : ℂ := Complex.exp (((2:ℂ)^(s.v+1))⁻¹ * ∑ a, (A a : ℂ) * L a) with hwdef
  have hAeq : ∑ a, (A a : ℂ) * L a = (2:ℂ)^s.v * ∑ i, ((e i : ℕ) : ℂ) * lam i := by
    calc ∑ a, (A a : ℂ) * L a
        = ∑ a, (∑ i, (((e i : ℤ) : ℂ)) * (s.m a i : ℂ)) * L a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hAdef]; push_cast; rfl
      _ = ∑ i, ((e i : ℕ) : ℂ) * ∑ a, (s.m a i : ℂ) * L a := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          push_cast
          ring
      _ = (2:ℂ)^s.v * ∑ i, ((e i : ℕ) : ℂ) * lam i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hlamdef]
          have hne : ((2:ℂ)^s.v) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp
  have hw2 : w ^ 2 = (φ γ) ^ 2 := by
    have h1 : w ^ 2 = Complex.exp (∑ i, ((e i : ℕ) : ℂ) * lam i) := by
      rw [hwdef, pow_two, ← Complex.exp_add]
      congr 1
      rw [hAeq]
      have hne : ((2:ℂ)^(s.v+1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    rw [h1, Complex.exp_sum]
    have h2 : ∏ i, Complex.exp (((e i : ℕ) : ℂ) * lam i)
        = φ (∏ i, (s.β i) ^ (e i : ℕ)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_nat_mul, map_pow]
      congr 1
      exact hs.exp_eq i
    rw [h2, ← hγ, map_pow]
  have hww : w * w = φ γ * φ γ := by rw [← pow_two, ← pow_two]; exact hw2
  obtain ⟨γ'', hwγ'', hγ''sq⟩ : ∃ γ'' : K, w = φ γ'' ∧ γ'' ^ 2 = ∏ i, (s.β i) ^ ((e i : ℕ)) := by
    rcases mul_self_eq_mul_self_iff.mp hww with h | h
    · exact ⟨γ, h, hγ⟩
    · exact ⟨-γ, by rw [h, map_neg], by rw [neg_sq]; exact hγ⟩
  have hγ''ne : γ'' ≠ 0 := by
    intro h0
    have h2 := hγ''sq
    rw [h0] at h2
    have h3 : (∏ i, (s.β i) ^ ((e i : ℕ))) = 0 := by rw [← h2]; ring
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hs.beta_ne i)) h3
  -- the `k`-th column
  have ht_spec' : ∀ a, ((m' a k : ℤ) : ℂ) = (A a : ℂ) - (2:ℂ)^(s.v+1) * (t a : ℂ) := by
    intro a
    have h := ht_spec a
    have h5 : (((2:ℤ)^(s.v+1) * t a : ℤ) : ℂ) = ((A a : ℤ) : ℂ) - ((m' a k : ℤ) : ℂ) := by
      rw [h, Int.cast_sub]
    have h7 : ((A a : ℤ) : ℂ) - ((m' a k : ℤ) : ℂ) = ((2:ℤ)^(s.v+1) : ℂ) * (t a : ℂ) := by
      rw [← h5]
      push_cast
      ring
    have h6 : ((m' a k : ℤ) : ℂ) = ((A a : ℤ) : ℂ) - ((2:ℤ)^(s.v+1) : ℂ) * (t a : ℂ) := by
      rw [← h7]
      ring
    rw [h6]
    push_cast
    ring
  have hkcol : Complex.exp (((2:ℂ)^(s.v+1))⁻¹ * ∑ a, (m' a k : ℂ) * L a)
      = φ (γ'' * ∏ a, (α a) ^ (-(t a))) := by
    have hsplit : ∑ a, (m' a k : ℂ) * L a
        = ∑ a, (A a : ℂ) * L a - (2:ℂ)^(s.v+1) * ∑ a, (t a : ℂ) * L a := by
      rw [show (∑ a, (A a : ℂ) * L a - (2:ℂ)^(s.v+1) * ∑ a, (t a : ℂ) * L a)
          = ∑ a, ((A a : ℂ) * L a - (2:ℂ)^(s.v+1) * ((t a : ℂ) * L a)) by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ht_spec' a]; ring
    have hexp1 : Complex.exp (((2:ℂ)^(s.v+1))⁻¹ * (∑ a, (A a : ℂ) * L a
        - (2:ℂ)^(s.v+1) * ∑ a, (t a : ℂ) * L a))
        = w * Complex.exp (-(∑ a, (t a : ℂ) * L a)) := by
      rw [hwdef, ← Complex.exp_add]
      congr 1
      have hne : ((2:ℂ)^(s.v+1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    have hexp2 : Complex.exp (-(∑ a, (t a : ℂ) * L a)) = φ (∏ a, (α a) ^ (-(t a))) := by
      rw [← Finset.sum_neg_distrib, Complex.exp_sum, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_zpow₀]
      have h1 : -((t a : ℂ) * L a) = ((-(t a) : ℤ) : ℂ) * L a := by push_cast; ring
      rw [h1, Complex.exp_int_mul]
      congr 1
      rw [hLdef]
      exact Complex.exp_log (by rw [← map_zero φ]; exact φ.injective.ne (hα a))
    rw [hsplit, hexp1, hexp2, hwγ'', ← map_mul]
  -- assemble
  set β' : Fin n → K := fun j => if j = k then γ'' * ∏ a, (α a) ^ (-(t a)) else s.β j with hβ'def
  set nu' : Fin n → ℕ := fun j => if j = k then s.nu k + 1 else s.nu j with hnu'def
  refine ⟨⟨s.v + 1, nu', m', β'⟩, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    show β' j ≠ 0
    rw [hβ'def]
    by_cases hjk : j = k
    · simp only [hjk, if_true]
      exact mul_ne_zero hγ''ne (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hα a))
    · simp only [hjk, if_false]
      exact hs.beta_ne j
  · show ∑ j, nu' j = s.v + 1
    rw [hnu'def]
    have h1 : ∀ j : Fin n, (if j = k then s.nu k + 1 else s.nu j)
        = s.nu j + (if j = k then 1 else 0) := by
      intro j; by_cases h : j = k <;> simp [h]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]
    have h2 : (∑ j, if j = k then (1:ℕ) else 0) = 1 := by
      rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (1:ℕ))]; simp
    rw [h2, hs.sum_nu]
  · intro i j hij
    show m' i j = 0
    by_cases hjk : j = k
    · have hki : k < i := by rwa [hjk] at hij
      rw [hjk]
      exact hr_zero i hki
    · rw [hm'def]
      simp only [if_neg hjk]
      rw [hs.tri i j hij, mul_zero]
  · intro j
    show m' j j = (2:ℤ) ^ (s.v + 1 - nu' j)
    by_cases hjk : j = k
    · rw [hjk]
      have hnuk : nu' k = s.nu k + 1 := by rw [hnu'def]; simp
      have hmk : m' k k = s.m k k := by
        simp only [hm'def, if_true]
        exact hA_k
      have hexp : s.v + 1 - nu' k = s.v - s.nu k := by rw [hnuk]; omega
      rw [hmk, hs.diag k, hexp]
    · have hmj : m' j j = 2 * s.m j j := by
        simp only [hm'def, if_neg hjk]
      have hnuj : nu' j = s.nu j := by rw [hnu'def]; simp [hjk]
      have hexp : s.v + 1 - s.nu j = (s.v - s.nu j) + 1 := by have := hs.nu_le j; omega
      rw [hmj, hs.diag j, hnuj, hexp, pow_succ']
  · intro j
    show Complex.exp (((2:ℂ)^(s.v+1))⁻¹ * ∑ i, (m' i j : ℂ) * Complex.log (φ (α i))) = φ (β' j)
    by_cases hjk : j = k
    · rw [hjk]
      rw [hβ'def]; simp only [if_true]
      have hsum : ∑ i, (m' i k : ℂ) * Complex.log (φ (α i)) = ∑ a, (m' a k : ℂ) * L a := by
        simp only [hLdef]
      rw [hsum, hkcol]
    · rw [hβ'def]; simp only [hjk, if_false]
      have hsum : ∑ i, (m' i j : ℂ) * Complex.log (φ (α i))
          = 2 * (∑ i, (s.m i j : ℂ) * Complex.log (φ (α i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hm'def, if_neg hjk]
        push_cast
        ring
      rw [hsum]
      have h2 : ((2:ℂ)^(s.v+1))⁻¹ * (2 * ∑ i, (s.m i j : ℂ) * Complex.log (φ (α i)))
          = ((2:ℂ)^s.v)⁻¹ * ∑ i, (s.m i j : ℂ) * Complex.log (φ (α i)) := by
        have hne : ((2:ℂ)^s.v) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [pow_succ]
        field_simp
      rw [h2]
      exact hs.exp_eq j
  · intro j
    show (∑ i, |(m' i j : ℝ)| * hp φ (α i)) ≤ (2:ℝ)^(s.v+1) * sig φ α j
    by_cases hjk : j = k
    · rw [hjk]
      have hb : ∀ a : Fin n, |(m' a k : ℝ)| * hp φ (α a) ≤ (2:ℝ)^s.v * hp φ (α k) := by
        intro a
        by_cases hak : k < a
        · rw [hr_zero a hak]
          simp only [Int.cast_zero, abs_zero, zero_mul]
          exact mul_nonneg (by positivity) (le_of_lt (hp_pos φ (α k)))
        · have ha : a ≤ k := not_lt.mp hak
          have h1 : |(m' a k : ℝ)| ≤ (2:ℝ)^s.v := by
            by_cases haek : a = k
            · rw [haek]
              have hmk : m' k k = s.m k k := by
                simp only [hm'def, if_true]; exact hA_k
              have hle : s.v - s.nu k ≤ s.v := by have := hs.nu_le k; omega
              rw [hmk, hs.diag k]
              push_cast
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) hle
            · have hm : m' a k = r a := by simp only [hm'def, if_true, if_neg haek]
              rw [hm]
              exact_mod_cast (hr' a).2
          calc |(m' a k : ℝ)| * hp φ (α a) ≤ (2:ℝ)^s.v * hp φ (α a) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt (hp_pos φ (α a)))
            _ ≤ (2:ℝ)^s.v * hp φ (α k) :=
                mul_le_mul_of_nonneg_left (hsort a k ha) (by positivity)
      have hsum_eq : ∑ a, |(m' a k : ℝ)| * hp φ (α a)
          = ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ k),
              |(m' a k : ℝ)| * hp φ (α a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => a ≤ k)]
        have hz : (∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬ (a ≤ k)),
            |(m' a k : ℝ)| * hp φ (α a)) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hna : ¬ (a ≤ k) := (Finset.mem_filter.mp ha).2
          rw [hr_zero a (not_le.mp hna)]; simp
        rw [hz, add_zero]
      rw [hsum_eq]
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ k), |(m' a k : ℝ)| * hp φ (α a)
          ≤ (Finset.univ.filter (fun a : Fin n => a ≤ k)).card • ((2:ℝ)^s.v * hp φ (α k)) :=
            Finset.sum_le_card_nsmul _ _ _ (fun a _ => hb a)
        _ = (((k : ℕ) : ℝ) + 1) * ((2:ℝ)^s.v * hp φ (α k)) := by
            rw [card_filter_le k, nsmul_eq_mul]; norm_num
        _ ≤ (2:ℝ)^(s.v+1) * sig φ α k := by
            have h2 : (((k : ℕ) : ℝ) + 1) * hp φ (α k) ≤ 2 * sig φ α k := by
              have h3 := half_mul_hp_le_sig φ α k
              have h4 := hp_pos φ (α k)
              rw [sig] at h3 ⊢
              have : (((k : ℕ) : ℝ)) = ((k : ℝ)) := by simp
              rw [this] at h3 ⊢
              nlinarith [h3, h4]
            have h5 : (0:ℝ) < (2:ℝ)^s.v := by positivity
            rw [pow_succ]
            nlinarith [h2, h5]
    · have hmj : ∀ a, m' a j = 2 * s.m a j := by
        intro a; simp only [hm'def, if_neg hjk]
      have hsum : ∑ a, |(m' a j : ℝ)| * hp φ (α a)
          = 2 * ∑ a, |(s.m a j : ℝ)| * hp φ (α a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmj' : (m' a j : ℝ) = 2 * (s.m a j : ℝ) := by
          rw [hmj a]; push_cast; ring
        rw [hmj', abs_mul, abs_two]
        ring
      rw [hsum]
      calc 2 * ∑ a, |(s.m a j : ℝ)| * hp φ (α a) ≤ 2 * ((2:ℝ)^s.v * sig φ α j) := by
            linarith [hs.colsum j]
        _ = (2:ℝ)^(s.v+1) * sig φ α j := by rw [pow_succ]; ring

end Work.BW

end
