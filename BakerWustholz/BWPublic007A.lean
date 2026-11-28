/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic006
public import Mathlib.Algebra.Group.ForwardDiff
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.est15defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for `est15` (BW (15) at descent level `J`)

The algebraic identity behind BW (15) at level `J` is that the value `g^{(J)}(s)` of the
descended auxiliary function at an integer `s` is the image under `φ` of an explicit element
`gKJ` of `K`, whose `λ`-th summand is `p λ` times a *rational* coefficient `coefKJ λ`:

`gKJ = ∑_{λ ≡ μ (mod 2^J)} p λ · coefKJ λ`.

This file fixes these objects so that the algebraic identity (`acg φ α b k L ι v σ p J μ t0 t s
= φ (gKJ …)`) and the valuations estimates can be stated and proved separately.

We mirror literally the definition of `Qdesc`: the `Y₀`-substitution `Y₀ ↦ 2^{-J}X₀ + λ₋₁`
produces `Θ(2^{-J}s + λ₋₁; h, λ₀+1, t₀)`, which is a *rational* number, and the `Yⱼ`-exponents
`⌊λⱼ/2^J⌋` produce the monomials `∏ⱼ α'ⱼ^{s⌊λⱼ/2^J⌋}`.
-/

namespace Work.BW

open MvPolynomial

/-- `Θ` evaluated at a *rational* point: `aeval x (hasseDeriv m (deltaPoly k ^ l))`. This is the
rational number whose image in `ℂ` is `Theta (x:ℂ) k l m` and whose image in `K` occurs as the
`Y₀`-factor of `Q^{(J)}`. -/
noncomputable def thetaRatQ (x : ℚ) (k l m : ℕ) : ℚ :=
  Polynomial.aeval x (Polynomial.hasseDeriv m (deltaPoly k ^ l))

/-- `∏_m Δ(γ_m(λ); t_m) ∈ ℚ`, the "Π(t)" factor of BW §12 at the index `λ`. -/
noncomputable def piRat {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (t : Fin (r - 1) → ℕ)
    (lm : AuxIdx r h D0 Dj) : ℚ :=
  ∏ m, deltaRat (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)

/-- The rational `Y₀`-factor of the descended polynomial at level `J` and index `λ`:
`Θ(2^{-J}s + λ₋₁; h, λ₀+1, t₀)`. -/
noncomputable def thetaJ {r : ℕ} (h D0 : ℕ) (Dj : Fin r → ℕ) (J t0 : ℕ) (s : ℤ)
    (lm : AuxIdx r h D0 Dj) : ℚ :=
  thetaRatQ ((s : ℚ) / (2 : ℚ) ^ J + ((lm.1 : ℕ) : ℚ)) h ((lm.2.1 : ℕ) + 1) t0

/-- The coefficient `coefKJ λ ∈ K` of `p λ` in `gKJ`. -/
noncomputable def coefKJ {K : Type*} [Field K] {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K) (h D0 : ℕ)
    (Dj : Fin r → ℕ) (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (lm : AuxIdx r h D0 Dj) : K :=
  ((piRat b k L ι h D0 Dj t lm : ℚ) : K) * ((ulcm h : ℚ) : K) ^ t0 *
    ((thetaJ h D0 Dj J t0 s lm : ℚ) : K) *
    ∏ j : Fin r, (α' j) ^ (s * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℤ))

/-- The algebraic number `gKJ` whose `φ`-image is `g^{(J)}(s;t)`: the sum of `p λ · coefKJ λ`
over the indices `λ` with `λ_j ≡ μ_j (mod 2^J)`. -/
noncomputable def gKJ {K : Type*} [Field K] {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K)
    (h D0 : ℕ) (Dj : Fin r → ℕ) (p : AuxIdx r h D0 Dj → K) (J : ℕ) (μ : Fin r → ℕ)
    (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ) : K :=
  ∑ lm : AuxIdx r h D0 Dj,
    if (∀ j, (lm.2.2 j : ℕ) % 2 ^ J = μ j) then p lm * coefKJ b k L ι α' h D0 Dj J t0 t s lm
    else 0

end Work.BW

namespace Work.BW

/-- The constant `Λ` bounding `∑_m |γ_m(λ)| = ∑_m |γ_{ι m}(λ)|` (the argument of the `Π`-factor):
`(r-1)·2e·e^{h}·D`, valid because `e^{h'(L)}2^{v+1} ≤ 2e·e^{h}`. -/
noncomputable def gamBound (K : Type*) [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ)
    (σ : Fin r → ℝ) : ℝ :=
  ((r : ℝ) - 1) * (2 * Real.exp 1) * Real.exp (acH K b v : ℝ) * acD K σ

/-- The constant `μ = 57 r d` of BW §13, used to relax the `Θ`-estimate. -/
noncomputable def mu57 (K : Type*) [Field K] [NumberField K] (r : ℕ) : ℝ := 57 * r * dK K

/-- The `Y₀`-factor of `coefKJ` at level `J`, as a real number: `2^{-J}s + λ₋₁`. -/
noncomputable def zJ (J : ℕ) (s : ℤ) {r : ℕ} {h D0 : ℕ} {Dj : Fin r → ℕ}
    (lm : AuxIdx r h D0 Dj) : ℝ := (s : ℝ) / 2 ^ J + ((lm.1 : ℕ) : ℝ)

end Work.BW

namespace Work.BW

/-- The `λ`-th coefficient of `gKJ` without the `α'`-monomials: `Π(λ)·u(h)^{t₀}·Θ(λ)`.
`coefKJ … λ = coefPart … λ * ∏_j (α' j)^{s⌊λ_j/2^J⌋}`. -/
noncomputable def coefPart {K : Type*} [Field K] {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ) (lm : AuxIdx r h D0 Dj) : K :=
  ((piRat b k L ι h D0 Dj t lm : ℚ) : K) * (((ulcm h : ℚ) : K)) ^ t0 *
    ((thetaJ h D0 Dj J t0 s lm : ℚ) : K)

lemma coefKJ_eq_coefPart_mul {K : Type*} [Field K] {n r : ℕ} (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (α' : Fin r → K) (h D0 : ℕ)
    (Dj : Fin r → ℕ) (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ) (lm : AuxIdx r h D0 Dj) :
    coefKJ b k L ι α' h D0 Dj J t0 t s lm =
      coefPart b k L ι h D0 Dj J t0 t s lm *
        ∏ j : Fin r, (α' j) ^ (s * (((lm.2.2 j : ℕ) / 2 ^ J : ℕ) : ℤ)) := by
  rw [coefKJ, coefPart, mul_assoc]

end Work.BW


namespace Work.BW

/-! ### Real-valued bounds used in the assembly of `est15` -/

/-- `T' = ∑_m t_m` as a real number (the total `t`-degree). -/
noncomputable abbrev estTp {r : ℕ} (t : Fin (r - 1) → ℕ) : ℝ := ∑ m, (t m : ℝ)

/-- The `α'`-monomial base at level `J`: `α'_j` if `0 ≤ s`, `α'_j⁻¹` if `s < 0`. The exponent
`s⌊λ_j/2^J⌋` of `coefKJ` is `≥ 0` in the first case and `≤ 0` in the second, so that always
`(α'_j)^{s⌊λ_j/2^J⌋} = (estBeta s (α'_j))^{m_j}` for some natural `m_j ≤ 2^{-J}|s|λ_j`. -/
def estBeta {K : Type*} [Field K] (s : ℤ) (a : K) : K := if 0 ≤ s then a else a⁻¹

/-- The `w`-independent Archimedean bound for `log |coefPart λ|_w`: the `Π`-factor, the
`u(h)^{t₀}` factor, and the `Θ`-factor (using `|2^{-J}s + λ₋₁| ≤ 2^{-J}|s| + h`). -/
noncomputable def estCi (K : Type*) [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ)
    (σ : Fin r → ℝ) (J t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ) : ℝ :=
  estTp t * (1 + Real.log (1 + gamBound K b v σ / estTp t))
    + (t0 : ℝ) * Real.log (ulcm (acH K b v))
    + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
        (1 + Real.log (mu57 K r) + 1 / mu57 K r)
    + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / mu57 K r
    + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (((|s| : ℤ) : ℝ) / 2 ^ J) / mu57 K r

/-- The contribution of the `α'`-monomials `∏_j (β_j)^{m_j}` at a place `w`, with `m_j ≤ 2^{-J}|s|·D_j`
and `log |β_j|_w ≤ log⁺ |β_j|_w`. -/
noncomputable def estMon (K : Type*) [Field K] [NumberField K] {r : ℕ} (σ : Fin r → ℝ)
    (β : Fin r → K) (J : ℕ) (s : ℤ) (w : K → ℝ) : ℝ :=
  (((|s| : ℤ) : ℝ) / 2 ^ J) * ∑ j : Fin r, (pDj r (dK K) σ j : ℝ) * Real.posLog (w (β j))

/-- The Kummer (2-adic) contribution at a finite place `w`: `2Jh(D₀+1)·(−log w(2))`. -/
noncomputable def estCf (K : Type*) [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ)
    (σ : Fin r → ℝ) (J : ℕ) (w : K → ℝ) : ℝ :=
  ((2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1)) * (- Real.log (w 2))

/-- The Kummer term summed over the finite places: `2Jh(D₀+1)d log 2 ≤ kumJ`. -/
noncomputable def estKum (K : Type*) [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ)
    (σ : Fin r → ℝ) (J : ℕ) : ℝ :=
  (2 : ℝ) * J * (acH K b v) * (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (dK K : ℝ) * Real.log 2

end Work.BW

end

/- SOURCE: Submission.Work.BW.phi_gKJ_eq_acg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# BW (15): the algebraic identity `acg φ … = φ (gKJ …)` at descent level `J`

Baker–Wüstholz (15) at the descent level `J` says that the value
`g^{(J)}(s;t) = acg φ α b k L ι v σ p J μ t0 t (s:ℂ)` of the descended auxiliary function
is the image under `φ : K →+* ℂ` of the explicit element
`gKJ … = ∑_{λ_j ≡ μ_j (2^J)} p λ · coefKJ λ ∈ K`.

The proof compares the two sums term by term: `acg_eq_sum` writes the complex side as a sum
of `estCoeff · estTorus`, while `gKJ` is a sum of `p λ · coefKJ λ`.  The only inputs are
that `φ` commutes with the rational constants (`Δ(γ_m(λ);t_m)`, `u(h)^{t₀}` and
`Θ(2^{-J}s + λ₋₁;h,λ₀+1,t₀)` are all images of rationals) and that `φ (α'_j) = e^{ℓ_j}`.
-/

namespace Work.BW

/-- Evaluation of a rational polynomial at a rational point is compatible with `ℚ ↪ ℂ`. -/
lemma pgk_rat_aeval_cast (x : ℚ) (q : Polynomial ℚ) :
    ((Polynomial.aeval x q : ℚ) : ℂ) = Polynomial.aeval (x : ℂ) q :=
  (Polynomial.aeval_algebraMap_apply ℂ x q).symm

/-- `φ` sends a rational constant of `K` to the corresponding complex number. -/
lemma pgk_phi_ratCast {K : Type*} [Field K] (φ : K →+* ℂ) (q : ℚ) :
    φ ((q : ℚ) : K) = (q : ℂ) :=
  map_ratCast φ q

/-- `φ` of the `Π`-factor `piRat` of `coefKJ`: the product of the `Δ(γ_m(λ); t_m)`. -/
lemma pgk_phi_piRat {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (b : Fin n → ℤ) (k : Fin n)
    (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ)
    (t : Fin (r - 1) → ℕ) (lm : AuxIdx r h D0 Dj) :
    φ ((piRat b k L ι h D0 Dj t lm : ℚ) : K)
      = ∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m) := by
  rw [piRat, pgk_phi_ratCast φ]
  push_cast
  refine Finset.prod_congr rfl (fun m _ => ?_)
  rw [← Delta_eq_deltaRat, gamInt_cast]

/-- `φ` of `u(h)`. -/
lemma pgk_phi_ulcm {K : Type*} [Field K] (φ : K →+* ℂ) (h : ℕ) :
    φ ((ulcm h : ℚ) : K) = (ulcm h : ℂ) := by
  rw [pgk_phi_ratCast φ, Rat.cast_natCast]

/-- `φ` of the `Y₀`-factor `Θ(2^{-J}s + λ₋₁; h, λ₀+1, t₀)` of `coefKJ`. -/
lemma pgk_phi_thetaJ {K : Type*} [Field K] {r : ℕ} (φ : K →+* ℂ) (h D0 : ℕ)
    (Dj : Fin r → ℕ) (J t0 : ℕ) (s : ℤ) (lm : AuxIdx r h D0 Dj) :
    φ ((thetaJ h D0 Dj J t0 s lm : ℚ) : K)
      = Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * (s : ℂ) + ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) := by
  have hpt : ((((s : ℚ) / 2 ^ J + ((lm.1 : ℕ) : ℚ) : ℚ)) : ℂ)
      = (((2 : ℂ) ^ J)⁻¹) * (s : ℂ) + ((lm.1 : ℕ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [thetaJ, thetaRatQ, pgk_phi_ratCast φ, pgk_rat_aeval_cast, hpt]

/-- `φ` of the `α'`-monomial: `φ ((α'_j)^{s·λ}) = (e^{sℓ_j})^{λ}`. -/
lemma pgk_phi_zpow {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K) (v : ℕ)
    (L : Fin r → Fin n → ℤ) (α' : Fin r → K)
    (hexp : ∀ i, Complex.exp (lamP φ α v L i) = φ (α' i)) (j : Fin r) (s : ℤ) (e : ℕ) :
    φ ((α' j) ^ (s * (e : ℤ))) = (Complex.exp ((s : ℂ) * lamP φ α v L j)) ^ e := by
  rw [map_zpow₀, ← hexp j]
  rw [← Complex.exp_int_mul (lamP φ α v L j) (s * (e : ℤ))]
  rw [← Complex.exp_nat_mul ((s : ℂ) * lamP φ α v L j) e]
  congr 1
  push_cast
  ring

/-- Term-by-term identity: `φ` of the `λ`-th summand `p λ · coefKJ λ` of `gKJ` is the
`λ`-th summand `estCoeff · estTorus` of `acg`. -/
lemma pgk_phi_coefKJ {K : Type*} [Field K] {n r : ℕ} (φ : K →+* ℂ) (α : Fin n → K) (v : ℕ)
    (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ) (ι : Fin (r - 1) → Fin n)
    (α' : Fin r → K) (h D0 : ℕ) (Dj : Fin r → ℕ) (J t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (s : ℤ) (lm : AuxIdx r h D0 Dj)
    (hexp : ∀ i, Complex.exp (lamP φ α v L i) = φ (α' i)) :
    φ (coefKJ b k L ι α' h D0 Dj J t0 t s lm) =
      (∏ m, Delta (gam b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m)) * (ulcm h : ℂ) ^ t0 *
        Polynomial.aeval ((((2 : ℂ) ^ J)⁻¹) * (s : ℂ) + ((lm.1 : ℕ) : ℂ))
          (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1 : ℕ) + 1))) *
        ∏ j : Fin r, (Complex.exp ((s : ℂ) * lamP φ α v L j)) ^ ((lm.2.2 j : ℕ) / 2 ^ J) := by
  rw [coefKJ]
  simp only [map_mul, map_pow, map_prod]
  rw [pgk_phi_piRat, pgk_phi_ulcm, pgk_phi_thetaJ]
  rw [Finset.prod_congr rfl (fun j _ =>
        pgk_phi_zpow φ α v L α' hexp j s ((lm.2.2 j : ℕ) / 2 ^ J))]

/-- BW (15), algebraic identity at descent level `J`: the complex value `g^{(J)}(s;t)` of the descended auxiliary function at an integer `s` is the image under `φ` of the explicit element `gKJ` of `K` (a `K`-linear combination of the `p λ` with rational coefficients). -/
theorem phi_gKJ_eq_acg {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (μ : Fin r → ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ)
    (s : ℤ) :
    φ (gKJ b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) p J μ t0 t s)
      = acg φ α b k L ι v σ p J μ t0 t (s : ℂ) := by
  have hexp : ∀ j, Complex.exp (lamP φ α v L j) = φ (α' j) :=
    fun j => (H.hBH.2.2.1 j).2
  rw [acg_eq_sum]
  rw [gKJ, map_sum]
  refine Finset.sum_congr rfl (fun lm _ => ?_)
  by_cases hc : estCond J μ lm
  · rw [if_pos hc, if_pos hc, map_mul,
      pgk_phi_coefKJ φ α v b k L ι α' (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
        J t0 t s lm hexp]
    simp only [estGT, estCoeff, estTorus]
    ring
  · rw [if_neg hc, if_neg hc, map_zero]

end Work.BW

end

/- SOURCE: Submission.Work.BW.arch2_D0_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-! ### Helpers for the `D₀`-part of BW (13)/(15)

Write `L = log(2rd)` and `V = r^{r+1}(32d)^{r+1}∏σ`.  The three ingredients are
* `rD = 2LV` (pure `ring`, from the definition of `D = pD`),
* `V ≥ 2^18` for `r ≥ 2`, `d ≥ 1`, `σ_j ≥ 1/d`,
* `1 + log(57rd) + 2/(57rd) ≤ 3.1968 L` for `r ≥ 2`, `d ≥ 2`.
They combine as `(D₀+1) ≤ V + 1 ≤ V(1+2^{-18})` and `3.1968(1+2^{-18})/2 = 1.59841 < 1.6`. -/

/-- `r·D = 2·log(2rd)·V`, `V = r^{r+1}(32d)^{r+1}∏σ` (the numerator of the `D₀`-floor). -/
private lemma bwLocal351_arch2_pD_shift {r d : ℕ} (σ : Fin r → ℝ) :
    (r:ℝ) * pD r d σ
      = 2 * Real.log (2*(r:ℝ)*(d:ℝ))
        * ((r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j) := by
  simp only [pD]
  rw [pow_succ]
  ring

/-- `V = r^{r+1}(32d)^{r+1}∏σ ≥ 2^18` for `r ≥ 2`, `d ≥ 1`, `σ_j ≥ 1/d`. -/
private lemma bwLocal351_arch2_V_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (262144:ℝ) ≤ (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j := by
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hσ' : ∀ j, 1 ≤ (d:ℝ) * σ j := by
    intro j
    have h := mul_le_mul_of_nonneg_left (hσ j) (le_of_lt hdpos)
    rwa [mul_one_div, div_self (ne_of_gt hdpos)] at h
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hW : (1:ℝ) ≤ (d:ℝ)^r * ∏ j, σ j := by
    have hdr : (d:ℝ)^r = ∏ j : Fin r, (d:ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hdr, ← Finset.prod_mul_distrib]
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin r => (1:ℝ))
      (g := fun j => (d:ℝ)*σ j) (fun _ _ => by norm_num) (fun j _ => hσ' j)
    simpa using h
  have hA : (8:ℝ) ≤ (r:ℝ)^(r+1) := by
    calc (8:ℝ) = (2:ℝ)^3 := by norm_num
      _ ≤ (2:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (r:ℝ)^(r+1) := pow_le_pow_left₀ (by norm_num) hr2 (r+1)
  have hB : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    calc (32768:ℝ) = (32:ℝ)^3 := by norm_num
      _ ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hVform : (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j
      = (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * ((d:ℝ)^r * ∏ j, σ j) * (d:ℝ) := by
    rw [mul_pow, pow_succ (d:ℝ) r]
    ring
  have hstep1 : (8:ℝ) * 32768 ≤ (r:ℝ)^(r+1) * (32:ℝ)^(r+1) :=
    mul_le_mul hA hB (by norm_num) (by positivity)
  have hstep2 : ((8:ℝ) * 32768) * 1
      ≤ ((r:ℝ)^(r+1) * (32:ℝ)^(r+1)) * ((d:ℝ)^r * ∏ j, σ j) :=
    mul_le_mul hstep1 hW (by norm_num) (by positivity)
  have hstep3 : (((8:ℝ) * 32768) * 1) * 1
      ≤ (((r:ℝ)^(r+1) * (32:ℝ)^(r+1)) * ((d:ℝ)^r * ∏ j, σ j)) * (d:ℝ) :=
    mul_le_mul hstep2 hd1 (by norm_num) (by positivity)
  rw [hVform]
  norm_num at hstep3
  exact hstep3

/-- `1 + log(57rd) + 2/(57rd) ≤ 3.1968 log(2rd)` for `r ≥ 2`, `d ≥ 2`. -/
private lemma bwLocal351_arch2_log_term_le {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) :
    1 + Real.log (57 * (r : ℝ) * (d : ℝ)) + 2 / (57 * (r : ℝ) * (d : ℝ))
      ≤ 3.1968 * Real.log (2 * (r : ℝ) * (d : ℝ)) := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hrd4 : (4:ℝ) ≤ (r:ℝ)*(d:ℝ) := by nlinarith
  have h57 : Real.log (57*(r:ℝ)*(d:ℝ)) = Real.log 28.5 + Real.log (2*(r:ℝ)*(d:ℝ)) := by
    have h1 : (57:ℝ)*(r:ℝ)*(d:ℝ) = 28.5 * (2*(r:ℝ)*(d:ℝ)) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity)]
  have hL8 : Real.log 8 ≤ Real.log (2*(r:ℝ)*(d:ℝ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hL8eq : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have h285 : Real.log 28.5 ≤ 3.35 := num13_log_285_le
  have h57inv : 2/(57*(r:ℝ)*(d:ℝ)) ≤ 2/228 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  have hlog2 := Real.log_two_gt_d9
  rw [h57]
  linarith [h285, h57inv, hL8, hL8eq, hlog2]

/-- The `D₀`-part of BW (13)/(15) in the units needed for `num_est15_arch2`: for `r ≥ 2`, `d ≥ 2`
and `σ_j ≥ 1/d`,
`(D₀+1)·(1 + log (57 r d) + 1/(57 r d)) + (D₀+1)/(57 r d) ≤ 1.6 · r · D`
where `D₀ = pD0 r d σ` and `D = pD r d σ`.
Route: `D = 2 r^r (32d)^{r+1} log(2rd) ∏σ`, hence `V := r D/(2 log(2rd)) = r^{r+1}(32d)^{r+1}∏σ`
and `D₀ ≤ V`; `V ≥ r^{r+1}32^{r+1} d ≥ 2^18` from `σ_j ≥ 1/d`.  Also
`1 + log (57rd) + 2/(57rd) ≤ 3.1968 · log (2rd)`: indeed `log (57rd) ≤ log 28.5 + log(2rd) ≤ 3.35 + L`
(`num13_log_285_le`), `2/(57rd) ≤ 2/228` and `L = log (2rd) ≥ log 8 ≥ 2.0793`
(`Real.log_two_gt_d9`), so the left side is `≤ L + 4.3588 ≤ 3.1968 L`.  Then
`(D₀+1)(1 + log(57rd) + 2/(57rd)) ≤ V(1 + 1/2^18)·3.1968 L ≤ 3.1969 V L ≤ 3.2 V L = 1.6 r D`.
(Numerically the worst case is `r = d = 2`, ratio `6.4381/6.6469`, margin 3.2%.) -/
theorem arch2_D0_le {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (((pD0 r d σ : ℕ) : ℝ) + 1) * (1 + Real.log (57 * r * (d : ℝ)) + 1 / (57 * r * (d : ℝ)))
      + (((pD0 r d σ : ℕ) : ℝ) + 1) / (57 * r * (d : ℝ))
      ≤ 1.6 * (r : ℝ) * pD r d σ := by
  have hd1 : 1 ≤ d := by omega
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hDpos : 0 < pD r d σ := pD_pos hr hd1 σ hσ
  have hVpos : 0 < (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j := by
    have h1 : 0 < ∏ j : Fin r, σ j := Finset.prod_pos (fun j _ => by
      have h2 : (0:ℝ) < 1/(d:ℝ) := by positivity
      linarith [hσ j])
    have h3 : (0:ℝ) < (r:ℝ)^(r+1) := by positivity
    have h4 : (0:ℝ) < (32*(d:ℝ))^(r+1) := by positivity
    exact mul_pos (mul_pos h3 h4) h1
  set V : ℝ := (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j with hV
  set L : ℝ := Real.log (2*(r:ℝ)*(d:ℝ)) with hL
  have hLpos : 0 < L := by rw [hL]; exact log_2rd_pos hr hd1
  have hVpos' : 0 < V := by rw [hV]; exact hVpos
  have hshift : (r:ℝ) * pD r d σ = 2 * L * V := by
    rw [hL, hV]
    simp only [pD]
    rw [pow_succ]
    ring
  have hVeq : (r:ℝ) * pD r d σ / (2 * L) = V := by
    rw [hshift]; field_simp
  have hVLeq : V * L = (r:ℝ) * pD r d σ / 2 := by
    rw [← hVeq]; field_simp
  have hD0le : (pD0 r d σ : ℝ) ≤ V := by
    have h := pD0_le hr hd1 σ hσ
    rw [← hL] at h
    linarith
  have hVge : (262144:ℝ) ≤ V := by
    rw [hV]; exact bwLocal351_arch2_V_ge hr hd1 σ hσ
  have hD0p1 : (pD0 r d σ : ℝ) + 1 ≤ V * (1 + 1/2^18) := by
    have hV18 : (1:ℝ) ≤ V / 2^18 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have h1 : V + 1 ≤ V + V/2^18 := by linarith
    have h2 : V + V/2^18 = V * (1 + 1/2^18) := by ring
    linarith
  have hlog : 1 + Real.log (57 * (r:ℝ) * (d:ℝ)) + 2/(57*(r:ℝ)*(d:ℝ)) ≤ 3.1968 * L := by
    rw [hL]; exact bwLocal351_arch2_log_term_le hr hd
  have hgoal : ((pD0 r d σ : ℝ) + 1) * (1 + Real.log (57 * (r:ℝ) * (d:ℝ)) + 2/(57*(r:ℝ)*(d:ℝ)))
      ≤ 1.6 * (r:ℝ) * pD r d σ := by
    have h57r : (1:ℝ) ≤ 57*(r:ℝ)*(d:ℝ) := by nlinarith
    have hclog : 0 ≤ 1 + Real.log (57*(r:ℝ)*(d:ℝ)) + 2/(57*(r:ℝ)*(d:ℝ)) := by
      have := Real.log_nonneg h57r
      positivity
    have h1 : ((pD0 r d σ : ℝ) + 1) * (1 + Real.log (57 * (r:ℝ) * (d:ℝ)) + 2/(57*(r:ℝ)*(d:ℝ)))
        ≤ (V * (1 + 1/2^18)) * (3.1968 * L) :=
      mul_le_mul hD0p1 hlog hclog (le_of_lt (mul_pos hVpos' (by norm_num)))
    have h2 : (V * (1 + 1/2^18)) * (3.1968 * L) = 3.1968 * (1 + 1/2^18) * (V * L) := by ring
    have h3 : 3.1968 * (1 + 1/2^18) * (V * L) ≤ 1.6 * (r:ℝ) * pD r d σ := by
      rw [hVLeq]
      nlinarith [hDpos, hrpos]
    linarith
  have hsplit : ((pD0 r d σ : ℝ) + 1) * (1 + Real.log (57 * (r:ℝ) * (d:ℝ)) + 1/(57*(r:ℝ)*(d:ℝ)))
      + ((pD0 r d σ : ℝ) + 1)/(57*(r:ℝ)*(d:ℝ))
      = ((pD0 r d σ : ℝ) + 1) * (1 + Real.log (57 * (r:ℝ) * (d:ℝ)) + 2/(57*(r:ℝ)*(d:ℝ))) := by
    ring
  rw [hsplit]
  exact hgoal

end Work.BW

end

/- SOURCE: Submission.Work.BW.arch2_Tmax_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Tangent-line form of the key growth estimate: if `C > 0` and `C e^{-h} ≤ log C`, then
`log (1 + t) ≤ (h - 1) + (C e^{-h}) t` for every `t ≥ 0`.

Proof: the tangent-line inequality `log x ≤ log u + x/u - 1` at `u = 1/(C e^{-h})` gives
`log (1 + t) ≤ log (1/λ) + λ + λ t - 1` with `λ = C e^{-h}`, and `log (1/λ) = h - log C`, so
the hypothesis `λ ≤ log C` turns this into the claim. -/
lemma log_one_add_le_linear {C h : ℝ} (hCpos : 0 < C)
    (hlam : C * Real.exp (-h) ≤ Real.log C) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ (h - 1) + (C * Real.exp (-h)) * t := by
  set lam : ℝ := C * Real.exp (-h) with hlamdef
  have hlamp : 0 < lam := by rw [hlamdef]; positivity
  have hkey : Real.log (1/lam) + lam ≤ h := by
    have hinv_eq : 1/lam = Real.exp h / C := by
      rw [hlamdef, one_div, mul_inv_rev, Real.exp_neg, inv_inv, div_eq_mul_inv]
    have hloginv : Real.log (1/lam) = h - Real.log C := by
      rw [hinv_eq, Real.log_div (Real.exp_ne_zero h) (ne_of_gt hCpos), Real.log_exp]
    rw [hloginv]
    have : lam ≤ Real.log C := by rw [hlamdef]; exact hlam
    linarith
  have h1t : 0 < 1 + t := by linarith
  have hu : 0 < 1/lam := by positivity
  have htan := Real.log_le_sub_one_of_pos (div_pos h1t hu)
  rw [Real.log_div (ne_of_gt h1t) (ne_of_gt hu)] at htan
  have hdiv : (1 + t) / (1/lam) = (1 + t) * lam := by
    rw [div_eq_mul_inv, one_div, inv_inv]
  rw [hdiv] at htan
  have h2 : (1 + t) * lam - 1 = lam - 1 + lam * t := by ring
  rw [h2] at htan
  have hfin : Real.log (1 + t) ≤ h - 1 + lam * t := by linarith
  rwa [hlamdef] at hfin

/-- Sup bound for the `Π`-part of BW (15) at level `J`: for `h ≥ 19` and `Λ ≥ 0`,
`T * (1 + log (1 + Λ/T)) - h * T ≤ (5.44/(2e)) · Λ · e^{-h}` for every `T ≥ 0`.
Substituting `t = Λ/T` (for `Λ > 0`) the left side is `Λ · (log (1+t) - (h-1))/t`, whose maximum
over `t > 0` is `Λ/(1+t*)` with `t*` the solution of `log (1+t*) - t*/(1+t*) = h-1`; since
`1 + t* = e^{h - 1/(1+t*)}` this is `Λ e^{-h+1/(1+t*)}` with `1/(1+t*) ≤ 2e^{-18}` for `h ≥ 19`,
and `e^{1/(1+t*)} ≤ 5.44/(2e) = 1.00063`.
Proof route: put `λ = 5.44/(2 e^h e)`; from `log (1/λ) + λ ≤ h` (i.e. `h - 0.00063 + λ ≤ h`) and
the tangent-line inequality `log x ≤ log u + x/u - 1` at `u = 1/λ` one gets
`log (1+t) ≤ (h-1) + λ t` for all `t ≥ 0`; multiply by `Λ/t`. -/
theorem arch2_Tmax_le {h Λ T : ℝ} (hh : 19 ≤ h) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) :
    T * (1 + Real.log (1 + Λ / T)) - h * T
      ≤ (5.44 / (2 * Real.exp 1)) * (Λ * Real.exp (-h)) := by
  have hCpos : 0 < 5.44 / (2 * Real.exp 1) := by positivity
  have hC_ge : (2000:ℝ)/1999 ≤ 5.44 / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.exp 1)]
    nlinarith [Real.exp_one_lt_d9]
  have hlogC : (1:ℝ)/2000 ≤ Real.log (5.44 / (2 * Real.exp 1)) := by
    have hinv : (5.44 / (2 * Real.exp 1))⁻¹ ≤ (1999:ℝ)/2000 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (2000:ℝ)/1999) hC_ge
      rw [one_div, one_div] at h
      have h2 : ((2000:ℝ)/1999)⁻¹ = 1999/2000 := by norm_num
      rwa [h2] at h
    have h1 := Real.one_sub_inv_le_log_of_pos hCpos
    linarith
  have hlam_le : 5.44 / (2 * Real.exp 1) * Real.exp (-h) ≤ (1:ℝ)/2000 := by
    have hC_le : 5.44 / (2 * Real.exp 1) ≤ 3 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.exp 1)]
      nlinarith [Real.exp_one_gt_two]
    have hexp_le : Real.exp (-h) ≤ Real.exp (-19) := Real.exp_le_exp.mpr (by linarith)
    have hexp19 : Real.exp (-19) ≤ (1:ℝ)/6000 := by
      rw [Real.exp_neg, one_div]
      rw [inv_le_inv₀ (Real.exp_pos 19) (by norm_num : (0:ℝ) < 6000)]
      have h1 : Real.exp 19 = (Real.exp 1)^19 := by
        rw [show (19:ℝ) = (19:ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h1]
      have h2 : (2:ℝ)^19 ≤ (Real.exp 1)^19 :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_two) 19
      have h3 : (6000:ℝ) ≤ (2:ℝ)^19 := by norm_num
      linarith
    calc 5.44 / (2 * Real.exp 1) * Real.exp (-h) ≤ 3 * ((1:ℝ)/6000) :=
          mul_le_mul hC_le (le_trans hexp_le hexp19) (Real.exp_nonneg _) (by norm_num)
      _ ≤ 1/2000 := by norm_num
  have hlam_log : 5.44 / (2 * Real.exp 1) * Real.exp (-h) ≤ Real.log (5.44 / (2 * Real.exp 1)) :=
    le_trans hlam_le hlogC
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · subst hT0
    simp only [div_zero, add_zero, Real.log_one, mul_zero, sub_zero, zero_mul]
    exact mul_nonneg (le_of_lt hCpos) (mul_nonneg hΛ (Real.exp_nonneg _))
  · have hG : 0 ≤ Λ / T := div_nonneg hΛ (le_of_lt hTpos)
    have hkey := log_one_add_le_linear hCpos hlam_log (t := Λ / T) hG
    have hmul := mul_le_mul_of_nonneg_left hkey (le_of_lt hTpos)
    have hcancel : T * ((5.44 / (2 * Real.exp 1) * Real.exp (-h)) * (Λ / T))
        = 5.44 / (2 * Real.exp 1) * (Λ * Real.exp (-h)) := by
      field_simp
    nlinarith [hmul, hcancel]

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_est15_arch2 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## Small helpers -/

private lemma bwLocal353_acS_eq (K : Type*) [Field K] [NumberField K] {n r : ℕ} (b : Fin n → ℤ) (v : ℕ) :
    acS K r b v = 16 * (r : ℝ) * (dK K : ℝ) * (acH K b v : ℝ) := by
  simp only [acS, pS]
  push_cast
  ring

private lemma bwLocal353_gamBound_scale {r : ℕ} (h D : ℝ) :
    (5.44 / (2 * Real.exp 1)) *
        ((((r : ℝ) - 1) * (2 * Real.exp 1) * Real.exp h * D) * Real.exp (-h))
      = 5.44 * ((r : ℝ) - 1) * D := by
  have h1 : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (5.44 / (2 * Real.exp 1)) *
        ((((r : ℝ) - 1) * (2 * Real.exp 1) * Real.exp h * D) * Real.exp (-h))
      = (5.44 / (2 * Real.exp 1)) *
          ((2 * Real.exp 1) * (((r : ℝ) - 1) * D * (Real.exp h * Real.exp (-h)))) := by ring
    _ = (5.44 / (2 * Real.exp 1)) * ((2 * Real.exp 1) * (((r : ℝ) - 1) * D * 1)) := by rw [h1]
    _ = 5.44 * ((r : ℝ) - 1) * D := by field_simp

/-- The Archimedean accounting of BW (15) at level `J`, weighted by the number of Archimedean places other than the place of `φ` (`m` plays the role of `m₀ = (InfinitePlace.mk φ).mult`). With `S = 16rdh`, `D = acD K σ`, `h = acH K b v`, `d = dK K`, `Λ = gamBound K b v σ`:
* `(d−m)(T'(1+log(1+Λ/T')) − hT') ≤ (d−1)·0.018·S·D/d` for `0 ≤ T' ≤ T*` (concavity in `T'`, maximum `Λe^{-h} ≤ 5.44(r-1)D`, and `5.44(r-1) ≤ 0.018·16rh` for `h ≥ 19`);
* `(d−m)·h·T* ≤ (d−1)·0.735·S·D/d`;
* `(d−m)·(D₀+1)h(1+log μ+2/μ) ≤ (d−1)·0.1·S·D/d` with `μ = 57rd` (for `d ≥ 2` the ratio `(1+log(57rd)+2/(57rd))/(32log(2rd))` is `≤ 0.0967`, worst case `r=d=2`; for `d = 1` both sides vanish when `m ≥ 1`);
* `(d−m)·(t₀ log u(h) − h t₀) ≤ (d−1)·0.075·S·D/d` for `t₀ ≤ T*`, using `log u(h) ≤ h log 3`. -/
theorem num_est15_arch2 {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (Tst : ℝ) (hTst : Tst ≤ acT K σ) (hTst0 : 0 ≤ Tst)
    (t0 : ℕ) (ht0 : (t0 : ℝ) ≤ Tst) (m : ℝ) (hm1 : 1 ≤ m) (hmd : m ≤ (dK K : ℝ)) :
    (∀ T' : ℝ, 0 ≤ T' → T' ≤ Tst →
        ((dK K : ℝ) - m) * (T' * (1 + Real.log (1 + gamBound K b v σ / T')) - (acH K b v : ℝ) * T')
          ≤ ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ))) ∧
      (((dK K : ℝ) - m) * ((acH K b v : ℝ) * Tst)
          ≤ ((dK K : ℝ) - 1) * (0.735 * acS K r b v * acD K σ / (dK K : ℝ))) ∧
      (((dK K : ℝ) - m) * ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
            (1 + Real.log (57 * r * (dK K : ℝ)) + 1 / (57 * r * (dK K : ℝ)))
          + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / (57 * r * (dK K : ℝ)))
        ≤ ((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ))) ∧
      (((dK K : ℝ) - m) * ((t0 : ℝ) * Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) * t0)
        ≤ ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ))) := by
  -- basic facts
  have hr : 2 ≤ r := H.hr
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hd1 : 1 ≤ dK K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (dK K : ℝ) := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < (dK K : ℝ) := by linarith
  have hh : 19 ≤ acH K b v := (acH_lower H).1
  have hhR : (19 : ℝ) ≤ (acH K b v : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ (acH K b v : ℝ) := by linarith
  have hσ : ∀ j : Fin r, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  have hDpos : (0 : ℝ) < acD K σ := pD_pos hr hd1 σ hσ
  have hDnn : (0 : ℝ) ≤ acD K σ := le_of_lt hDpos
  have hS : acS K r b v = 16 * (r : ℝ) * (dK K : ℝ) * (acH K b v : ℝ) := bwLocal353_acS_eq K b v
  have hTst_le : Tst ≤ 11.75 * (r : ℝ) * acD K σ := by
    have h0 : (0 : ℝ) ≤ (11.75 : ℝ) * (r : ℝ) * acD K σ := by positivity
    have h2 : acT K σ ≤ (11.75 : ℝ) * (r : ℝ) * acD K σ := by
      have := Nat.floor_le h0
      simpa only [acT, pT] using this
    linarith
  have hdm0 : (0 : ℝ) ≤ (dK K : ℝ) - m := by linarith
  have hdle : (dK K : ℝ) - m ≤ (dK K : ℝ) - 1 := by linarith
  have hdnn : (0 : ℝ) ≤ (dK K : ℝ) - 1 := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- PART 1: the `Π`-part
    intro T' hT'0 hT'Tst
    have hgb : 0 ≤ gamBound K b v σ := by
      rw [gamBound]
      have h1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
      positivity
    have hunit : T' * (1 + Real.log (1 + gamBound K b v σ / T')) - (acH K b v : ℝ) * T'
        ≤ 5.44 * ((r : ℝ) - 1) * acD K σ := by
      refine le_trans (arch2_Tmax_le hhR hgb hT'0) ?_
      rw [gamBound]
      exact le_of_eq (bwLocal353_gamBound_scale (acH K b v : ℝ) (acD K σ))
    have hX0 : (0 : ℝ) ≤ 5.44 * ((r : ℝ) - 1) * acD K σ := by
      have h1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
      positivity
    have hY1 : 0.018 * acS K r b v * acD K σ / (dK K : ℝ)
        = 0.288 * (r : ℝ) * (acH K b v : ℝ) * acD K σ := by
      rw [hS]
      field_simp
      ring
    have hXY : 5.44 * ((r : ℝ) - 1) * acD K σ
        ≤ 0.018 * acS K r b v * acD K σ / (dK K : ℝ) := by
      rw [hY1]
      apply mul_le_mul_of_nonneg_right _ hDnn
      have h1 : 5.44 * ((r : ℝ) - 1) ≤ 5.44 * (r : ℝ) := by linarith
      have h2 : 5.44 * (r : ℝ) ≤ 0.288 * (r : ℝ) * (acH K b v : ℝ) := by
        have h3 : (5.44 : ℝ) ≤ 0.288 * (acH K b v : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h3 (le_of_lt hr0)]
      linarith
    calc ((dK K : ℝ) - m) * (T' * (1 + Real.log (1 + gamBound K b v σ / T')) - (acH K b v : ℝ) * T')
        ≤ ((dK K : ℝ) - m) * (5.44 * ((r : ℝ) - 1) * acD K σ) :=
          mul_le_mul_of_nonneg_left hunit hdm0
      _ ≤ ((dK K : ℝ) - 1) * (5.44 * ((r : ℝ) - 1) * acD K σ) :=
          mul_le_mul_of_nonneg_right hdle hX0
      _ ≤ ((dK K : ℝ) - 1) * (0.018 * acS K r b v * acD K σ / (dK K : ℝ)) :=
          mul_le_mul_of_nonneg_left hXY hdnn
  · -- PART 2: `h · T*`
    have hnumT := (num_T hr hd1 hh σ hσ).2.2.1
    have hkey : (acH K b v : ℝ) * Tst ≤ 0.735 * acS K r b v * acD K σ / (dK K : ℝ) := by
      have h1 : (acH K b v : ℝ) * Tst ≤ (acH K b v : ℝ) * (acT K σ) :=
        mul_le_mul_of_nonneg_left hTst hh0
      have h2 : (acH K b v : ℝ) * (acT K σ)
          ≤ 0.735 * acS K r b v * acD K σ / (dK K : ℝ) := by
        have h3 : (dK K : ℝ) * (acH K b v : ℝ) * (acT K σ)
            ≤ 0.735 * acS K r b v * acD K σ := by
          simpa only [acT, acS, acD, pT, pS, pD] using hnumT
        rw [le_div_iff₀ hd0]
        nlinarith [h3]
      linarith
    have hY0 : (0 : ℝ) ≤ 0.735 * acS K r b v * acD K σ / (dK K : ℝ) := by positivity
    calc ((dK K : ℝ) - m) * ((acH K b v : ℝ) * Tst)
        ≤ ((dK K : ℝ) - m) * (0.735 * acS K r b v * acD K σ / (dK K : ℝ)) :=
          mul_le_mul_of_nonneg_left hkey hdm0
      _ ≤ ((dK K : ℝ) - 1) * (0.735 * acS K r b v * acD K σ / (dK K : ℝ)) :=
          mul_le_mul_of_nonneg_right hdle hY0
  · -- PART 3: the `Θ`/`D₀`-part
    by_cases hd_one : dK K = 1
    · have hm1' : m = 1 := by
        have h1 : (dK K : ℝ) = 1 := by rw [hd_one]; norm_num
        linarith
      rw [hd_one, hm1']
      norm_num
    · have hd2 : 2 ≤ dK K := by omega
      have hD0le := arch2_D0_le hr hd2 σ hσ
      have hY2 : 0.1 * acS K r b v * acD K σ / (dK K : ℝ)
          = 1.6 * (r : ℝ) * (acH K b v : ℝ) * acD K σ := by
        rw [hS]
        field_simp
        ring
      have hkey : (acH K b v : ℝ) *
            ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (1 + Real.log (57 * r * (dK K : ℝ)) + 1 / (57 * r * (dK K : ℝ)))
              + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) / (57 * r * (dK K : ℝ)))
          ≤ 0.1 * acS K r b v * acD K σ / (dK K : ℝ) := by
        have h1 : (acH K b v : ℝ) *
              ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (1 + Real.log (57 * r * (dK K : ℝ)) + 1 / (57 * r * (dK K : ℝ)))
                + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) / (57 * r * (dK K : ℝ)))
            ≤ (acH K b v : ℝ) * (1.6 * (r : ℝ) * pD r (dK K) σ) :=
          mul_le_mul_of_nonneg_left hD0le hh0
        rw [hY2]
        have : (acH K b v : ℝ) * (1.6 * (r : ℝ) * pD r (dK K) σ)
            = 1.6 * (r : ℝ) * (acH K b v : ℝ) * pD r (dK K) σ := by ring
        linarith [h1, this.le, this.ge]
      have hY3 : (0 : ℝ) ≤ 0.1 * acS K r b v * acD K σ / (dK K : ℝ) := by positivity
      have hsplit : ((dK K : ℝ) - m) * ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) *
              (1 + Real.log (57 * r * (dK K : ℝ)) + 1 / (57 * r * (dK K : ℝ)))
            + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (acH K b v : ℝ) / (57 * r * (dK K : ℝ)))
          = ((dK K : ℝ) - m) * ((acH K b v : ℝ) *
              ((((pD0 r (dK K) σ : ℕ) : ℝ) + 1) * (1 + Real.log (57 * r * (dK K : ℝ)) + 1 / (57 * r * (dK K : ℝ)))
                + (((pD0 r (dK K) σ : ℕ) : ℝ) + 1) / (57 * r * (dK K : ℝ)))) := by
        ring
      rw [hsplit]
      calc ((dK K : ℝ) - m) * ((acH K b v : ℝ) * _)
          ≤ ((dK K : ℝ) - m) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ)) :=
            mul_le_mul_of_nonneg_left hkey hdm0
        _ ≤ ((dK K : ℝ) - 1) * (0.1 * acS K r b v * acD K σ / (dK K : ℝ)) :=
            mul_le_mul_of_nonneg_right hdle hY3
  · -- PART 4: the `u(h)^{t₀}` term
    have hlogu : Real.log (ulcm (acH K b v)) ≤ 1.1 * (acH K b v : ℝ) := log_ulcm_le _ hh
    have ht0nn : (0 : ℝ) ≤ (t0 : ℝ) := Nat.cast_nonneg _
    have hloguh : Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) ≤ 0.1 * (acH K b v : ℝ) := by linarith
    have h1 : (t0 : ℝ) * (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ))
        ≤ (t0 : ℝ) * (0.1 * (acH K b v : ℝ)) := mul_le_mul_of_nonneg_left hloguh ht0nn
    have ht0T : (t0 : ℝ) ≤ 11.75 * (r : ℝ) * acD K σ := le_trans ht0 hTst_le
    have h2 : (t0 : ℝ) * (0.1 * (acH K b v : ℝ))
        ≤ 1.2 * (r : ℝ) * (acH K b v : ℝ) * acD K σ := by
      have h3 : (t0 : ℝ) * (0.1 * (acH K b v : ℝ))
          ≤ (11.75 * (r : ℝ) * acD K σ) * (0.1 * (acH K b v : ℝ)) :=
        mul_le_mul_of_nonneg_right ht0T (by positivity)
      have h4 : (11.75 * (r : ℝ) * acD K σ) * (0.1 * (acH K b v : ℝ))
          = 1.175 * (r : ℝ) * (acH K b v : ℝ) * acD K σ := by ring
      rw [h4] at h3
      linarith [h3, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.025) (le_of_lt hr0))
        (mul_nonneg hh0 hDnn)]
    have hkey : (t0 : ℝ) * Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) * t0
        ≤ 1.2 * (r : ℝ) * (acH K b v : ℝ) * acD K σ := by
      have heq : (t0 : ℝ) * Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) * t0
          = (t0 : ℝ) * (Real.log (ulcm (acH K b v)) - (acH K b v : ℝ)) := by ring
      rw [heq]; linarith
    have hY4 : 0.075 * acS K r b v * acD K σ / (dK K : ℝ)
        = 1.2 * (r : ℝ) * (acH K b v : ℝ) * acD K σ := by
      rw [hS]
      field_simp
      ring
    have hY4nn : (0 : ℝ) ≤ 0.075 * acS K r b v * acD K σ / (dK K : ℝ) := by positivity
    calc ((dK K : ℝ) - m) * ((t0 : ℝ) * Real.log (ulcm (acH K b v)) - (acH K b v : ℝ) * t0)
        ≤ ((dK K : ℝ) - m) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)) := by
          rw [hY4]
          exact mul_le_mul_of_nonneg_left hkey hdm0
      _ ≤ ((dK K : ℝ) - 1) * (0.075 * acS K r b v * acD K σ / (dK K : ℝ)) :=
          mul_le_mul_of_nonneg_right hdle hY4nn

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_card_AuxIdx_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Finset

/-- Arithmetic core of BW §13 (11): `pT ≤ 11.75 r D ≤ 16 rD`, so `0.001·h·pT ≤ 0.001·S·D/d`
with `S = 16 r d h` and `D = pD r d σ`. -/
theorem num_card_AuxIdx_arith {r d h : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    0.001 * (h : ℝ) * (pT r d σ : ℝ) ≤ 0.001 * (pS r d h : ℝ) * pD r d σ / (d : ℝ) := by
  have hD0 : 0 ≤ pD r d σ := le_of_lt (pD_pos hr hd σ hσ)
  have hTle : (pT r d σ : ℝ) ≤ 11.75 * (r : ℝ) * pD r d σ := by
    rw [pT]
    apply Nat.floor_le
    positivity
  have hS : (pS r d h : ℝ) = 16 * (r : ℝ) * (d : ℝ) * (h : ℝ) := by
    simp only [pS]; push_cast; ring
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
  rw [hS]
  have hrw : 0.001 * (16 * (r : ℝ) * (d : ℝ) * (h : ℝ)) * pD r d σ / (d : ℝ)
      = 0.001 * 16 * (r : ℝ) * (h : ℝ) * pD r d σ := by
    field_simp
  rw [hrw]
  have h1 : 0.001 * (h : ℝ) * (pT r d σ : ℝ)
      ≤ 0.001 * (h : ℝ) * (11.75 * (r : ℝ) * pD r d σ) := by
    apply mul_le_mul_of_nonneg_left hTle
    positivity
  have h2 : 0.001 * (h : ℝ) * (11.75 * (r : ℝ) * pD r d σ)
      ≤ 0.001 * 16 * (r : ℝ) * (h : ℝ) * pD r d σ := by
    nlinarith [hD0, hh, hr0]
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.num_card_AuxIdx -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- BW §13, (11): the number `N = h(D₀+1)∏_j(D_j+1)` of indices of the auxiliary polynomial satisfies `log N ≤ 0.001·S·D/d`. Follows from `num_13`/`num13_logN` (`log N ≤ 0.001·h·pT`) with `pT ≤ 11.75rD ≤ 16rD`. -/
theorem num_card_AuxIdx {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) :
    Real.log ↑(Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)))
      ≤ 0.001 * acS K r b v * acD K σ / (dK K : ℝ) := by
  classical
  have hr : 2 ≤ r := H.hr
  have hd : 1 ≤ dK K := by
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos (R := ℚ) (M := K)
    have : 0 < dK K := hpos
    omega
  have hh : 19 ≤ acH K b v := (acH_lower H).1
  have hσ : ∀ j, 1 / (dK K : ℝ) ≤ σ j := fun j => sigma_ge H j
  -- BW (11) with the parameters `h = acH K b v`, `d = dK K`.
  have hlog := num13_logN (r := r) (d := dK K) (h := acH K b v) hr hd hh σ hσ
  -- `N = h(D₀+1)∏_j(D_j+1)`, with `h = acH K b v`, `D₀ = pD0 …`, `D_j = pDj …`.
  have hcast : ((Fintype.card (AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)) : ℕ) : ℝ)
      = (acH K b v : ℝ) * (pD0 r (dK K) σ + 1)
        * ∏ j : Fin r, ((pDj r (dK K) σ j : ℝ) + 1) := by
    rw [card_auxIdx]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod]
  rw [hcast]
  exact le_trans hlog (num_card_AuxIdx_arith hr hd σ hσ)

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_filter_ap_dvd_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Counting lemma: if `q` is coprime to `r > 0`, then among the indices `j < n` the
number of `j` with `r ∣ x - j * q` is at least `n / r`. Indeed those `j` form a single
residue class modulo `r`. -/
lemma card_filter_dvd_ge_aux (r n q : ℕ) (x : ℤ) (hr : 0 < r) (hcop : Nat.Coprime q r) :
    n / r ≤ ((Finset.range n).filter (fun (j : ℕ) => (r : ℤ) ∣ x - (j:ℤ)*(q:ℤ))).card := by
  have hne : NeZero r := ⟨Nat.pos_iff_ne_zero.mp hr⟩
  -- There is a residue `j0 < r` with `r ∣ x - j0 * q`: `q` is invertible mod `r`.
  have hex : ∃ j0 : ℕ, j0 < r ∧ (r:ℤ) ∣ x - (j0:ℤ)*(q:ℤ) := by
    let u : (ZMod r)ˣ := ZMod.unitOfCoprime q hcop
    refine ⟨((x : ZMod r) * ↑(u⁻¹)).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have huval : (↑u : ZMod r) = (q : ZMod r) := ZMod.coe_unitOfCoprime q hcop
    rw [← huval]
    rw [mul_assoc, Units.inv_mul, mul_one, sub_self]
  obtain ⟨j0, hj0lt, hj0dvd⟩ := hex
  -- The map `k ↦ k * r + j0` injects `range (n/r)` into the good set.
  let f : ℕ → ℕ := fun k => k * r + j0
  have hfmem : ∀ k ∈ Finset.range (n / r),
      f k ∈ (Finset.range n).filter (fun (j : ℕ) => (r : ℤ) ∣ x - (j:ℤ)*(q:ℤ)) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_range, f]
    refine ⟨?_, ?_⟩
    · have hk1 : k + 1 ≤ n / r := Nat.succ_le_of_lt hk
      have hle1 : (k+1) * r ≤ (n / r) * r := Nat.mul_le_mul_right _ hk1
      have hle2 : (n / r) * r ≤ n := by
        rw [mul_comm]
        calc r * (n / r) ≤ r * (n / r) + n % r := Nat.le_add_right _ _
          _ = n := Nat.div_add_mod n r
      calc k * r + j0 < k * r + r := Nat.add_lt_add_left hj0lt _
        _ = (k+1) * r := by ring
        _ ≤ (n/r) * r := hle1
        _ ≤ n := hle2
    · have hB : (r:ℤ) ∣ (k:ℤ)*(r:ℤ)*(q:ℤ) := ⟨(k:ℤ)*(q:ℤ), by ring⟩
      have hcomb := hj0dvd.sub hB
      convert hcomb using 1 <;> first | rfl | (push_cast; ring)
  have hfinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    exact Nat.mul_right_cancel hr (Nat.add_right_cancel hab)
  calc n / r = (Finset.range (n / r)).card := (Finset.card_range _).symm
    _ = (Finset.image f (Finset.range (n / r))).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr hfmem)

/-- If `p` is prime, `m ≥ 1`, and `p ∤ q`, then among the indices `j < n` at least `n / p ^ m`
of them satisfy `p ^ m ∣ x - j * q` (they form one residue class mod `p ^ m`). -/
theorem card_filter_ap_dvd_ge (p m n q : ℕ) (x : ℤ) (hp : p.Prime) (hm : 1 ≤ m) (hq : ¬ p ∣ q) :
    n / p ^ m ≤
      ((Finset.range n).filter (fun (j : ℕ) => ((p : ℤ) ^ m) ∣ x - (j : ℤ) * (q : ℤ))).card := by
  have _hm := hm
  have hrpos : 0 < p ^ m := pow_pos hp.pos m
  have hcop : Nat.Coprime q (p ^ m) := (hp.coprime_iff_not_dvd.mpr hq).symm.pow_right m
  rw [show ((p : ℤ) ^ m) = ((p ^ m : ℕ) : ℤ) from (Nat.cast_pow (α := ℤ) p m).symm]
  exact card_filter_dvd_ge_aux (p^m) n q x hrpos hcop

end Work.BW

end

/- SOURCE: Submission.Work.BW.ap_factorial_dvd -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## Divisibility of `n!` into `q^n * ∏_{j<n} (x - j*q)`

The main result is `ap_factorial_dvd`.  The proof reduces the integer statement to a natural
number statement via `Int.natAbs`, and then compares the `p`-adic valuations of both sides for
every prime `p`, using Legendre's formula `v_p(n!) = ∑_{i ≥ 1} ⌊n / p^i⌋` and the counting fact
`card_filter_ap_dvd_ge` that, for `p ∤ q`, the indices `j < n` with `p ^ m ∣ x - j * q` form a
single residue class mod `p ^ m` and hence number at least `⌊n / p ^ m⌋`. -/

/-- For a natural number `n` and an integer `z`: `n ∣ z` (in `ℤ`) iff `n ∣ z.natAbs`. -/
lemma ap_int_dvd_iff_natAbs_dvd (n : ℕ) (z : ℤ) : (n : ℤ) ∣ z ↔ n ∣ z.natAbs := by
  simpa using (Int.natAbs_dvd_natAbs (a := (n : ℤ)) (b := z)).symm

/-- `(p : ℤ) ^ i ∣ z` iff `p ^ i ∣ z.natAbs`. -/
lemma ap_int_pow_dvd_iff_natAbs (p i : ℕ) (z : ℤ) :
    ((p : ℤ) ^ i) ∣ z ↔ p ^ i ∣ z.natAbs := by
  rw [← Nat.cast_pow]
  exact ap_int_dvd_iff_natAbs_dvd (p ^ i) z

/-- The `p`-adic valuation of a product of nonzero naturals is the sum of the valuations. -/
lemma ap_padicValNat_prod_of_ne_zero {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    {g : ι → ℕ} (h : ∀ x ∈ s, g x ≠ 0) :
    padicValNat p (∏ x ∈ s, g x) = ∑ x ∈ s, padicValNat p (g x) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h
    simp
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (h a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun x hx => h x (Finset.mem_insert_of_mem hx))),
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))]

/-- If `a ≠ 0`, the number of exponents `i ∈ [1, b)` with `p ^ i ∣ a` is at most
`padicValNat p a`. -/
lemma ap_card_filter_pow_dvd_le {p : ℕ} [Fact p.Prime] (b a : ℕ) (ha : a ≠ 0) :
    ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ a)).card ≤ padicValNat p a := by
  calc ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ a)).card
      ≤ (Finset.Ico 1 (padicValNat p a + 1)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        exact ⟨hi.1.1, Nat.lt_succ_of_le ((padicValNat_dvd_iff_le ha).mp hi.2)⟩
    _ = padicValNat p a := by rw [Nat.card_Ico]; omega

/-- Interchange of the two counting sums (Mertens' swap). -/
lemma ap_sum_card_filter_swap (p b n : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ g j)).card
      = ∑ i ∈ Finset.Ico 1 b, ((Finset.range n).filter (fun j => p ^ i ∣ g j)).card := by
  classical
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- The natural-number form of the main divisibility statement: `n ! ∣ q ^ n * ∏_{j<n} |x - j*q|`. -/
theorem ap_factorial_dvd_nat (n q : ℕ) (x : ℤ) :
    n.factorial ∣ q ^ n * ∏ j ∈ Finset.range n, (x - (j : ℤ) * q).natAbs := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have : (0 : ℕ) ^ n = 0 := by simp [hn.ne']
    rw [this, zero_mul]
    exact dvd_zero _
  by_cases hprod : ∏ j ∈ Finset.range n, (x - (j : ℤ) * q).natAbs = 0
  · rw [hprod, mul_zero]
    exact dvd_zero _
  · refine (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n)
      (mul_ne_zero (pow_ne_zero n hq.ne') hprod)).mp ?_
    rw [Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · haveI : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hg : ∀ j ∈ Finset.range n, (x - (j : ℤ) * q).natAbs ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hprod
      have hfac : padicValNat p (q ^ n * ∏ j ∈ Finset.range n, (x - (j : ℤ) * q).natAbs)
          = n * padicValNat p q
            + ∑ j ∈ Finset.range n, padicValNat p ((x - (j : ℤ) * q).natAbs) := by
        rw [padicValNat.mul (pow_ne_zero n hq.ne') hprod, padicValNat.pow,
          ap_padicValNat_prod_of_ne_zero hg]
      rw [hfac]
      by_cases hpq : p ∣ q
      · have h1 : 1 ≤ padicValNat p q := one_le_padicValNat_of_dvd hq.ne' hpq
        have h2 : padicValNat p n.factorial ≤ n := padicValNat_factorial_le p n
        have h3 : n ≤ n * padicValNat p q := by
          simpa using Nat.mul_le_mul_left n h1
        omega
      · have hLeg : padicValNat p n.factorial
            = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
          padicValNat_factorial (Nat.lt_succ_self _)
        rw [hLeg]
        have h₁ : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i
            ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
                ((Finset.range n).filter
                  (fun (j : ℕ) => p ^ i ∣ (x - (j : ℤ) * q).natAbs)).card := by
          apply Finset.sum_le_sum
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hc := card_filter_ap_dvd_ge p i n q x hp hi1 hpq
          rwa [Finset.filter_congr
            (fun (j : ℕ) _ => ap_int_pow_dvd_iff_natAbs p i (x - (j : ℤ) * (q : ℤ)))] at hc
        have h₂ : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
                ((Finset.range n).filter
                  (fun (j : ℕ) => p ^ i ∣ (x - (j : ℤ) * q).natAbs)).card
            = ∑ j ∈ Finset.range n,
                ((Finset.Ico 1 (Nat.log p n + 1)).filter
                  (fun (i : ℕ) => p ^ i ∣ (x - (j : ℤ) * q).natAbs)).card :=
          (ap_sum_card_filter_swap p (Nat.log p n + 1) n
            (fun (j : ℕ) => (x - (j : ℤ) * q).natAbs)).symm
        have h₃ : ∑ j ∈ Finset.range n,
                ((Finset.Ico 1 (Nat.log p n + 1)).filter
                  (fun (i : ℕ) => p ^ i ∣ (x - (j : ℤ) * q).natAbs)).card
            ≤ ∑ j ∈ Finset.range n, padicValNat p ((x - (j : ℤ) * q).natAbs) :=
          Finset.sum_le_sum
            (fun (j : ℕ) hj => ap_card_filter_pow_dvd_le (Nat.log p n + 1) _ (hg j hj))
        refine le_trans h₁ ?_
        rw [h₂]
        exact le_trans h₃ (Nat.le_add_left _ _)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      omega

/-- A product of `n` terms of an arithmetic progression with difference `q`, scaled by `q ^ n`,
is divisible by `n!`: `n ! ∣ q ^ n * ∏_{j < n} (x - j * q)`.  Equivalently, `q ^ (2 * n)` times
the `n`-th binomial coefficient of the rational `x / q` is an integer.  Standard
Tijdeman/Bhargava integrality fact: for a prime `p` with `p ∤ q` the indices `j < n` with
`p ^ m ∣ x - j * q` form a single residue class mod `p ^ m`, hence number at least
`⌊n / p ^ m⌋`, giving `v_p (∏_{j<n} (x - j*q)) ≥ v_p (n!)`; and if `p ∣ q` then
`n * v_p q ≥ n ≥ v_p (n!)`. -/
theorem ap_factorial_dvd (n q : ℕ) (x : ℤ) :
    (n.factorial : ℤ) ∣ (q : ℤ) ^ n * ∏ j ∈ Finset.range n, (x - (j : ℤ) * q) := by
  refine Int.natAbs_dvd_natAbs.mp ?_
  have h : (∏ j ∈ Finset.range n, (x - (j : ℤ) * (q : ℤ))).natAbs
      = ∏ j ∈ Finset.range n, (x - (j : ℤ) * q).natAbs :=
    map_prod Int.natAbsHom (fun (j : ℕ) => x - (j : ℤ) * (q : ℤ)) (Finset.range n)
  simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, h]
  exact ap_factorial_dvd_nat n q x

end Work.BW

end

/- SOURCE: Submission.Work.BW.tijdeman_rat -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW analytic_core split, requests/bw4). Your node is `tijdeman_rat`; its doc comment gives BW's reference, proof idea and size, and the design (table, order, H3 reuse notes) is below. Definitions: Submission.Work.BW.DefsAC (imports ACBase, which holds Qpoly and H3's proved helpers; lead-placed, do not edit). All 52 nodes are dispatched in parallel as Submission.Work.BW.<name>. IMPORT siblings; never reprove them or restate them under another name. BW's decimals are corrected where BW slipped (3.42, 2.04, 1.021, −0.12): use the constants in YOUR statement exactly. Numeric nodes: prove with norm_num / interval bounds, never heavy kernel decide or native_decide. If you believe your statement is false, give a concrete counterexample.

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

open Polynomial

/-! ### The binomial polynomial `C(X, n) = X(X-1)⋯(X-n+1)/n!` -/

/-- The binomial polynomial `binomPoly n = X (X - 1) ⋯ (X - n + 1) / n !` over `ℚ`. -/
noncomputable def binomPoly (n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) *
    ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((i : ℚ)))

lemma binomPoly_eval (n : ℕ) (z : ℚ) :
    (binomPoly n).eval z
      = (n.factorial : ℚ)⁻¹ * ∏ i ∈ Finset.range n, (z - (i : ℚ)) := by
  simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]

lemma aeval_rat_eq_eval (z : ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval z p = p.eval z := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

lemma binomPoly_natDegree_le (n : ℕ) : (binomPoly n).natDegree ≤ n := by
  rw [binomPoly]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((i : ℚ)))).natDegree
      ≤ ∑ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((i : ℚ))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) :=
        Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C _
    _ = n := by simp

/-- Coercing a finite product of naturals to `ℚ`. -/
lemma cast_prod_nat (s : Finset ℕ) (g : ℕ → ℕ) :
    ((∏ i ∈ s, g i : ℕ) : ℚ) = ∏ i ∈ s, ((g i : ℕ) : ℚ) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, ih]

/-- `binomPoly n` at a natural number is the binomial coefficient `m.choose n`. -/
lemma binomPoly_eval_nat (n m : ℕ) :
    (binomPoly n).eval (m : ℚ) = (m.choose n : ℚ) := by
  rw [binomPoly_eval]
  rcases lt_or_ge m n with hmn | hnm
  · have hm : m ∈ Finset.range n := Finset.mem_range.mpr hmn
    rw [Finset.prod_eq_zero hm (by simp), Nat.choose_eq_zero_of_lt hmn]
    simp
  · have hfac : (∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ)))
        = ((m.descFactorial n : ℕ) : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range, cast_prod_nat]
      exact Finset.prod_congr rfl fun i hi =>
        (Nat.cast_sub (le_trans (Finset.mem_range.mp hi).le hnm)).symm
    rw [hfac, Nat.descFactorial_eq_factorial_mul_choose]
    have hn : ((n.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    push_cast
    field_simp

/-- A polynomial of `natDegree ≤ d` vanishing at `0, 1, …, d` is zero. -/
lemma eq_zero_of_eval_range_eq_zero {d : ℕ} {Q : Polynomial ℚ} (hdeg : Q.natDegree ≤ d)
    (h0 : ∀ m ≤ d, Q.eval (m : ℚ) = 0) : Q = 0 := by
  classical
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
    ((Finset.range (d + 1)).image (fun m : ℕ => (m : ℚ))) ?_ ?_
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact h0 m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  · rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h), Finset.card_range]
    omega

/-- **Newton (binomial-basis) expansion of an integer-valued polynomial.**  If `P ∈ ℚ[X]` has
degree at most `d` and takes integral values at every integer, then it is an integral linear
combination of the binomial polynomials `binomPoly n`, `n ≤ d`.  The coefficients are the
iterated forward differences `Δ^n P (0) = ∑_{k ≤ n} (-1)^(n-k) * (n.choose k) * P k`. -/
theorem intVal_binom_expansion_self (d : ℕ) (P : Polynomial ℚ) (hnat : P.natDegree ≤ d)
    (hint : ∀ z : ℤ, ∃ N : ℤ, P.eval (z : ℚ) = (N : ℚ)) :
    ∃ c : ℕ → ℤ, P = ∑ n ∈ Finset.range (d + 1),
      Polynomial.C ((c n : ℚ)) * binomPoly n := by
  classical
  choose N hN using hint
  set f : ℕ → ℚ := fun m => P.eval (m : ℚ) with hf
  have hcZ : ∀ k : ℕ, ∃ M : ℤ, ((fwdDiff (1 : ℕ))^[k] f) 0 = (M : ℚ) := by
    intro k
    rw [fwdDiff_iter_eq_sum_shift]
    refine ⟨∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * N (j : ℤ), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : f (0 + j • (1 : ℕ)) = (N (j : ℤ) : ℚ) := by
      simp only [zero_add, nsmul_eq_mul, mul_one, Nat.cast_id, hf]
      simpa using hN (j : ℤ)
    rw [h1]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  choose c hc using hcZ
  refine ⟨c, ?_⟩
  have hGN : ∀ m : ℕ, P.eval (m : ℚ)
      = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * (c k : ℚ) := by
    intro m
    have hgoal : f m
        = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * (c k : ℚ) := by
      have h1 := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) (f := f) m 0
      simp only [zero_add, nsmul_eq_mul, mul_one, Nat.cast_id] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hc k]
    simpa [hf] using hgoal
  have hSP : (∑ n ∈ Finset.range (d + 1), Polynomial.C ((c n : ℚ)) * binomPoly n) - P = 0 := by
    refine eq_zero_of_eval_range_eq_zero (d := d) ?_ ?_
    · have hsub := Polynomial.natDegree_sub_le
        (∑ n ∈ Finset.range (d + 1), Polynomial.C ((c n : ℚ)) * binomPoly n) P
      refine le_trans hsub (max_le ?_ hnat)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact le_trans (binomPoly_natDegree_le n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    · intro m hm
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, sub_eq_zero]
      have h1 : ∀ n : ℕ, ((Polynomial.C ((c n : ℚ)) * binomPoly n)).eval (m : ℚ)
          = (c n : ℚ) * (m.choose n : ℚ) := by
        intro n
        rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
      rw [Finset.sum_congr rfl (fun n _ => h1 n)]
      have hsub : (∑ n ∈ Finset.range (d + 1), (c n : ℚ) * (m.choose n : ℚ))
          = ∑ n ∈ Finset.range (m + 1), (c n : ℚ) * (m.choose n : ℚ) := by
        refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).symm
        intro n hn hn2
        have hmn : m < n := by
          simp only [Finset.mem_range] at hn2
          omega
        simp [Nat.choose_eq_zero_of_lt hmn]
      rw [hsub, Finset.sum_congr rfl (fun n _ => mul_comm _ _), ← hGN m]
  exact (sub_eq_zero.mp hSP).symm

/-! ### Denominator clearing -/

/-- `∏_{i<n}(x/q - i) = (∏_{i<n}(x - i q))/q^n`. -/
lemma prod_slash (n q : ℕ) (x : ℤ) (hq : (q : ℚ) ≠ 0) :
    (∏ i ∈ Finset.range n, ((x : ℚ) / q - (i : ℚ)))
      = (∏ i ∈ Finset.range n, ((x : ℚ) - (i : ℚ) * (q : ℚ))) / (q : ℚ) ^ n := by
  have hfac : ∀ i ∈ Finset.range n, ((x : ℚ) / q - (i : ℚ))
      = ((x : ℚ) - (i : ℚ) * (q : ℚ)) / (q : ℚ) := by
    intro i _
    field_simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range]

lemma prod_nat (n q : ℕ) (x : ℤ) (hq : (q : ℚ) ≠ 0) :
    (∏ i ∈ Finset.range n, ((x : ℚ) - (i : ℚ) * (q : ℚ)))
      = ((((q : ℤ) ^ n * ∏ j ∈ Finset.range n, (x - (j : ℤ) * (q : ℤ)) : ℤ)) : ℚ)
        / (q : ℚ) ^ n := by
  rw [eq_div_iff (pow_ne_zero n hq)]
  push_cast
  ring

/-- `q ^ (2 n)` clears the denominator of the `n`-th binomial coefficient of `x / q`. -/
lemma pow_binomPoly_eval {n : ℕ} {q : ℕ} (hq : 1 ≤ q) (x : ℤ) :
    ∃ N : ℤ, (q : ℚ) ^ (2 * n) * (binomPoly n).eval ((x : ℚ) / q) = (N : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by
    have hqn : (q : ℕ) ≠ 0 := by omega
    exact_mod_cast hqn
  obtain ⟨k, hk⟩ := ap_factorial_dvd n q x
  refine ⟨k, ?_⟩
  have hn : (n.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hqn : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n hq0
  rw [binomPoly_eval, prod_slash n q x hq0, prod_nat n q x hq0, hk]
  have h2 : (q : ℚ) ^ (2 * n) = (q : ℚ) ^ n * (q : ℚ) ^ n := by
    rw [← pow_add]; ring_nf
  rw [h2]
  push_cast
  field_simp

/-- A finite sum of rationals each of which is an integer is an integer. -/
lemma exists_sum_int {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ N : ℤ, f i = (N : ℚ)) : ∃ N : ℤ, (∑ i ∈ s, f i) = (N : ℚ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨N, hN⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨M, hM⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact ⟨N + M, by rw [Finset.sum_insert ha, hN, hM]; push_cast; ring⟩

/-- **Denominator clearing for integer-valued polynomials.**  If a polynomial `P ∈ ℚ[X]` of
degree at most `d` takes integral values at every integer, then `q ^ (2 d) * P (x / q)` is an
integer for all `x : ℤ` and `q ≥ 1`. -/
theorem intVal_eval_rat (d : ℕ) (P : Polynomial ℚ) (hnat : P.natDegree ≤ d)
    (hint : ∀ z : ℤ, ∃ N : ℤ, P.eval (z : ℚ) = (N : ℚ)) (x : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    ∃ N : ℤ, (q : ℚ) ^ (2 * d) * P.eval ((x : ℚ) / q) = (N : ℚ) := by
  classical
  obtain ⟨c, hc⟩ := intVal_binom_expansion_self d P hnat hint
  have hterm : ∀ n ∈ Finset.range (d + 1), ∃ N : ℤ, (q : ℚ) ^ (2 * d) *
      ((Polynomial.C ((c n : ℚ)) * binomPoly n).eval ((x : ℚ) / q)) = (N : ℚ) := by
    intro n hn
    have hnd : n ≤ d := by
      have := Finset.mem_range.mp hn
      omega
    obtain ⟨M, hM⟩ := pow_binomPoly_eval (n := n) hq x
    refine ⟨c n * (q : ℤ) ^ (2 * d - 2 * n) * M, ?_⟩
    have hq0 : (q : ℚ) ≠ 0 := by
      have hqn : (q : ℕ) ≠ 0 := by omega
      exact_mod_cast hqn
    have hqn : (q : ℚ) ^ (2 * n) ≠ 0 := pow_ne_zero _ hq0
    have hMe : (binomPoly n).eval ((x : ℚ) / q) = (M : ℚ) / (q : ℚ) ^ (2 * n) := by
      rw [← hM]
      field_simp
    rw [Polynomial.eval_mul, Polynomial.eval_C, hMe]
    have h2 : (q : ℚ) ^ (2 * d) = (q : ℚ) ^ (2 * n) * (q : ℚ) ^ (2 * d - 2 * n) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2]
    push_cast
    field_simp
  obtain ⟨N, hN⟩ := exists_sum_int _ _ hterm
  refine ⟨N, ?_⟩
  rw [hc, Polynomial.eval_finsetSum, Finset.mul_sum, hN]

/-- BW §12 (Tijdeman; Baker): for `q ≥ 1` and `qx ∈ ℤ`, `q^{2kl} u(k)^m Θ(x;k,l,m)` is an integer. Used at `q = 2^J` (resp. `2^{J+1}`) for the 2-adic Kummer term in (15), (17). Generalises the workspace's `tijdeman_int` (`q = 1`). (Checked exactly on `k ≤ 5`, `l ≤ 3`, all `m`, `q ≤ 8`, `|qx| ≤ 12`.) -/
theorem tijdeman_rat (q : ℕ) (hq : 1 ≤ q) (x : ℤ) (k l m : ℕ) :
    ∃ N : ℤ, (q : ℚ) ^ (2 * k * l) * (ulcm k : ℚ) ^ m *
      Polynomial.aeval ((x : ℚ) / q) (Polynomial.hasseDeriv m (deltaPoly k ^ l)) = N := by
  have hP : (Polynomial.C ((ulcm k : ℚ) ^ m) *
      Polynomial.hasseDeriv m (deltaPoly k ^ l)).natDegree ≤ k * l := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_hasseDeriv_le _ _) ?_
    refine le_trans (Nat.sub_le _ _) ?_
    refine le_trans (Polynomial.natDegree_pow_le (p := deltaPoly k) (n := l)) ?_
    have hdeg : (deltaPoly k).natDegree ≤ k := by
      rw [deltaPoly]
      refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
      calc (∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C ((i : ℚ) + 1))).natDegree
          ≤ ∑ i ∈ Finset.range k,
              (Polynomial.X + Polynomial.C ((i : ℚ) + 1)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = ∑ _i ∈ Finset.range k, 1 :=
            Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C _
        _ = k := by simp
    calc l * (deltaPoly k).natDegree ≤ l * k := Nat.mul_le_mul_left _ hdeg
      _ = k * l := Nat.mul_comm _ _
  have hint : ∀ z : ℤ, ∃ N : ℤ,
      (Polynomial.C ((ulcm k : ℚ) ^ m) *
        Polynomial.hasseDeriv m (deltaPoly k ^ l)).eval (z : ℚ) = (N : ℚ) := by
    intro z
    obtain ⟨N, hN⟩ := tijdeman_int z k l m
    refine ⟨N, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (Polynomial.hasseDeriv m (deltaPoly k ^ l)).eval (z : ℚ) = thetaRat z k l m by
      rw [thetaRat, aeval_rat_eq_eval]]
    exact hN
  obtain ⟨N, hN⟩ := intVal_eval_rat (k * l) _ hP hint x q hq
  refine ⟨N, ?_⟩
  rw [show (q : ℚ) ^ (2 * k * l) * (ulcm k : ℚ) ^ m *
        Polynomial.aeval ((x : ℚ) / q) (Polynomial.hasseDeriv m (deltaPoly k ^ l))
      = (q : ℚ) ^ (2 * (k * l)) *
        (Polynomial.C ((ulcm k : ℚ) ^ m) *
          Polynomial.hasseDeriv m (deltaPoly k ^ l)).eval ((x : ℚ) / q) by
    rw [Polynomial.eval_mul, Polynomial.eval_C, aeval_rat_eq_eval,
      show 2 * k * l = 2 * (k * l) by ring]
    ring]
  exact hN


end Work.BW

end

/- SOURCE: Submission.Work.BW.piRat_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Integrality of the `Π`-factor `piRat`

`piRat` (see `Submission.Work.BW.est15defs`) is the product of the values
`Δ(γ_m(λ); t_m) = C(γ_m(λ) + t_m, t_m)` of the Baker–Wüstholz `Δ`-polynomials at the
integral arguments `γ_m(λ)` of §13.  Each such value is an integer, so `piRat` is an integer.

The only input is the classical fact that `k!` divides the product of any `k` consecutive
integers (`Nat.factorial_coe_dvd_prod`), which applied to `x + 1, x + 2, …, x + k` gives the
integrality of `Δ(x;k)` for every integer `x`.
-/

namespace Work.BW

open Polynomial Finset

/-- Evaluation form of `deltaRat`: `Δ(x;k) = (x+1)(x+2)⋯(x+k)/k!`. -/
lemma deltaRat_eq_inv_mul_prod (x : ℤ) (k : ℕ) :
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

/-- `Δ(x;k)` is an integer for every integer `x`. -/
theorem deltaRat_exists_int (x : ℤ) (k : ℕ) : ∃ N : ℤ, deltaRat x k = (N : ℚ) := by
  obtain ⟨N, hN⟩ := Nat.factorial_coe_dvd_prod k (x + 1)
  refine ⟨N, ?_⟩
  rw [deltaRat_eq_inv_mul_prod]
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

/-- A finite product of rationals, each of which is an integer, is an integer. -/
lemma exists_int_prod_of_exists_int {ι : Type*} [Fintype ι] (f : ι → ℚ)
    (hf : ∀ i, ∃ N : ℤ, f i = (N : ℚ)) : ∃ N : ℤ, ∏ i, f i = (N : ℚ) := by
  classical
  choose N hN using hf
  refine ⟨∏ i, N i, ?_⟩
  rw [show (∏ i, f i) = ∏ i, ((N i : ℤ) : ℚ) from Finset.prod_congr rfl (fun i _ => hN i)]
  push_cast
  rfl

theorem piRat_int {n r : ℕ} (b : Fin n → ℤ) (k : Fin n) (L : Fin r → Fin n → ℤ)
    (ι : Fin (r - 1) → Fin n) (h D0 : ℕ) (Dj : Fin r → ℕ) (t : Fin (r - 1) → ℕ)
    (lm : AuxIdx r h D0 Dj) : ∃ N : ℤ, piRat b k L ι h D0 Dj t lm = (N : ℚ) := by
  rw [piRat]
  exact exists_int_prod_of_exists_int _
    (fun m => deltaRat_exists_int (gamInt b k L (ι m) (fun i => (lm.2.2 i : ℕ))) (t m))

end Work.BW

end

/- SOURCE: Submission.Work.BW.thetaJ_int_cast -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem thetaJ_int_cast {K : Type*} [Field K] [NumberField K] {r : ℕ} (h D0 : ℕ)
    (Dj : Fin r → ℕ) (J t0 : ℕ) (s : ℤ) (lm : AuxIdx r h D0 Dj) :
    ∃ N : ℤ, (2 : K) ^ (J * (2 * h * ((lm.2.1 : ℕ) + 1))) * (((ulcm h : ℚ) : K)) ^ t0 *
      (((thetaJ h D0 Dj J t0 s lm : ℚ) : K)) = ((N : ℤ) : K) := by
  obtain ⟨N, hN⟩ := tijdeman_rat (2^J) (Nat.one_le_two_pow)
      (s + (2:ℤ)^J * ((lm.1:ℕ):ℤ)) h ((lm.2.1:ℕ)+1) t0
  refine ⟨N, ?_⟩
  have hpt : (((s + (2:ℤ)^J * ((lm.1:ℕ):ℤ) : ℤ) : ℚ) / ((2^J : ℕ) : ℚ))
      = (s:ℚ)/(2:ℚ)^J + ((lm.1:ℕ):ℚ) := by
    push_cast
    field_simp
  have hqpow : (((2^J : ℕ) : ℚ)) ^ (2 * h * ((lm.2.1:ℕ)+1))
      = (2:ℚ) ^ (J * (2*h*((lm.2.1:ℕ)+1))) := by
    push_cast
    rw [← pow_mul]
  have hth : Polynomial.aeval (((s + (2:ℤ)^J * ((lm.1:ℕ):ℤ) : ℤ) : ℚ) / ((2^J : ℕ) : ℚ))
      (Polynomial.hasseDeriv t0 (deltaPoly h ^ ((lm.2.1:ℕ)+1))) = thetaJ h D0 Dj J t0 s lm := by
    rw [thetaJ, thetaRatQ, hpt]
  rw [hqpow, hth] at hN
  exact_mod_cast hN

end Work.BW

end

/- SOURCE: Submission.Work.BW.finitePlace_basic -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem finitePlace_basic {K : Type*} [Field K] [NumberField K] (w : NumberField.FinitePlace K) :
    0 < w 2 ∧ w 2 ≤ 1 ∧ (∀ x : K, 0 ≤ w x) ∧ (∀ N : ℕ, w ((N : ℕ) : K) ≤ 1) ∧
      (∀ N : ℤ, w ((N : ℤ) : K) ≤ 1) := by
  -- Non-archimedean induction: natural numbers have place value at most one.
  have hnat : ∀ N : ℕ, w ((N : ℕ) : K) ≤ 1 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      calc w ((n : K) + 1) ≤ max (w (n : K)) (w (1 : K)) := map_add_le_max w _ _
        _ ≤ 1 := by simp [ih]
  have hint : ∀ N : ℤ, w ((N : ℤ) : K) ≤ 1 := by
    intro N
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
    · simpa using hnat n
    · rw [Int.cast_neg, Int.cast_natCast, map_neg_eq_map]
      exact hnat n
  refine ⟨?_, ?_, ?_, hnat, hint⟩
  · rw [NumberField.FinitePlace.pos_iff]; norm_num
  · simpa using hnat 2
  · exact fun x => apply_nonneg w x

end Work.BW

end

/- SOURCE: Submission.Work.BW.log_le_neg_log_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem log_le_neg_log_pow {a x : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hx : 0 ≤ x) {n : ℕ}
    (h : a ^ n * x ≤ 1) : Real.log x ≤ (n : ℝ) * (- Real.log a) := by
  have hlog : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha1
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · -- x = 0
    rw [← hx0, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg n) (neg_nonneg.mpr hlog)
  · -- 0 < x
    have hap : 0 < a ^ n := pow_pos ha0 n
    have hle : x ≤ (a ^ n)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hap]
      linarith [h]
    calc Real.log x ≤ Real.log ((a ^ n)⁻¹) := Real.log_le_log hxpos hle
      _ = - Real.log (a ^ n) := Real.log_inv _
      _ = - ((n : ℝ) * Real.log a) := by rw [Real.log_pow]
      _ = (n : ℝ) * (- Real.log a) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.coefPart_log_finite_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Kummer/2-adic integrality at a finite place `w`: the `Π`-, `u`- and `Θ`-factors of `coefKJ` contribute at most the Kummer term `2Jh(λ₀+1)·(−log w(2))`. Indeed `piRat` is an integer (`deltaRat x k = C(x+k,k)`), `ulcm h` is an integer, and `tijdeman_rat` gives `2^{2Jh(λ₀+1)} u(h)^{t₀} Θ(s/2^J+λ₋₁; h, λ₀+1, t₀) ∈ ℤ`, so `w(u^{t₀}Θ) ≤ w(2)^{-2Jh(λ₀+1)}`; all three logged factors are `≤ 1` (and `Real.log 0 = 0` covers vanishing cases). Requires `import Submission.Work.BW.tijdeman_rat`. -/
theorem coefPart_log_finite_le {K : Type*} [Field K] [NumberField K] {n r : ℕ} {φ : K →+* ℂ}
    {α : Fin n → K} {b : Fin n → ℤ} {k : Fin n} {c : ℝ} {v : ℕ} {L : Fin r → Fin n → ℤ}
    {α' : Fin r → K} {σ : Fin r → ℝ} {ι : Fin (r - 1) → Fin n}
    {p : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) → K}
    (H : ACHyp φ α b k c v L α' σ ι p) (J : ℕ) (t0 : ℕ) (t : Fin (r - 1) → ℕ) (s : ℤ)
    (lm : AuxIdx r (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ))
    (w : NumberField.FinitePlace K) :
    Real.log (w (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
      ≤ (2 * J * (acH K b v) * (((lm.2.1 : ℕ) + 1)) : ℝ) * (- Real.log (w 2)) := by
  classical
  -- basic facts about the finite place
  obtain ⟨h2pos, h2le, hnn, hnat, hint⟩ := finitePlace_basic (K := K) w
  -- integrality of the `Π`-factor
  obtain ⟨Np, hNp⟩ :=
    piRat_int b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm
  -- integrality of `2^{2Jh(λ₀+1)} · u(h)^{t₀} · Θ` (Kummer/Tijdeman)
  obtain ⟨Nt, hNt⟩ :=
    thetaJ_int_cast (K := K) (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm
  -- `w` of the `Π`-factor is `≤ 1`
  have hA : w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K))
      ≤ 1 := by
    rw [hNp]
    simpa using hint Np
  -- `w` of `u(h)` is `≤ 1`
  have hB : w ((((ulcm (acH K b v) : ℚ) : K))) ≤ 1 := by
    simpa using hnat (ulcm (acH K b v))
  -- push the integrality identity through `w`
  have hkey : (w (2 : K) ^ (J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)))
        * w ((((ulcm (acH K b v) : ℚ) : K))) ^ t0)
        * w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : K))
      = w (((Nt : ℤ) : K)) := by
    have h := congrArg w hNt
    simp only [map_mul, map_pow] at h
    exact h
  -- main bound: `w(2)^{2Jh(λ₀+1)} · w(coefPart) ≤ 1`
  have hmain : w (2 : K) ^ (J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)))
      * w (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm)
      ≤ 1 := by
    have hwcp : w (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ)
          J t0 t s lm)
        = w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K))
          * w ((((ulcm (acH K b v) : ℚ) : K))) ^ t0
          * w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : K)) := by
      rw [coefPart]
      simp only [map_mul, map_pow]
    rw [hwcp]
    have hstep : (w (2 : K) ^ (J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)))
            * w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K)))
          * (w ((((ulcm (acH K b v) : ℚ) : K))) ^ t0
            * w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : K)))
        ≤ (w (2 : K) ^ (J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1))) * 1)
          * (w ((((ulcm (acH K b v) : ℚ) : K))) ^ t0
            * w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : K))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (pow_nonneg (hnn (2 : K)) _))
        (mul_nonneg (pow_nonneg (hnn _) t0) (hnn _))
    calc w (2 : K) ^ (J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)))
          * (w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K))
            * w ((((ulcm (acH K b v) : ℚ) : K))) ^ t0
            * w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : K)))
        = (w (2 : K) ^ (J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)))
            * w (((piRat b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) t lm : ℚ) : K)))
          * (w ((((ulcm (acH K b v) : ℚ) : K))) ^ t0
            * w (((thetaJ (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 s lm : ℚ) : K))) := by
          ring
      _ ≤ _ := hstep
      _ = w (((Nt : ℤ) : K)) := by
          rw [mul_one, ← mul_assoc]
          exact hkey
      _ ≤ 1 := hint Nt
  -- conclude by taking logarithms
  have hn_eq : (2 * J * (acH K b v) * (((lm.2.1 : ℕ) + 1)) : ℝ)
      = ((J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hn_eq]
  exact log_le_neg_log_pow (a := w (2 : K))
    (x := w (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
    (n := J * (2 * (acH K b v) * ((lm.2.1 : ℕ) + 1)))
    h2pos h2le
    (hnn (coefPart b k L ι (acH K b v) (pD0 r (dK K) σ) (pDj r (dK K) σ) J t0 t s lm))
    hmain

end Work.BW

end
