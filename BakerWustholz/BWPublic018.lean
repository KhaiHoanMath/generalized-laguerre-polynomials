/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic017
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.applyW_cons_eq_applyDer -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `derC` applied to the indicator vector `e₀ = Pi.single 0 1` is `∂/∂Y₀`. -/
lemma derC_piSingle (N : ℕ) :
    derC (N := N) (Pi.single (0 : Fin (N + 1)) (1 : ℂ))
      = MvPolynomial.pderiv (0 : Fin (N + 1)) := by
  funext Q
  simp only [derC, Pi.single_eq_same, map_one, one_mul]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i _
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    simp

/-- `derC` applied to the vector `(0, c₁, …, c_N)` is the invariant (Euler) derivation. -/
lemma derC_cons_zero_eq_eulerDer {N : ℕ} (c : Fin N → ℚ) :
    derC (N := N) (Fin.cons (0 : ℂ) (fun i : Fin N => ((c i : ℚ) : ℂ)))
      = eulerDer c := by
  funext Q
  simp only [derC, eulerDer, Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add]

theorem applyW_cons_eq_applyDer {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ)
    (t : Fin (r - 1 + 1) → ℕ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    applyW (N := r) (q := r - 1 + 1)
      (Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
        (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))))
      t P = applyDer c (t 0) (fun m : Fin (r - 1) => t m.succ) P := by
  simp only [applyW, applyDer]
  have hWs : ∀ m : Fin (r - 1),
      derC (N := r) (((Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
        (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))))
          : Fin (r - 1 + 1) → Fin (r + 1) → ℂ) m.succ)
      = eulerDer (c m) := by
    intro m
    rw [Fin.cons_succ]
    exact derC_cons_zero_eq_eulerDer (c m)
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rw [Fin.cons_zero, derC_piSingle r]
  have hF : (fun x y => (derC (N := r) (((Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
        (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))))
          : Fin (r - 1 + 1) → Fin (r + 1) → ℂ) x.succ))^[t x.succ] y)
      = (fun m Q => (eulerDer (c m))^[t m.succ] Q) := by
    funext x y
    rw [hWs x]
  rw [hF]

end Work.BW

end

/- SOURCE: Submission.Work.BW.one_le_ellW_false -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For `ε = false` the Lie algebra `lieSub` is contained in the hyperplane `x 0 = 0`, hence
the first basis vector `e₀` of the ambient space is never an element of it. -/
private lemma bwLocal808_not_mem_lieSub_false {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) :
    (Pi.single (0 : Fin (r + 1)) (1 : ℂ) : Fin (r + 1) → ℂ) ∉ lieSub r ρ false M := by
  have hker : (Pi.single (0 : Fin (r + 1)) (1 : ℂ) : Fin (r + 1) → ℂ) ∉
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0) := by
    rw [LinearMap.mem_ker]
    simp
  have hle : lieSub r ρ false M ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0) := by
    simp only [lieSub, Bool.false_eq_true, ite_false]
    exact inf_le_left
  exact fun h => hker (hle h)

/-- If a vector of a finite-dimensional space lies in a submodule `U` but not in a submodule
`L`, then the codimension of `U ⊓ L` in `U` is at least `1`. -/
private lemma bwLocal808_one_le_finrank_sub_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (U L : Submodule ℂ V) (x : V)
    (hxU : x ∈ U) (hxL : x ∉ L) :
    1 ≤ Module.finrank ℂ U - Module.finrank ℂ (U ⊓ L : Submodule ℂ V) := by
  have hle : U ⊓ L ≤ U := inf_le_left
  have hne : U ⊓ L ≠ U := by
    intro h
    have hxUL : x ∈ U ⊓ L := by
      rw [h]
      exact hxU
    exact hxL hxUL.2
  have hlt : Module.finrank ℂ (U ⊓ L : Submodule ℂ V) < Module.finrank ℂ U := by
    by_contra h
    rw [not_lt] at h
    exact hne (Submodule.eq_of_le_of_finrank_le hle h)
  omega

theorem one_le_ellW_false {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ) (ρ : ℕ)
    (M : Fin ρ → Fin r → ℤ) :
    1 ≤ ellW (N := r) (q := r - 1 + 1)
      (Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
        (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))))
      false M := by
  let w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ := Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ)))
  change 1 ≤ ellW w false M
  have he0V : (Pi.single (0 : Fin (r + 1)) (1 : ℂ) : Fin (r + 1) → ℂ) ∈
      Submodule.span ℂ (Set.range w) := by
    apply Submodule.subset_span
    refine ⟨(0 : Fin (r - 1 + 1)), ?_⟩
    rw [show w 0 = Pi.single (0 : Fin (r + 1)) (1 : ℂ) from Fin.cons_zero _ _]
  have he0L : (Pi.single (0 : Fin (r + 1)) (1 : ℂ) : Fin (r + 1) → ℂ) ∉ lieSub r ρ false M :=
    bwLocal808_not_mem_lieSub_false M
  have hell : ellW w false M =
      Module.finrank ℂ (Submodule.span ℂ (Set.range w)) -
        Module.finrank ℂ ((Submodule.span ℂ (Set.range w) ⊓ lieSub r ρ false M :
          Submodule ℂ (Fin (r + 1) → ℂ))) := rfl
  rw [hell]
  exact bwLocal808_one_le_finrank_sub_finrank _ _ _ he0V he0L

end Work.BW

end

/- SOURCE: Submission.Work.BW.Minkowski2.mem_latOf_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The lattice generated by the identity matrix is `ℤᵈ`

`Work.BW.latOf A` is the `ℤ`-span of the columns of the integer matrix `A`, viewed as vectors
of `ℝᵈ`.  For `A = 1` the columns are the standard basis vectors, so
`latOf 1` is exactly the set of vectors of `ℝᵈ` with integer coordinates:

`x ∈ latOf 1 ↔ ∃ v : Fin d → ℤ, x = fun i => (v i : ℝ)`.

This is used to identify `Work.BW.succMinBody (latOf 1) K j` with the corresponding successive
minimum over `ℤᵈ`.
-/

namespace Work.BW.Minkowski2

/-- The columns of the identity matrix are the standard basis vectors. -/
private lemma bwLocal809_col_one_eq_single {d : ℕ} (j : Fin d) :
    (fun i => (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℝ)) = Pi.single j (1:ℝ) := by
  ext i
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- An integer linear combination of the standard basis vectors of `ℝᵈ` is the vector of
its coefficients. -/
private lemma bwLocal809_sum_zsmul_single {d : ℕ} (c : Fin d → ℤ) :
    (∑ j, c j • (Pi.single j (1:ℝ) : Fin d → ℝ)) = fun i => (c i : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem mem_latOf_one {d : ℕ} (x : Fin d → ℝ) :
    x ∈ Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ) ↔ ∃ v : Fin d → ℤ, x = fun i => (v i : ℝ) := by
  classical
  rw [Work.BW.latOf]
  constructor
  · intro hx
    rw [Submodule.mem_span_range_iff_exists_fun ℤ] at hx
    obtain ⟨c, hc⟩ := hx
    have h2 : (∑ j, c j • (fun i => (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℝ)))
        = fun i => (c i : ℝ) := by
      rw [Finset.sum_congr rfl (fun j _ => by rw [bwLocal809_col_one_eq_single j]), bwLocal809_sum_zsmul_single c]
    exact ⟨c, by rw [← hc, h2]⟩
  · rintro ⟨v, rfl⟩
    have h1 : (∑ j, v j • (fun i => (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℝ)))
        = fun i => (v i : ℝ) := by
      rw [Finset.sum_congr rfl (fun j _ => by rw [bwLocal809_col_one_eq_single j]), bwLocal809_sum_zsmul_single v]
    rw [← h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.smulSet_unitBall_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

/-- The dilation by `t > 0` of the unit ball `{y | F y ≤ 1}` of a nonnegative, absolutely
homogeneous function `F` is the ball `{x | F x ≤ t}` of radius `t`.  (Stated with
`Work.BW.smulSet` to avoid the `Pointwise` scoped notation.) -/
theorem smulSet_unitBall_eq {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : Work.BW.IsLatticeNorm F) {t : ℝ}
    (ht : 0 < t) :
    Work.BW.smulSet t {y : Fin n → ℝ | F y ≤ 1} = {x : Fin n → ℝ | F x ≤ t} := by
  ext x
  rw [Work.BW.mem_smulSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change F (t • y) ≤ t
    rw [hF.smul, abs_of_pos ht]
    have hy' : F y ≤ 1 := hy
    nlinarith [hy', le_of_lt ht, hF.nonneg y]
  · intro hx
    refine ⟨t⁻¹ • x, ?_, ?_⟩
    · change F (t⁻¹ • x) ≤ 1
      rw [hF.smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
      simpa using hx
    · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.succSetL_notMem_of_nonpos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

/-- No level `t ≤ 0` qualifies in the definition of `succMinL F j` when `1 ≤ j`: the lattice points
of `F`-norm `≤ t ≤ 0` are all `0` (by nonnegativity together with `F x = 0 → x = 0`), so their real
span is trivial and has dimension `0 < j`. -/
theorem succSetL_notMem_of_nonpos {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : Work.BW.IsLatticeNorm F)
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ≤ 0) :
    ¬ (j ≤ Module.finrank ℝ (Submodule.span ℝ {x : Fin n → ℝ |
        (∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)) ∧ F x ≤ t})) := by
  intro hmem
  have hsub : {x : Fin n → ℝ | (∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)) ∧ F x ≤ t} ⊆ {0} := by
    rintro x ⟨-, hx⟩
    have hx0 : F x = 0 := le_antisymm (le_trans hx ht) (hF.nonneg x)
    simp [(hF.eq_zero x).mp hx0]
  have hbot : Submodule.span ℝ {x : Fin n → ℝ |
      (∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)) ∧ F x ≤ t} = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [Submodule.span_le]
    exact hsub
  rw [hbot, finrank_bot] at hmem
  omega

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.succMinL_eq_succMinBody -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open Matrix
open scoped Pointwise

/-- The lattice `ℤⁿ`, realised as `Work.BW.latOf 1` (the `ℤ`-span of the standard basis vectors
of `ℝⁿ`), coincides with the set of integer vectors.  Pointwise form: `mem_latOf_one`. -/
private lemma bwLocal812_latOf_one_coe {n : ℕ} :
    ((Work.BW.latOf (1 : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℝ)) : Set (Fin n → ℝ))
      = {x : Fin n → ℝ | ∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)} :=
  Set.ext fun x => mem_latOf_one x

/-- The `Pointwise` form (the one occurring in `Work.BW.succMinBody`) of
`Work.BW.Minkowski2.smulSet_unitBall_eq`: the dilation by `t > 0` of the unit ball
`{y | F y ≤ 1}` of an absolutely homogeneous function `F` is the ball `{x | F x ≤ t}`. -/
private lemma bwLocal812_smul_unitBall_eq {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : Work.BW.IsLatticeNorm F) {t : ℝ}
    (ht : 0 < t) : t • {y : Fin n → ℝ | F y ≤ 1} = {x : Fin n → ℝ | F x ≤ t} :=
  (Work.BW.smulSet_eq t {y : Fin n → ℝ | F y ≤ 1}).symm.trans (smulSet_unitBall_eq F hF ht)

/-- The successive minima of the lattice `ℤⁿ` with respect to the unit ball `{y | F y ≤ 1}` of a
lattice norm `F` (`Work.BW.IsLatticeNorm`, so `F` is nonnegative, absolutely homogeneous, vanishes
only at `0` and has finite sublevel sets on `ℤⁿ`) coincide with `Work.BW.succMinL F`, the infimum of
the levels `t` for which the lattice points of `F`-norm `≤ t` span a subspace of dimension `≥ j`.

Indeed `{x | F x ≤ t} = t • {y | F y ≤ 1}` for `t > 0` by homogeneity, and for `1 ≤ j` a level
`t ≤ 0` never qualifies (only `0` has `F`-norm `≤ t`, so the span is trivial), which is exactly why
the extra condition `0 < λ` in `Work.BW.succMinBody` is harmless. -/
theorem succMinL_eq_succMinBody {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : Work.BW.IsLatticeNorm F)
    {j : ℕ} (hj : 1 ≤ j) :
    Work.BW.succMinL F j =
      Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin n) (Fin n) ℤ))
        {y : Fin n → ℝ | F y ≤ 1} j := by
  unfold Work.BW.succMinL Work.BW.succMinBody
  have hset : ∀ {t : ℝ}, 0 < t →
      ((Work.BW.latOf (1 : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℝ)) : Set (Fin n → ℝ))
        ∩ (t • {y : Fin n → ℝ | F y ≤ 1})
      = {x : Fin n → ℝ | (∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)) ∧ F x ≤ t} := by
    intro t ht
    rw [bwLocal812_latOf_one_coe, bwLocal812_smul_unitBall_eq F hF ht]
    ext x
    simp
  congr 1
  ext t
  constructor
  · intro ht
    change j ≤ Module.finrank ℝ (Submodule.span ℝ {x : Fin n → ℝ |
      (∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)) ∧ F x ≤ t}) at ht
    have htpos : 0 < t := by
      by_contra h
      exact succSetL_notMem_of_nonpos F hF hj (not_lt.mp h) ht
    refine ⟨htpos, ?_⟩
    rw [hset htpos]
    exact ht
  · rintro ⟨htpos, ht⟩
    rw [hset htpos] at ht
    exact ht

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.wNorm_bound_of_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open MeasureTheory

/-- `wNorm A c` is continuous. -/
private lemma bwLocal813_continuous_wNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℝ) :
    Continuous (Work.BW.wNorm A c) := by
  have hw : Work.BW.wNorm A c = fun y : Fin n → ℝ =>
      ∑ i : Fin n, c i * |(A.map (Int.castRingHom ℝ)).mulVec y i| := rfl
  rw [hw]
  have hM : Continuous fun y : Fin n → ℝ => (A.map (Int.castRingHom ℝ)).mulVec y :=
    (Matrix.toLin' (A.map (Int.castRingHom ℝ))).continuous_of_finiteDimensional
  refine continuous_finset_sum _ (fun i _ => ?_)
  exact continuous_const.mul (continuous_abs.comp ((continuous_apply i).comp hM))

/-- **Minkowski's second inequality for the weighted `ℓ¹` body**, conditional on the general
Minkowski second-theorem input `hint` (for the standard lattice `ℤᵈ`).

Let `A : Matrix (Fin n) (Fin n) ℤ` have `det A ≠ 0` and let `c : Fin n → ℝ` be positive. The
lattice `A ℤⁿ` has covolume `|det A|`, and the weighted `ℓ¹` body `{x | ∑ᵢ cᵢ |xᵢ| ≤ 1}` has
volume `2^n / (n! ∏ᵢ cᵢ)` (`Work.BW.vol_wl1_ball`); pulling the body back along `A` (change of
variables, `Real.map_matrix_volume_pi_eq_smul_volume_pi`) gives the body
`{y | ∑ᵢ cᵢ |(A y)ᵢ| ≤ 1} = {y | Work.BW.wNorm A c y ≤ 1}`, of volume
`2^n / (n! ∏ᵢ cᵢ |det A|)`. Minkowski's second inequality `λ₁⋯λₙ · vol ≤ 2^n` therefore reads
`∏ⱼ λⱼ ≤ n! · |det A| · ∏ᵢ cᵢ`, where `λⱼ` is the `j`-th successive minimum of the lattice `ℤⁿ`
with respect to the body `{y | Work.BW.wNorm A c y ≤ 1}`, i.e. `Work.BW.succMinL (wNorm A c) j`
(identified with `Work.BW.succMinBody (latOf 1)` by `succMinL_eq_succMinBody`). -/
theorem wNorm_bound_of_int
    (hint : ∀ (d : ℕ) (K : Set (Fin d → ℝ)), Convex ℝ K → (∀ x ∈ K, -x ∈ K) → IsClosed K →
      Bornology.IsBounded K → (interior K).Nonempty →
      (∏ j : Fin d, Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (j.1 + 1))
        * MeasureTheory.volume.real K ≤ 2 ^ d)
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) :
    ∏ j : Fin n, Work.BW.succMinL (Work.BW.wNorm A c) (j.1 + 1) ≤
      (n.factorial : ℝ) * |((A.det : ℤ) : ℝ)| * ∏ i, c i := by
  have hF : Work.BW.IsLatticeNorm (Work.BW.wNorm A c) :=
    Work.BW.basisRed_wNorm_isLatticeNorm A hA c hc
  have hcont : Continuous (Work.BW.wNorm A c) := bwLocal813_continuous_wNorm A c
  set K : Set (Fin n → ℝ) := {y | Work.BW.wNorm A c y ≤ 1} with hK
  set P : ℝ := ∏ j : Fin n, Work.BW.succMinL (Work.BW.wNorm A c) (j.1 + 1) with hP
  set D : ℝ := (n.factorial : ℝ) * (∏ i, c i) * |((A.det : ℤ) : ℝ)| with hD
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    simp only [hK, Set.mem_setOf_eq] at hx hy ⊢
    have h1 : Work.BW.wNorm A c (a • x + b • y)
        ≤ Work.BW.wNorm A c (a • x) + Work.BW.wNorm A c (b • y) := hF.add_le _ _
    have h2 : Work.BW.wNorm A c (a • x) = a * Work.BW.wNorm A c x := by
      rw [hF.smul, abs_of_nonneg ha]
    have h3 : Work.BW.wNorm A c (b • y) = b * Work.BW.wNorm A c y := by
      rw [hF.smul, abs_of_nonneg hb]
    nlinarith [h1, h2, h3, hx, hy, hab]
  have hKsym : ∀ x ∈ K, -x ∈ K := by
    intro x hx
    simp only [hK, Set.mem_setOf_eq] at hx ⊢
    have h : Work.BW.wNorm A c (-x) = Work.BW.wNorm A c x := by simpa using hF.smul (-1) x
    rw [h]; exact hx
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_le hcont continuous_const
  have hKbd : Bornology.IsBounded K := by
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin n → ℝ, δ * ‖x‖ ≤ Work.BW.wNorm A c x := by
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨1, one_pos, fun x => ?_⟩
        have hx0 : x = 0 := Subsingleton.elim x 0
        subst hx0
        rw [(hF.eq_zero 0).mpr rfl]
        simp
      · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        have hcomp : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
        have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
          NormedSpace.sphere_nonempty.mpr (by norm_num)
        obtain ⟨δ, hδpos, hδle⟩ := hcomp.exists_forall_le' hcont.continuousOn (a := 0)
          (by
            intro b hb
            have hb' : ‖b‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hb
            exact lt_of_le_of_ne (hF.nonneg b) (fun h0 => by
              have hb0 : b = 0 := (hF.eq_zero b).mp h0.symm
              rw [hb0, norm_zero] at hb'
              exact one_ne_zero hb'.symm))
        refine ⟨δ, hδpos, fun x => ?_⟩
        rcases eq_or_ne x 0 with hx0 | hxne
        · subst hx0
          rw [(hF.eq_zero 0).mpr rfl]
          simp
        · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
          have hmem : (‖x‖⁻¹) • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx]
          have hle := hδle _ hmem
          rw [hF.smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hle
          have hstep := mul_le_mul_of_nonneg_left hle (le_of_lt (norm_pos_iff.mpr hxne))
          rw [← mul_assoc, mul_inv_cancel₀ hnx, one_mul] at hstep
          rw [mul_comm δ ‖x‖]
          exact hstep
    obtain ⟨δ, hδpos, hδbound⟩ := hδ
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨δ⁻¹, fun x hx => ?_⟩
    simp only [hK, Set.mem_setOf_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, inv_eq_one_div, le_div_iff₀ hδpos]
    linarith [hδbound x, hx]
  have hKi : (interior K).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hK]
    refine interior_maximal (t := {y : Fin n → ℝ | Work.BW.wNorm A c y < 1}) (fun y hy => ?_)
      (isOpen_lt hcont continuous_const) ?_
    · exact le_of_lt (by simpa using hy)
    · show Work.BW.wNorm A c 0 < 1
      rw [(hF.eq_zero 0).mpr rfl]
      norm_num
  have hB := hint n K hKconv hKsym hKcl hKbd hKi
  have hvol : volume.real K = 2 ^ n / D := by
    rw [hK, volume_wNorm_ball A hA c hc, hD]
  have hid : ∀ j : Fin n, Work.BW.succMinL (Work.BW.wNorm A c) (j.1 + 1) =
      Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin n) (Fin n) ℤ)) K (j.1 + 1) :=
    fun j => succMinL_eq_succMinBody (Work.BW.wNorm A c) hF (by omega)
  have hmain : P * (2 ^ n / D) ≤ 2 ^ n := by
    have h1 : P = ∏ j : Fin n,
        Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin n) (Fin n) ℤ)) K (j.1 + 1) := by
      rw [hP]
      exact Finset.prod_congr rfl (fun j _ => hid j)
    rw [h1, ← hvol]
    exact hB
  have hDpos : 0 < D := by
    rw [hD]
    refine mul_pos (mul_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))
      (by exact Finset.prod_pos (fun i _ => hc i))) ?_
    · exact abs_pos.mpr (by exact_mod_cast hA)
  have hfin : P ≤ D := by
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hstep := mul_le_mul_of_nonneg_right hmain (by positivity : (0 : ℝ) ≤ D / 2 ^ n)
    have hleft : P * (2 ^ n / D) * (D / 2 ^ n) = P := by
      field_simp
    have hright : 2 ^ n * (D / 2 ^ n) = D := by
      field_simp
    rwa [hleft, hright] at hstep
  have hgoal : (n.factorial : ℝ) * |((A.det : ℤ) : ℝ)| * ∏ i, c i = D := by
    rw [hD]; ring
  rw [hgoal]
  exact hfin

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.succMinBody_pos -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

/-- The `j`-th successive minimum is nonnegative: it is the infimum of a set of positive reals. -/
theorem succMinBody_nonneg' {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    (j : ℕ) : 0 ≤ Work.BW.succMinBody Λ K j :=
  Real.sInf_nonneg (fun _ hx => le_of_lt hx.1)

/-- The standard basis vector `stdVec i` is nonzero. -/
theorem stdVec_ne_zero {d : ℕ} (i : Fin d) : Work.BW.stdVec i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [Work.BW.stdVec] at this

/-- Assuming the standard basis vectors `eᵢ` all lie in `succMinBody Λ K (i+1) • K`
(the successive minima are realised by the `eᵢ`), every successive minimum is positive. -/
theorem succMinBody_pos {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    (hreal : ∀ i : Fin d,
      Work.BW.stdVec i ∈ Work.BW.smulSet (Work.BW.succMinBody Λ K (i.1 + 1)) K)
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) : 0 < Work.BW.succMinBody Λ K j := by
  have hnn : 0 ≤ Work.BW.succMinBody Λ K j := succMinBody_nonneg' Λ K j
  by_contra hcon
  have hzero : Work.BW.succMinBody Λ K j = 0 := le_antisymm (not_lt.mp hcon) hnn
  -- the index `i = j - 1` is a valid `Fin d`
  have hlt : j - 1 < d := by omega
  have hmem := hreal ⟨j - 1, hlt⟩
  have hidx : ((⟨j - 1, hlt⟩ : Fin d) : ℕ) + 1 = j := by simp; omega
  rw [hidx] at hmem
  obtain ⟨a, _ha, haeq⟩ := hmem
  have hz : Work.BW.stdVec (⟨j - 1, hlt⟩ : Fin d) = 0 := by
    rw [haeq, hzero, zero_smul]
  exact stdVec_ne_zero ⟨j - 1, hlt⟩ hz

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.succMinBody_mono -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Monotonicity of the successive minima `succMinBody` in the index

`Work.BW.succMinBody Λ K j` is the `j`-th successive minimum of the lattice `Λ ⊆ ℝᵈ` with
respect to the body `K`; it is the infimum of the positive levels `λ` for which the `ℝ`-span of
the lattice points of `Λ ∩ λ • K` has dimension at least `j`.

Enlarging `j` shrinks the set of admissible levels, so the infimum can only increase. This file
proves `succMinBody Λ K i ≤ succMinBody Λ K j` for `i ≤ j`, under the only extra hypothesis that
the level `succMinBody Λ K j` does not vanish (so that the defining set is nonempty; the empty
case is handled by `Real.sInf_empty`).  No convexity or symmetry of `K` is needed.
-/

namespace Work.BW.Minkowski2

open scoped Pointwise

theorem succMinBody_mono {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    {i j : ℕ} (hij : i ≤ j) (hj : Work.BW.succMinBody Λ K j ≠ 0) :
    Work.BW.succMinBody Λ K i ≤ Work.BW.succMinBody Λ K j := by
  -- Enlarging the index shrinks the defining set of admissible levels.
  have hsub : {lam : ℝ | 0 < lam ∧ j ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lam • K)))}
      ⊆ {lam : ℝ | 0 < lam ∧ i ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lam • K)))} :=
    fun lam h => ⟨h.1, le_trans hij h.2⟩
  -- The hypothesis `succMinBody Λ K j ≠ 0` forces the defining set to be nonempty.
  have hne : ({lam : ℝ | 0 < lam ∧ j ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lam • K)))} : Set ℝ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    exact hj (by unfold Work.BW.succMinBody; rw [hempty, Real.sInf_empty])
  -- Every admissible level is positive, hence the defining set is bounded below by `0`.
  have hbdd : BddBelow ({lam : ℝ | 0 < lam ∧ i ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lam • K)))} : Set ℝ) :=
    ⟨0, fun l hl => le_of_lt hl.1⟩
  unfold Work.BW.succMinBody
  exact csInf_le_csInf hbdd hne hsub

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.vol_preimage_transZ -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open MeasureTheory Matrix

/-- The determinant of `Work.BW.transZ z` is the determinant of the matrix with rows `z j`. -/
theorem det_transZ {d : ℕ} (z : Fin d → Fin d → ℝ) :
    LinearMap.det (Work.BW.transZ z) = (Matrix.of (fun i j => z j i)).det := by
  rw [Work.BW.transZ, ← Matrix.toLin'_apply', LinearMap.det_toLin']

/-- The change of variables formula for `Work.BW.transZ z`: the Lebesgue measure of the
preimage of a set is the measure of the set divided by `|det|`. -/
theorem vol_preimage_transZ {d : ℕ} (z : Fin d → Fin d → ℝ)
    (hz : (Matrix.of (fun i j => z j i)).det ≠ 0) (S : Set (Fin d → ℝ)) :
    MeasureTheory.volume.real (Work.BW.transZ z ⁻¹' S)
      = MeasureTheory.volume.real S / |(Matrix.of (fun i j => z j i)).det| := by
  have hdet : LinearMap.det (Work.BW.transZ z) = (Matrix.of (fun i j => z j i)).det :=
    det_transZ z
  have hmain := Measure.addHaar_preimage_linearMap (MeasureTheory.volume : Measure (Fin d → ℝ))
    (f := Work.BW.transZ z) (by rw [hdet]; exact hz) S
  rw [Measure.real_def, Measure.real_def, hmain, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, div_eq_mul_inv, mul_comm]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.gauge_isLatticeNorm -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The gauge of a symmetric convex body is a lattice norm

For a convex set `K ⊆ ℝᵈ` which is symmetric (`x ∈ K → -x ∈ K`), bounded and has nonempty
interior, the Minkowski functional `gauge K` is a norm on `ℝᵈ`, and its sublevel sets contain only
finitely many points of `ℤᵈ`.  This is exactly `Work.BW.IsLatticeNorm (gauge K)`, the hypothesis
under which the successive-minimum machinery of `Submission/Work/BW/basisRed_defs.lean` applies.

The five fields of `Work.BW.IsLatticeNorm` are Mathlib's gauge lemmas:

* positivity and subadditivity: `gauge_nonneg` and `gauge_add_le`;
* `gauge K x = 0 ↔ x = 0`: `gauge_eq_zero`, for which `K` must be absorbent (it is a neighbourhood
  of `0`, because `0 ∈ interior K`) and von Neumann bounded (equivalent to `Bornology.IsBounded`);
* absolute homogeneity: `gauge_smul_of_nonneg` handles the factor `|t| ≥ 0` and the symmetry of `K`
  turns `-|t| • x` into `|t| • x` via `gauge_neg`;
* finiteness of the sublevel sets on `ℤᵈ`: `le_gauge_of_subset_closedBall` bounds `‖x‖` by
  `t * R ≤ max (t * R) 0` on `{x | gauge K x ≤ t}` whenever `K ⊆ closedBall 0 R`, so each
  coordinate of an integer point of the sublevel set lies in the finite interval
  `[-(⌈max (t*R) 0⌉), ⌈max (t*R) 0⌉]`.
-/

namespace Work.BW.Minkowski2

open scoped Pointwise

/-- A convex symmetric set with nonempty interior contains `0` in its interior: `0` is the midpoint
of a point `y` of the interior with its negative `-y ∈ K`. -/
theorem zero_mem_interior_of_convex_symm {d : ℕ} {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKi : (interior K).Nonempty) :
    (0 : Fin d → ℝ) ∈ interior K := by
  obtain ⟨y, hy⟩ := hKi
  have hyK : y ∈ K := interior_subset hy
  have hnegyK : -y ∈ K := hsym y hyK
  have h := hKc.combo_interior_self_mem_interior hy hnegyK (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rwa [hzero] at h

/-- A convex symmetric set with nonempty interior is absorbent: it is a neighbourhood of `0`. -/
theorem absorbent_of_convex_symm {d : ℕ} {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKi : (interior K).Nonempty) : Absorbent ℝ K :=
  absorbent_nhds_zero
    (Filter.mem_of_superset (isOpen_interior.mem_nhds (zero_mem_interior_of_convex_symm hKc hsym hKi))
      interior_subset)

/-- Only finitely many integer vectors of `ℤᵈ` lie in a bounded subset of `ℝᵈ`. -/
theorem finite_intVecs_of_isBounded {d : ℕ} {S : Set (Fin d → ℝ)} (hS : Bornology.IsBounded S) :
    {v : Fin d → ℤ | (fun i => (v i : ℝ)) ∈ S}.Finite := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  refine (Set.Finite.pi'
    (t := fun _ : Fin d => Set.Icc (-⌈max C 0⌉) ⌈max C 0⌉)
    (fun _ => Set.finite_Icc _ _)).subset ?_
  intro v hv i
  have hnorm : ‖(fun i => (v i : ℝ))‖ ≤ max C 0 := le_trans (hC _ hv) (le_max_left _ _)
  have habs : |(v i : ℝ)| ≤ max C 0 := by
    have h1 : ‖((v i : ℝ))‖ ≤ ‖(fun i => (v i : ℝ))‖ :=
      norm_le_pi_norm (fun i => (v i : ℝ)) i
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 hnorm
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  have hceil : max C 0 ≤ ((⌈max C 0⌉ : ℤ) : ℝ) := Int.le_ceil _
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · have h3 : (((-⌈max C 0⌉ : ℤ)) : ℝ) ≤ ((v i : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp h3
  · exact Int.cast_le.mp (le_trans hhigh hceil)

theorem gauge_isLatticeNorm {d : ℕ} (K : Set (Fin d → ℝ)) (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKbd : Bornology.IsBounded K) (hKi : (interior K).Nonempty) :
    Work.BW.IsLatticeNorm (gauge K) := by
  have habs : Absorbent ℝ K := absorbent_of_convex_symm hKc hsym hKi
  have hbdd : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_of_isBounded ℝ hKbd
  refine ⟨fun x => gauge_nonneg x, fun x => gauge_eq_zero habs hbdd, ?_, ?_, ?_⟩
  · intro t x
    rcases le_or_gt 0 t with ht | ht
    · rw [gauge_smul_of_nonneg ht x, smul_eq_mul, abs_of_nonneg ht]
    · have htx : t • x = -((|t|) • x) := by rw [← neg_smul, abs_of_neg ht, neg_neg]
      rw [htx, gauge_neg hsym, gauge_smul_of_nonneg (abs_nonneg t) x, smul_eq_mul]
  · intro x y
    exact gauge_add_le hKc habs x y
  · intro t
    obtain ⟨R, hRpos, hRK⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall 0 R := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hKbd
      refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hC x hx) (le_max_left C 1)
    have hbd : ∀ x : Fin d → ℝ, gauge K x ≤ t → ‖x‖ ≤ t * R := by
      intro x hx
      have h1 : ‖x‖ / R ≤ gauge K x :=
        le_gauge_of_subset_closedBall (s := K) (r := R) (x := x) habs hRpos.le hRK
      have h2 : ‖x‖ / R ≤ t := le_trans h1 hx
      rwa [div_le_iff₀ hRpos] at h2
    refine (finite_intVecs_of_isBounded (S := {x : Fin d → ℝ | gauge K x ≤ t}) ?_).subset ?_
    · refine (isBounded_iff_forall_norm_le).mpr ⟨max (t * R) 0, fun x hx => ?_⟩
      exact le_trans (hbd x hx) (le_max_left _ _)
    · intro v hv
      exact hv

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.exists_min_vecs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Existence of linearly independent lattice vectors realising the successive minima

For a convex, symmetric, closed, bounded body `K ⊆ ℝᵈ` with nonempty interior there are integer
vectors `v 0, …, v (d-1)`, `ℝ`-linearly independent, with `v i ∈ λ_{i+1} • K`, where `λ_{i+1}` is
the `(i+1)`-st successive minimum `Work.BW.succMinBody (latOf 1) K (i+1)`.

The argument identifies `K` with the unit ball `{y | gauge K y ≤ 1}` of the Minkowski functional
of `K` (`gauge_le_one_iff_mem_closure`), transports the successive minima along
`succMinL_eq_succMinBody`, and applies the greedy construction `Work.BW.basisRed_exists_indep`,
which produces an `ℝ`-independent family of lattice vectors whose `gauge K`-values are bounded by
the successive minima.
-/

namespace Work.BW.Minkowski2

open scoped Topology

theorem exists_min_vecs {d : ℕ} (K : Set (Fin d → ℝ)) (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKcl : IsClosed K) (hKbd : Bornology.IsBounded K)
    (hKi : (interior K).Nonempty) :
    ∃ v : Fin d → Fin d → ℤ, LinearIndependent ℝ (fun i => fun j => ((v i j : ℤ) : ℝ)) ∧
      ∀ i : Fin d, (fun j => ((v i j : ℤ) : ℝ)) ∈
        Work.BW.smulSet (Work.BW.succMinBody (Work.BW.latOf 1) K (i.1 + 1)) K := by
  classical
  set F : (Fin d → ℝ) → ℝ := gauge K with hFdef
  -- `K` is a neighbourhood of `0`, hence `{gauge K ≤ 1} = closure K = K`
  have h0int : (0 : Fin d → ℝ) ∈ interior K := zero_mem_interior_of_convex_symm hKc hsym hKi
  have hKnbhd : K ∈ 𝓝 (0 : Fin d → ℝ) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds h0int) interior_subset
  have hlevel : {y : Fin d → ℝ | F y ≤ 1} = K := by
    rw [hFdef]
    ext x
    change gauge K x ≤ 1 ↔ x ∈ K
    rw [gauge_le_one_iff_mem_closure hKc hKnbhd, hKcl.closure_eq]
  have hlevelK : K = {y : Fin d → ℝ | F y ≤ 1} := hlevel.symm
  -- `gauge K` is a lattice norm
  have hF : Work.BW.IsLatticeNorm F := by
    rw [hFdef]
    exact gauge_isLatticeNorm K hKc hsym hKbd hKi
  obtain ⟨u, huind, hubd⟩ := Work.BW.basisRed_exists_indep hF
  refine ⟨u, huind, fun i => ?_⟩
  -- the successive minima agree
  have h1 : Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (i.1 + 1)
      = Work.BW.succMinL F (i.1 + 1) := by
    rw [hlevelK]
    exact (succMinL_eq_succMinBody F hF (Nat.succ_le_succ (Nat.zero_le i.1))).symm
  have hne : Work.BW.castVec (u i) ≠ 0 := huind.ne_zero i
  have hFne : F (Work.BW.castVec (u i)) ≠ 0 := fun h0 => hne ((hF.eq_zero _).mp h0)
  have hpos : 0 < F (Work.BW.castVec (u i)) :=
    lt_of_le_of_ne (hF.nonneg _) (Ne.symm hFne)
  have hge : F (Work.BW.castVec (u i))
      ≤ Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (i.1 + 1) := by
    rw [h1]; exact hubd i
  have hlampos : 0 < Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (i.1 + 1) :=
    lt_of_lt_of_le hpos hge
  rw [hlevelK] at hlampos hge
  rw [hlevelK, smulSet_unitBall_eq F hF hlampos]
  exact hge

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.isAddFundamentalDomain_comap -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Preimage of a fundamental domain under an injective endomorphism

Let `T : ℝᵈ → ℝᵈ` be an injective (hence bijective) `ℝ`-linear endomorphism and let
`D ⊆ ℝᵈ` be a fundamental domain for the standard lattice `ℤᵈ = latOf 1`.  Then

* `T ⁻¹' D` is a fundamental domain for the pullback lattice `T ⁻¹' ℤᵈ` (the `comap` of
  `latOf 1` along `T`), with respect to Lebesgue measure, and
* that pullback lattice is countable (it is a discrete `ℤ`-lattice, being the image of `ℤᵈ`
  under the linear bijection `T⁻¹`).

The proof is a direct application of `MeasureTheory.IsAddFundamentalDomain.preimage_of_equiv`:
`T` is quasi-measure-preserving for Lebesgue measure (it has nonzero determinant), and the
inverse of `T` gives a bijection between `ℤᵈ` and `T ⁻¹' ℤᵈ` which is compatible with the
translations.  The countability is then transferred along the same bijection.
-/

namespace Work.BW.Minkowski2

open MeasureTheory Matrix Module

/-- `Work.BW.latOf 1` is the `ℤ`-span of the standard basis of `ℝᵈ`. -/
lemma latOf_one_eq_span_basisFun {d : ℕ} :
    Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))
      = Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ) := by
  have hfun : (fun j : Fin d => fun i => (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℝ))
      = ⇑(Pi.basisFun ℝ (Fin d)) := by
    funext j i
    rw [Pi.basisFun_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  rw [Work.BW.latOf, hfun]

theorem isAddFundamentalDomain_comap {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hT : Function.Injective T) :
    MeasureTheory.IsAddFundamentalDomain
        ((Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)).comap (T.restrictScalars ℤ)).toAddSubgroup
        (T ⁻¹' ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) MeasureTheory.volume
      ∧ Countable ((Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)).comap (T.restrictScalars ℤ)) := by
  classical
  -- The standard lattice is the `ℤ`-span of the standard basis.
  have hspan := latOf_one_eq_span_basisFun (d := d)
  -- The standard fundamental domain is a fundamental domain for `ℤᵈ`.
  have fund : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) volume :=
    ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin d)) volume
  -- `T` as a linear equivalence (it is an injective endomorphism of a finite dimensional space).
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofInjectiveEndo T hT
  have hdet : LinearMap.det T ≠ 0 := (LinearEquiv.isUnit_det' e).ne_zero
  have hqmp : Measure.QuasiMeasurePreserving (⇑T) volume volume :=
    Measure.LinearMap.quasiMeasurePreserving volume T hdet
  have hsymm : ∀ x : Fin d → ℝ, T (e.symm x) = x := fun x => by
    change (e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (e.symm x) = x
    simp
  -- The inverse of `T` identifies `ℤᵈ` with `T ⁻¹' ℤᵈ`.
  let ee : (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup →
      ((Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)).comap (T.restrictScalars ℤ)).toAddSubgroup :=
    fun g => ⟨e.symm (g : Fin d → ℝ), by
      change T (e.symm (g : Fin d → ℝ)) ∈ Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)
      rw [hsymm (g : Fin d → ℝ)]
      exact hspan ▸ g.2⟩
  have hbij : Function.Bijective ee := by
    constructor
    · intro a b hab
      have h : e.symm (a : Fin d → ℝ) = e.symm (b : Fin d → ℝ) := by
        have := congrArg Subtype.val hab
        simpa only [ee] using this
      exact Subtype.ext (e.symm.injective h)
    · intro h
      refine ⟨⟨e (h : Fin d → ℝ), ?_⟩, ?_⟩
      · show e (h : Fin d → ℝ) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))
        exact hspan.symm ▸ h.2
      · ext
        dsimp only [ee]
        simp
  -- The bijection is compatible with the translations.
  have hef : ∀ g : (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup,
      Function.Semiconj (⇑T) (fun x => ee g +ᵥ x) (fun x => g +ᵥ x) := by
    intro g x
    dsimp only [Function.Semiconj]
    rw [AddSubgroup.vadd_def, AddSubgroup.vadd_def, vadd_eq_add, vadd_eq_add, map_add]
    rw [show T (ee g : Fin d → ℝ) = (g : Fin d → ℝ) by
      dsimp only [ee]
      exact hsymm (g : Fin d → ℝ)]
  constructor
  · exact fund.preimage_of_equiv (f := ⇑T) hqmp (e := ee) hbij hef
  · have hG : Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup :=
      inferInstanceAs (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))))
    exact (Equiv.countable_iff (Equiv.ofBijective ee hbij)).mp hG

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.gauge_mem_interior -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The Minkowski functional and the interior of a dilated body

For `K ⊆ ℝᵈ` convex with `0 ∈ interior K` and `a > 0`, a point `z` lies in the interior of the
dilation `a • K` exactly when its Minkowski functional `gauge K z` is smaller than `a`.

This is the bridge between the successive-minimum bodies `succMinBody Λ K j • K` (which are
analysed in terms of `interior` in `Work.BW.Minkowski2.succMinBody_interior`) and the flag
hypothesis `gauge K z < λ` used in the aligned form of Minkowski's second theorem.
-/

namespace Work.BW.Minkowski2

open MeasureTheory
open scoped Pointwise

/-- `z` lies in the interior of `a • K` if and only if `gauge K z < a`. -/
theorem mem_interior_smulSet_iff_gauge_lt {d : ℕ} {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) {a : ℝ} (ha : 0 < a) (z : Fin d → ℝ) :
    z ∈ interior (Work.BW.smulSet a K) ↔ gauge K z < a := by
  have hnhds : K ∈ nhds (0 : Fin d → ℝ) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds h0) interior_subset
  have hnhds' : (a • K) ∈ nhds (0 : Fin d → ℝ) := by
    have h := (smul_mem_nhds_smul_iff₀ (c := a) (s := K) (x := (0 : Fin d → ℝ)) ha.ne').mpr hnhds
    rwa [smul_zero] at h
  rw [Work.BW.smulSet_eq]
  rw [show z ∈ interior (a • K) ↔ gauge (a • K) z < 1 from
    (gauge_lt_one_iff_mem_interior (Convex.smul hKc a) hnhds').symm]
  rw [gauge_smul_left_of_nonneg (s := K) (a := a) ha.le]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [inv_mul_lt_iff₀ ha, mul_one]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.succMinBody_comap_linearEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open scoped Pointwise

/-- The successive minima of a lattice with respect to a body are invariant under a linear
change of variables: pulling `Λ` back along a linear equivalence `e` and pulling the body `S`
back along `e` does not change `succMinBody`.

Indeed, `e` maps `ZLattice.comap ℝ Λ e.toLinearMap ∩ lam • (e ⁻¹' S)` bijectively onto
`Λ ∩ lam • S`, hence onto the spans, which therefore have the same `ℝ`-dimension. -/
lemma succMinBody_comap_linearEquiv {d : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (S : Set (Fin d → ℝ)) (j : ℕ) :
    Work.BW.succMinBody (ZLattice.comap ℝ Λ e.toLinearMap) (e ⁻¹' S) j
      = Work.BW.succMinBody Λ S j := by
  unfold Work.BW.succMinBody
  -- The pulled-back lattice is the preimage of `Λ`, so `∩ lam • (e ⁻¹' S)` is the preimage of
  -- `Λ ∩ lam • S` under `e`.
  have hpre : ∀ lam : ℝ, ((ZLattice.comap ℝ Λ e.toLinearMap : Set (Fin d → ℝ))
        ∩ (lam • (e ⁻¹' S))) = e ⁻¹' ((Λ : Set (Fin d → ℝ)) ∩ (lam • S)) := by
    intro lam
    ext x
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_inter_iff, ZLattice.coe_comap,
      Set.mem_preimage, Set.mem_smul_set, Set.mem_smul_set]
    constructor
    · rintro ⟨hxL, y, hyS, hyx⟩
      exact ⟨hxL, e y, hyS, by rw [← hyx, map_smul]⟩
    · rintro ⟨hxL, s, hsS, hsx⟩
      refine ⟨hxL, e.symm s, by simpa using hsS, ?_⟩
      apply e.injective
      rw [map_smul, e.apply_symm_apply, hsx]
  -- Hence the spans of these two sets are related by `e`, so they have equal dimension.
  have hfin : ∀ lam : ℝ,
      Module.finrank ℝ (Submodule.span ℝ ((ZLattice.comap ℝ Λ e.toLinearMap : Set (Fin d → ℝ))
          ∩ (lam • (e ⁻¹' S))))
        = Module.finrank ℝ (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lam • S))) := by
    intro lam
    have hmap : (Submodule.span ℝ (e ⁻¹' ((Λ : Set (Fin d → ℝ)) ∩ (lam • S)))).map
        (e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
        = Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lam • S)) := by
      rw [Submodule.map_span]
      congr 1
      exact Set.image_preimage_eq _ e.surjective
    rw [hpre lam, ← hmap, LinearEquiv.finrank_map_eq]
  -- The two defining sets of the `sInf` therefore coincide.
  congr 1
  ext lam
  simp only [Set.mem_ofPred_eq]
  rw [hfin lam]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.section_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for the section-map construction (`Work.BW.Minkowski2.section_maps`)

For `i : Fin d`, the linear map `Work.BW.Minkowski2.suf i : (Fin d → ℝ) → (Fin d → ℝ)` keeps the
coordinates `m ≥ i` and kills the coordinates `m < i`.  A point `x` is a "section" of a set `K`
above `s` when `suf i x = s`.
-/

namespace Work.BW.Minkowski2

variable {d : ℕ}

/-- The coordinate projection keeping the coordinates `m ≥ i` (and zeroing the others). -/
def suf (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := fun m => if i ≤ m then x m else 0
  map_add' x y := by
    ext m
    by_cases h : i ≤ m <;> simp [h]
  map_smul' c x := by
    ext m
    by_cases h : i ≤ m <;> simp [h]

@[simp] theorem suf_apply_of_le {i m : Fin d} (x : Fin d → ℝ) (h : i ≤ m) : suf i x m = x m := by
  simp [suf, h]

@[simp] theorem suf_apply_of_not_le {i m : Fin d} (x : Fin d → ℝ) (h : ¬ i ≤ m) :
    suf i x m = 0 := by
  simp [suf, h]

theorem suf_idem (i : Fin d) (x : Fin d → ℝ) : suf i (suf i x) = suf i x := by
  ext m
  by_cases h : i ≤ m <;> simp [h]

theorem mem_range_suf {i : Fin d} {s : Fin d → ℝ} (h : s ∈ Set.range (suf i)) : suf i s = s := by
  obtain ⟨x, rfl⟩ := h
  exact suf_idem i x

theorem suf_continuous (i : Fin d) : Continuous (suf i) :=
  LinearMap.continuous_of_finiteDimensional _

theorem suf_measurable (i : Fin d) : Measurable (suf i) := (suf_continuous i).measurable

theorem suf_eq_zero_iff {i : Fin d} {v : Fin d → ℝ} : suf i v = 0 ↔ ∀ m, i ≤ m → v m = 0 := by
  constructor
  · intro h m hm
    have := congrFun h m
    simpa [hm] using this
  · intro h
    ext m
    by_cases hm : i ≤ m
    · simpa [hm] using h m hm
    · simp [hm]

theorem suf_eq_iff {i : Fin d} {x y : Fin d → ℝ} : suf i x = suf i y ↔ ∀ m, i ≤ m → x m = y m := by
  constructor
  · intro h m hm
    have := congrFun h m
    simpa [hm] using this
  · intro h
    ext m
    by_cases hm : i ≤ m
    · simpa [hm] using h m hm
    · simp [hm]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.section_maps -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Section maps for a symmetric convex body

`Work.BW.Minkowski2.section_maps`: for a closed, bounded, symmetric convex body `K ⊆ ℝᵈ` with
nonempty interior, and each `i : Fin d`, there is a *measurable* map `c i` which keeps the
coordinates `m ≥ i`, depends only on those coordinates, maps `K` into `K` and its interior into
its interior.

For each suffix `s` one selects measurably a point of the section `{x ∈ K | suf i x = s}`, choosing
it inside a dilate `(1 - 1/(n+1)) • K` (hence in the interior of `K`) whenever the section meets
the interior.  The selection is obtained from a measurable selection theorem
(`exists_measurable_selection_aux`, a Kuratowski–Ryll-Nardzewski/Castaing-style greedy
construction) applied to a multifunction whose values are those sections.
-/

open Set Metric Filter
open scoped Topology Pointwise

namespace Work.BW.Minkowski2

variable {d : ℕ}

-- PLACEHOLDER (delegated)
theorem exists_measurable_selection_aux {α : Type*} [MeasurableSpace α] {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] [CompleteSpace E]
    (Φ : α → Set E) (hne : ∀ a, (Φ a).Nonempty) (hcl : ∀ a, IsClosed (Φ a))
    (hmeas : ∀ y : E, ∀ r : ℝ, 0 < r → MeasurableSet {a | ∃ x ∈ Φ a, dist x y < r}) :
    ∃ f : α → E, Measurable f ∧ ∀ a, f a ∈ Φ a := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℕ → E, DenseRange q :=
    ⟨TopologicalSpace.denseSeq E, TopologicalSpace.denseRange_denseSeq E⟩
  have hex : ∀ (g : α → E) (n : ℕ), (∀ a, ∃ x ∈ Φ a, dist (g a) x < (1 / 2 : ℝ) ^ n) →
      ∀ a, ∃ k : ℕ, (∃ x ∈ Φ a, dist x (q k) < (1 / 2 : ℝ) ^ (n + 1)) ∧
        dist (g a) (q k) < 2 * (1 / 2 : ℝ) ^ n := by
    intro g n hg a
    obtain ⟨x, hxΦ, hxg⟩ := hg a
    obtain ⟨k, hk⟩ := hq.exists_dist_lt x (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))
    refine ⟨k, ⟨x, hxΦ, hk⟩, ?_⟩
    have h2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := by rw [pow_succ]
    calc dist (g a) (q k) ≤ dist (g a) x + dist x (q k) := dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 1) := add_lt_add_of_lt_of_lt hxg hk
      _ = (1 / 2 : ℝ) ^ n * (1 + 1 / 2) := by rw [h2]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
            have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            nlinarith
  let step (g : α → E) (n : ℕ) (hg : ∀ a, ∃ x ∈ Φ a, dist (g a) x < (1 / 2 : ℝ) ^ n) : α → E :=
    fun a => q (Nat.find (hex g n hg a))
  have step_approx (g : α → E) (n : ℕ) (hg : ∀ a, ∃ x ∈ Φ a, dist (g a) x < (1 / 2 : ℝ) ^ n) :
      ∀ a, ∃ x ∈ Φ a, dist (step g n hg a) x < (1 / 2 : ℝ) ^ (n + 1) := by
    intro a
    obtain ⟨⟨x, hxΦ, hk⟩, -⟩ := Nat.find_spec (hex g n hg a)
    exact ⟨x, hxΦ, by rw [dist_comm]; exact hk⟩
  have step_dist (g : α → E) (n : ℕ) (hg : ∀ a, ∃ x ∈ Φ a, dist (g a) x < (1 / 2 : ℝ) ^ n) :
      ∀ a, dist (step g n hg a) (g a) < 2 * (1 / 2 : ℝ) ^ n := by
    intro a
    have h := (Nat.find_spec (hex g n hg a)).2
    rw [dist_comm]; exact h
  have step_meas (g : α → E) (n : ℕ) (hg : ∀ a, ∃ x ∈ Φ a, dist (g a) x < (1 / 2 : ℝ) ^ n)
      (hgm : Measurable g) : Measurable (step g n hg) := by
    have hm : ∀ k : ℕ, MeasurableSet {a : α | (∃ x ∈ Φ a,
        dist x (q k) < (1 / 2 : ℝ) ^ (n + 1)) ∧ dist (g a) (q k) < 2 * (1 / 2 : ℝ) ^ n} := by
      intro k
      have hQ : MeasurableSet {a : α | dist (g a) (q k) < 2 * (1 / 2 : ℝ) ^ n} :=
        measurableSet_lt (hgm.dist measurable_const) measurable_const
      exact (hmeas (q k) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)).inter hQ
    exact Measurable.find (p := fun k (a : α) => (∃ x ∈ Φ a,
        dist x (q k) < (1 / 2 : ℝ) ^ (n + 1)) ∧ dist (g a) (q k) < 2 * (1 / 2 : ℝ) ^ n)
      (f := fun k (_ : α) => q k) (fun k => measurable_const) hm (hex g n hg)
  have hinit : ∀ a : α, ∃ k : ℕ, ∃ x ∈ Φ a, dist x (q k) < 1 := by
    intro a
    obtain ⟨x, hx⟩ := hne a
    obtain ⟨k, hk⟩ := hq.exists_dist_lt x (by norm_num : (0 : ℝ) < 1)
    exact ⟨k, x, hx, hk⟩
  let g0 : α → E := fun a => q (Nat.find (hinit a))
  have g0_approx : ∀ a, ∃ x ∈ Φ a, dist (g0 a) x < (1 / 2 : ℝ) ^ 0 := by
    intro a
    obtain ⟨x, hx, hk⟩ := Nat.find_spec (hinit a)
    exact ⟨x, hx, by rw [dist_comm]; simpa using hk⟩
  have g0_meas : Measurable g0 :=
    Measurable.find (p := fun k (a : α) => ∃ x ∈ Φ a, dist x (q k) < 1)
      (f := fun k (_ : α) => q k) (fun k => measurable_const)
      (fun k => by simpa using hmeas (q k) 1 (by norm_num)) hinit
  let S : ℕ → Sort _ := fun n =>
    { f : α → E // (∀ a, ∃ x ∈ Φ a, dist (f a) x < (1 / 2 : ℝ) ^ n) ∧ Measurable f }
  have hS0 : S 0 := ⟨g0, g0_approx, g0_meas⟩
  let hSsucc : ∀ n, S n → S (n + 1) := fun n g =>
    ⟨step g.1 n g.2.1, step_approx g.1 n g.2.1, step_meas g.1 n g.2.1 g.2.2⟩
  let F : ∀ n, S n := Nat.rec hS0 hSsucc
  let f : ℕ → α → E := fun n => (F n).1
  have hf_approx : ∀ n a, ∃ x ∈ Φ a, dist (f n a) x < (1 / 2 : ℝ) ^ n := fun n => (F n).2.1
  have hf_meas : ∀ n, Measurable (f n) := fun n => (F n).2.2
  have hFsucc : ∀ n, F (n + 1) = hSsucc n (F n) := fun n => rfl
  have hSsucc_apply : ∀ (n : ℕ) (g : S n), (hSsucc n g).1 = step g.1 n g.2.1 := by
    intro n g
    dsimp only [hSsucc]
  have hf_step : ∀ n a, dist (f n a) (f (n + 1) a) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n a
    have hfeq : f (n + 1) = step (f n) n (hf_approx n) := by
      show (F (n + 1)).1 = step ((F n).1) n ((F n).2.1)
      rw [hFsucc n, hSsucc_apply]
    rw [hfeq, dist_comm]
    exact le_of_lt (step_dist (f n) n (hf_approx n) a)
  have hcauchy : ∀ a, CauchySeq (fun n => f n a) := fun a =>
    cauchySeq_of_le_geometric (r := 1 / 2) (C := 2) (by norm_num) (f := fun n => f n a)
      (fun n => hf_step n a)
  choose L hL using fun a => cauchySeq_tendsto_of_complete (hcauchy a)
  refine ⟨L, ?_, ?_⟩
  · exact measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hL)
  · intro a
    rw [← (hcl a).closure_eq]
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    have hp : Tendsto (fun n : ℕ => 8 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (8 : ℝ)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 8 * (1 / 2 : ℝ) ^ n < ε :=
      (hp.eventually (Iio_mem_nhds hε)).exists
    obtain ⟨x, hxΦ, hfx⟩ := hf_approx n a
    refine ⟨x, hxΦ, ?_⟩
    have hbd : dist (f n a) (L a) ≤ 2 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) :=
      dist_le_of_le_geometric_of_tendsto (r := 1 / 2) (C := 2) (by norm_num)
        (f := fun n => f n a) (fun n => hf_step n a) (hL a) n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hfive : dist (L a) x ≤ 2 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) + (1 / 2 : ℝ) ^ n := by
      calc dist (L a) x ≤ dist (L a) (f n a) + dist (f n a) x := dist_triangle _ _ _
        _ ≤ 2 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) + (1 / 2 : ℝ) ^ n :=
            add_le_add (by rwa [dist_comm] at hbd) (le_of_lt hfx)
    have hbound : 2 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) + (1 / 2 : ℝ) ^ n < ε := by
      have hone : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hone]
      have hfour : 2 * (1 / 2 : ℝ) ^ n / (1 / 2) = 4 * (1 / 2 : ℝ) ^ n := by ring
      rw [hfour]
      nlinarith [hn, hpos]
    exact lt_of_le_of_lt hfive hbound

theorem section_set_measurable_aux {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Continuous ⇑L)
    {C : Set (Fin d → ℝ)} (hC : IsClosed C) (hB : Bornology.IsBounded C) (y : Fin d → ℝ)
    {r : ℝ} (hr : 0 < r) :
    MeasurableSet {s : Fin d → ℝ | ∃ x ∈ C, L x = s ∧ dist x y < r} := by
  have hset : {s : Fin d → ℝ | ∃ x ∈ C, L x = s ∧ dist x y < r}
      = ⋃ k : ℕ, ⇑L '' (C ∩ closedBall y (r - 1 / ((k : ℝ) + 1))) := by
    ext s
    constructor
    · rintro ⟨x, hxC, rfl, hxy⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < r - dist x y :=
        exists_nat_one_div_lt (by linarith)
      exact mem_iUnion.mpr ⟨k, mem_image_of_mem L
        ⟨hxC, by rw [mem_closedBall]; linarith⟩⟩
    · intro hs
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.mp hs
      refine ⟨x, hx.1, rfl, ?_⟩
      have hk2 : dist x y ≤ r - 1 / ((k : ℝ) + 1) := hx.2
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  exact (((Metric.isCompact_iff_isClosed_bounded).mpr
    ⟨hC.inter Metric.isClosed_closedBall, hB.subset Set.inter_subset_left⟩).image hL).isClosed.measurableSet

/-- Elementary geometry of a convex set containing `0` in its interior. -/
theorem interior_smul_geometry_aux {d : ℕ} {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) :
    (∀ t : ℝ, 0 ≤ t → t < 1 → ∀ x ∈ K, t • x ∈ interior K) ∧
    (∀ x : Fin d → ℝ, x ∈ interior K → ∃ n : ℕ, ∃ y ∈ K,
      x = (1 - (1 : ℝ) / ((n : ℝ) + 1)) • y) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ a ∈ K, ∀ b ∈ interior K,
      (1 - t) • a + t • b ∈ interior K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht1 x hx
    have h := hKc.combo_interior_self_mem_interior h0 hx (a := 1 - t) (b := t)
      (by linarith) ht0 (by ring)
    simpa using h
  · intro x hx
    obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ K := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
      exact ⟨ε, hε, hball.trans interior_subset⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε / (‖x‖ + 1) :=
      exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / (‖x‖ + 1))
    refine ⟨k + 1, (1 + 1 / ((k : ℝ) + 1)) • x, ?_, ?_⟩
    · apply hεK
      rw [mem_ball]
      have hnorm : dist ((1 + 1 / ((k : ℝ) + 1)) • x) x = ‖x‖ / ((k : ℝ) + 1) := by
        have hsub : (1 + 1 / ((k : ℝ) + 1)) • x - (1 : ℝ) • x = (1 / ((k : ℝ) + 1)) • x := by
          rw [← sub_smul]
          congr 1
          ring
        rw [dist_eq_norm, show (1 + 1 / ((k : ℝ) + 1)) • x - x =
          (1 + 1 / ((k : ℝ) + 1)) • x - (1 : ℝ) • x from by rw [one_smul], hsub,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        ring
      rw [hnorm]
      have h1 : ‖x‖ / ((k : ℝ) + 1) < ε := by
        rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx0
        · rw [← hx0]; simpa using hε
        · calc ‖x‖ / ((k : ℝ) + 1) = ‖x‖ * (1 / ((k : ℝ) + 1)) := by rw [mul_one_div]
            _ < ‖x‖ * (ε / (‖x‖ + 1)) := by
                rw [mul_lt_mul_iff_of_pos_left hx0]
                simpa [one_div] using hk
            _ < ε := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
                nlinarith
      exact h1
    · rw [smul_smul]
      have hscal : (1 - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * (1 + 1 / ((k : ℝ) + 1)) = 1 := by
        push_cast
        field_simp
        ring
      rw [hscal, one_smul]
  · intro t ht0 ht1 a ha b hb
    have h := hKc.combo_self_interior_mem_interior ha hb (a := 1 - t) (b := t)
      (by linarith) ht0 (by ring)
    simpa using h

/-- If `K` is convex, symmetric about `0` and has nonempty interior, then `0` is interior. -/
theorem zero_mem_interior_of_symm {d : ℕ} {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKi : (interior K).Nonempty) :
    (0 : Fin d → ℝ) ∈ interior K := by
  obtain ⟨u, hu⟩ := hKi
  have h := hKc.combo_interior_self_mem_interior hu (hsym u (interior_subset hu))
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by
    rw [← smul_add, add_neg_cancel, smul_zero]
  rwa [hzero] at h

/-- Choose measurably a point with a prescribed suffix. -/
theorem exists_section_choice_aux {d : ℕ} (i : Fin d) {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (hKcl : IsClosed K) (hKbd : Bornology.IsBounded K) (h0 : (0 : Fin d → ℝ) ∈ interior K) :
    ∃ g : (Fin d → ℝ) → (Fin d → ℝ), Measurable g ∧
      (∀ s ∈ suf i '' K, g s ∈ K ∧ suf i (g s) = s) ∧
      (∀ s ∈ suf i '' interior K, g s ∈ interior K) ∧
      (∀ s ∈ Set.range (suf i), suf i (g s) = s) := by
  classical
  have hgeom1 : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ x ∈ K, t • x ∈ interior K :=
    (interior_smul_geometry_aux hKc h0).1
  have hgeom2 : ∀ x : Fin d → ℝ, x ∈ interior K → ∃ n : ℕ, ∃ y ∈ K,
      x = (1 - (1 : ℝ) / ((n : ℝ) + 1)) • y :=
    (interior_smul_geometry_aux hKc h0).2.1
  have hKcpt : IsCompact K := (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hKcl, hKbd⟩
  have hdil_cl : ∀ n : ℕ, IsClosed ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K) := by
    intro n
    by_cases hc : (1 - (1 : ℝ) / ((n : ℝ) + 1)) = 0
    · rw [hc, zero_smul_set ⟨0, interior_subset h0⟩]
      exact isClosed_singleton
    · exact hKcl.smul_of_ne_zero hc
  have hdil_cpt : ∀ n : ℕ, IsCompact ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K) :=
    fun n => hKcpt.smul _
  have hdil_bd : ∀ n : ℕ, Bornology.IsBounded ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K) :=
    fun n => (hdil_cpt n).isBounded
  have hDsub : suf i '' interior K ⊆ suf i '' K := image_mono interior_subset
  have hEmeas : MeasurableSet (suf i '' K) :=
    (hKcpt.image (suf_continuous i)).isClosed.measurableSet
  have hDmeas : MeasurableSet (suf i '' interior K) := by
    have hker : suf i '' interior K = ⋃ n : ℕ, suf i '' ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K) := by
      have hinter : interior K = ⋃ n : ℕ, (1 - (1 : ℝ) / ((n : ℝ) + 1)) • K := by
        ext x
        constructor
        · intro hx
          obtain ⟨n, y, hy, hxy⟩ := hgeom2 x hx
          exact mem_iUnion.mpr ⟨n, by rw [Set.mem_smul_set]; exact ⟨y, hy, hxy.symm⟩⟩
        · intro hx
          obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
          obtain ⟨y, hy, hyx⟩ := hxn
          rw [← hyx]
          refine hgeom1 _ ?_ ?_ y hy
          · rw [sub_nonneg, div_le_one (by positivity)]
            have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            linarith
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
      rw [hinter, Set.image_iUnion]
    rw [hker]
    exact MeasurableSet.iUnion fun n => (hdil_cpt n).image (suf_continuous i) |>.isClosed.measurableSet
  -- level function
  have hlev_exists : ∀ s : Fin d → ℝ, ∃ n : ℕ,
      (s ∈ suf i '' ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K)) ∨ (s ∉ suf i '' interior K) := by
    intro s
    by_cases hs : s ∈ suf i '' interior K
    · obtain ⟨x, hx, hxs⟩ := hs
      obtain ⟨n, y, hy, hxy⟩ := hgeom2 x hx
      refine ⟨n, Or.inl ⟨(1 - (1 : ℝ) / ((n : ℝ) + 1)) • y, ?_, ?_⟩⟩
      · exact smul_mem_smul_set hy
      · rw [← hxy]; exact hxs
    · exact ⟨0, Or.inr hs⟩
  have hlev_meas : ∀ n : ℕ, MeasurableSet {s : Fin d → ℝ |
      (s ∈ suf i '' ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K)) ∨ (s ∉ suf i '' interior K)} := by
    intro n
    have h2 : MeasurableSet (suf i '' ((1 - (1 : ℝ) / ((n : ℝ) + 1)) • K)) :=
      (hdil_cpt n).image (suf_continuous i) |>.isClosed.measurableSet
    exact h2.union hDmeas.compl
  let lvl : (Fin d → ℝ) → ℕ := fun s => Nat.find (hlev_exists s)
  have hlvl_meas : Measurable lvl := measurable_find hlev_exists hlev_meas
  have hlvl_D : ∀ s ∈ suf i '' interior K,
      s ∈ suf i '' ((1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K) := by
    intro s hs
    rcases Nat.find_spec (hlev_exists s) with h | h
    · exact h
    · exact absurd hs h
  -- the multifunction
  let Φ : (Fin d → ℝ) → Set (Fin d → ℝ) := fun s =>
    if s ∈ suf i '' interior K then {x | x ∈ (1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K ∧ suf i x = s}
    else if s ∈ suf i '' K then {x | x ∈ K ∧ suf i x = s}
    else {s}
  have hΦD : ∀ s, s ∈ suf i '' interior K →
      Φ s = {x | x ∈ (1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K ∧ suf i x = s} := by
    intro s hs
    dsimp only [Φ]
    rw [if_pos hs]
  have hΦE : ∀ s, s ∉ suf i '' interior K → s ∈ suf i '' K →
      Φ s = {x | x ∈ K ∧ suf i x = s} := by
    intro s hs hsE
    dsimp only [Φ]
    rw [if_neg hs, if_pos hsE]
  have hΦN : ∀ s, s ∉ suf i '' K → Φ s = {s} := by
    intro s hs
    have hsD : s ∉ suf i '' interior K := fun h => hs (hDsub h)
    dsimp only [Φ]
    rw [if_neg hsD, if_neg hs]
  have hΦ_ne : ∀ s, (Φ s).Nonempty := by
    intro s
    by_cases hD : s ∈ suf i '' interior K
    · rw [hΦD s hD]
      obtain ⟨y, hy, hys⟩ := hlvl_D s hD
      exact ⟨y, hy, hys⟩
    · by_cases hE : s ∈ suf i '' K
      · rw [hΦE s hD hE]
        obtain ⟨x, hx, hxs⟩ := hE
        exact ⟨x, hx, hxs⟩
      · rw [hΦN s hE]
        exact ⟨s, rfl⟩
  have hΦ_cl : ∀ s, IsClosed (Φ s) := by
    intro s
    by_cases hD : s ∈ suf i '' interior K
    · rw [hΦD s hD]
      exact (hdil_cl (lvl s)).inter (isClosed_eq (suf_continuous i) continuous_const)
    · by_cases hE : s ∈ suf i '' K
      · rw [hΦE s hD hE]
        exact hKcl.inter (isClosed_eq (suf_continuous i) continuous_const)
      · rw [hΦN s hE]
        exact isClosed_singleton
  have hΦ_meas : ∀ y : Fin d → ℝ, ∀ r : ℝ, 0 < r →
      MeasurableSet {s : Fin d → ℝ | ∃ x ∈ Φ s, dist x y < r} := by
    intro y r hr
    have h₁ : MeasurableSet {s : Fin d → ℝ | s ∈ suf i '' interior K ∧
        ∃ x ∈ (1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K, suf i x = s ∧ dist x y < r} := by
      rw [show {s : Fin d → ℝ | s ∈ suf i '' interior K ∧
          ∃ x ∈ (1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K, suf i x = s ∧ dist x y < r}
          = (suf i '' interior K) ∩ (⋃ n : ℕ, ({s : Fin d → ℝ | lvl s = n} ∩
              {s : Fin d → ℝ | ∃ x ∈ (1 - (1 : ℝ) / ((n : ℝ) + 1)) • K,
                suf i x = s ∧ dist x y < r})) from by
        ext s
        rw [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨hsD, x, hx, hxs, hxy⟩
          exact ⟨hsD, lvl s, rfl, x, hx, hxs, hxy⟩
        · rintro ⟨hsD, n, hn, x, hx, hxs, hxy⟩
          rw [← hn] at hx
          exact ⟨hsD, x, hx, hxs, hxy⟩]
      exact hDmeas.inter (MeasurableSet.iUnion fun n =>
        (hlvl_meas (measurableSet_singleton n)).inter
          (section_set_measurable_aux (suf i) (suf_continuous i) (hdil_cl n) (hdil_bd n) y hr))
    have h₂ : MeasurableSet {s : Fin d → ℝ | s ∉ suf i '' interior K ∧
        ∃ x ∈ K, suf i x = s ∧ dist x y < r} :=
      hDmeas.compl.inter (section_set_measurable_aux (suf i) (suf_continuous i) hKcl hKbd y hr)
    have h₃ : MeasurableSet {s : Fin d → ℝ | s ∉ suf i '' K ∧ dist s y < r} :=
      hEmeas.compl.inter
        ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet)
    have hmain : {s : Fin d → ℝ | ∃ x ∈ Φ s, dist x y < r} =
        {s : Fin d → ℝ | s ∈ suf i '' interior K ∧
            ∃ x ∈ (1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K, suf i x = s ∧ dist x y < r} ∪
        ({s : Fin d → ℝ | s ∉ suf i '' interior K ∧
            ∃ x ∈ K, suf i x = s ∧ dist x y < r} ∪
         {s : Fin d → ℝ | s ∉ suf i '' K ∧ dist s y < r}) := by
      ext s
      rw [Set.mem_setOf_eq]
      by_cases hD : s ∈ suf i '' interior K
      · rw [hΦD s hD]
        constructor
        · rintro ⟨x, hx, hxy⟩
          exact Or.inl ⟨hD, x, hx.1, hx.2, hxy⟩
        · rintro (⟨-, x, hx, hxs, hxy⟩ | ⟨h, -⟩ | ⟨h, -⟩)
          · exact ⟨x, ⟨hx, hxs⟩, hxy⟩
          · exact absurd hD h
          · exact absurd (hDsub hD) h
      · by_cases hE : s ∈ suf i '' K
        · rw [hΦE s hD hE]
          constructor
          · rintro ⟨x, hx, hxy⟩
            exact Or.inr (Or.inl ⟨hD, x, hx.1, hx.2, hxy⟩)
          · rintro (⟨h, -⟩ | ⟨-, x, hx, hxs, hxy⟩ | ⟨h, -⟩)
            · exact absurd h hD
            · exact ⟨x, ⟨hx, hxs⟩, hxy⟩
            · exact (h hE).elim
        · rw [hΦN s hE]
          constructor
          · rintro ⟨x, hx, hxy⟩
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact Or.inr (Or.inr ⟨hE, hxy⟩)
          · rintro (⟨h, -⟩ | ⟨-, x, hx, hxs, hxy⟩ | ⟨-, h⟩)
            · exact absurd h hD
            · exact (hE ⟨x, hx, hxs⟩).elim
            · exact ⟨s, rfl, h⟩
    rw [hmain]
    exact h₁.union (h₂.union h₃)
  obtain ⟨g, hgmeas, hgmem⟩ := exists_measurable_selection_aux Φ hΦ_ne hΦ_cl hΦ_meas
  have hgeD : ∀ s, s ∈ suf i '' interior K →
      g s ∈ {x | x ∈ (1 - (1 : ℝ) / ((lvl s : ℝ) + 1)) • K ∧ suf i x = s} := by
    intro s hs
    rw [← hΦD s hs]
    exact hgmem s
  have hgeE : ∀ s, s ∉ suf i '' interior K → s ∈ suf i '' K →
      g s ∈ {x | x ∈ K ∧ suf i x = s} := by
    intro s hs hsE
    rw [← hΦE s hs hsE]
    exact hgmem s
  have hgeN : ∀ s, s ∉ suf i '' K → g s ∈ ({s} : Set (Fin d → ℝ)) := by
    intro s hs
    rw [← hΦN s hs]
    exact hgmem s
  have ht0 : ∀ s : Fin d → ℝ, 0 ≤ 1 - (1 : ℝ) / ((lvl s : ℝ) + 1) := by
    intro s
    rw [sub_nonneg, div_le_one (by positivity)]
    have hn : (0 : ℝ) ≤ (lvl s : ℝ) := Nat.cast_nonneg _
    linarith
  have ht1 : ∀ s : Fin d → ℝ, 1 - (1 : ℝ) / ((lvl s : ℝ) + 1) < 1 := by
    intro s
    have hpos : (0 : ℝ) < 1 / ((lvl s : ℝ) + 1) := by positivity
    linarith
  refine ⟨g, hgmeas, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hD : s ∈ suf i '' interior K
    · have hg := hgeD s hD
      obtain ⟨z, hz, hzg⟩ := hg.1
      refine ⟨?_, hg.2⟩
      rw [← hzg]
      exact hKc.smul_mem_of_zero_mem (interior_subset h0) hz ⟨ht0 s, le_of_lt (ht1 s)⟩
    · by_cases hE : s ∈ suf i '' K
      · exact (hgeE s hD hE)
      · exact absurd hs hE
  · intro s hs
    have hg := hgeD s hs
    obtain ⟨z, hz, hzg⟩ := hg.1
    rw [← hzg]
    exact hgeom1 _ (ht0 s) (ht1 s) z hz
  · intro s hs
    by_cases hD : s ∈ suf i '' interior K
    · exact (hgeD s hD).2
    · by_cases hE : s ∈ suf i '' K
      · exact (hgeE s hD hE).2
      · have hg := hgeN s hE
        rw [Set.mem_singleton_iff] at hg
        rw [hg]
        exact mem_range_suf hs
/-- **Section maps.** -/
theorem section_maps {d : ℕ} (K : Set (Fin d → ℝ)) (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKcl : IsClosed K) (hKbd : Bornology.IsBounded K)
    (hKi : (interior K).Nonempty) :
    ∃ c : Fin d → (Fin d → ℝ) → (Fin d → ℝ),
      (∀ i, Measurable (c i)) ∧
      (∀ i x, x ∈ K → c i x ∈ K) ∧
      (∀ i x, x ∈ interior K → c i x ∈ interior K) ∧
      (∀ i x m, i ≤ m → c i x m = x m) ∧
      (∀ i x y, (∀ m, i ≤ m → x m = y m) → c i x = c i y) := by
  classical
  have h0 : (0 : Fin d → ℝ) ∈ interior K := zero_mem_interior_of_symm hKc hsym hKi
  have hchoice : ∀ i : Fin d, ∃ g : (Fin d → ℝ) → (Fin d → ℝ), Measurable g ∧
      (∀ s ∈ suf i '' K, g s ∈ K ∧ suf i (g s) = s) ∧
      (∀ s ∈ suf i '' interior K, g s ∈ interior K) ∧
      (∀ s ∈ Set.range (suf i), suf i (g s) = s) :=
    fun i => exists_section_choice_aux i hKc hKcl hKbd h0
  choose g hgmeas hgK hgD hgsuf using hchoice
  refine ⟨fun i x => g i (suf i x), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hgmeas i).comp (suf_measurable i)
  · intro i x hx
    exact (hgK i (suf i x) ⟨x, hx, rfl⟩).1
  · intro i x hx
    exact hgD i (suf i x) ⟨x, hx, rfl⟩
  · intro i x m hm
    have h1 : suf i (g i (suf i x)) = suf i x := hgsuf i (suf i x) ⟨x, rfl⟩
    calc (fun i x => g i (suf i x)) i x m = suf i (g i (suf i x)) m :=
          (suf_apply_of_le (x := g i (suf i x)) hm).symm
      _ = (suf i x) m := by rw [h1]
      _ = x m := suf_apply_of_le (x := x) hm
  · intro i x y hxy
    have hxy' : suf i x = suf i y := suf_eq_iff.mpr hxy
    simp only
    rw [hxy']

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.centroidDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open scoped BigOperators

noncomputable section

/-- The successive half-differences `(lam i.succ - lam i.castSucc)/2` of the flag parameters. -/
def lamStep {d : ℕ} (lam : Fin (d + 1) → ℝ) (i : Fin d) : ℝ :=
  (lam i.succ - lam i.castSucc) / 2

/-- For `m : Fin d`, the part of the `m`-th coordinate of the centroid map
`x ↦ ∑ i, lamStep lam i • c i x` coming from the indices `i` with `¬ i ≤ m`. -/
def offDiag {d : ℕ} (lam : Fin (d + 1) → ℝ) (c : Fin d → (Fin d → ℝ) → (Fin d → ℝ))
    (m : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ (i ≤ m)), lamStep lam i * (c i x) m

@[simp] theorem lamStep_apply {d : ℕ} (lam : Fin (d + 1) → ℝ) (i : Fin d) :
    lamStep lam i = (lam i.succ - lam i.castSucc) / 2 := rfl

@[simp] theorem offDiag_apply {d : ℕ} (lam : Fin (d + 1) → ℝ)
    (c : Fin d → (Fin d → ℝ) → (Fin d → ℝ)) (m : Fin d) (x : Fin d → ℝ) :
    offDiag lam c m x
      = ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ (i ≤ m)),
          lamStep lam i * (c i x) m := rfl

end
end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.shear_volume -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Volume of a coordinate shear

For `i : Fin d`, `c > 0` and a measurable `g : (Fin d → ℝ) → ℝ` which only depends on the
coordinates different from `i`, the map

`x ↦ Function.update x i (c * x i + g x)`

is a bijection of `Fin d → ℝ` whose restriction to every affine line parallel to the `i`-th
coordinate axis is an affine map with slope `c`.  Hence it multiplies Lebesgue measure by `c`.

The proof splits off the coordinate `i` (`MeasurableEquiv.piFinSuccAbove`), so that the map
becomes the "fiberwise affine" map `(a, f) ↦ (c * a + h f, f)` on `ℝ × (Fin n → ℝ)`.  The key
ingredient is that the pushforward of a product measure under a fiberwise affine map
`(f, a) ↦ (f, (a - h f)/c)` is `ENNReal.ofReal c` times the product measure; this is
`MeasureTheory.MeasurePreserving.skew_product` together with the one dimensional computation
`volume ((· / c) ⁻¹' B) = c * volume B`.

The result is then transported back along the measure preserving coordinate splitting.
-/

namespace Work.BW.Minkowski2

open MeasureTheory MeasureTheory.Measure
open scoped Pointwise

/-- Pushforward of a product measure under a fiberwise affine map.

For a measurable `h : α → ℝ` and `c > 0`, the map `(f, a) ↦ (f, (a - h f)/c)` pushes
`μ.prod volume` forward to `ENNReal.ofReal c • (μ.prod volume)`. -/
private theorem bwLocal825_shear_fiber_volume_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] {h : α → ℝ} (hh : Measurable h) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun p : α × ℝ => (p.1, (p.2 - h p.1) / c))
        (μ.prod (volume : Measure ℝ))
      = ENNReal.ofReal c • (μ.prod (volume : Measure ℝ)) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  -- the one dimensional rescaling `a ↦ a / c`
  have hdiv_map : Measure.map (fun s : ℝ => s / c) (volume : Measure ℝ)
      = ENNReal.ofReal c • (volume : Measure ℝ) := by
    ext B hB
    have hmap := Measure.map_apply (μ := (volume : Measure ℝ)) (f := fun s : ℝ => s / c)
      (measurable_id.div_const c) hB
    rw [hmap, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun s : ℝ => s / c) ⁻¹' B = c • B := by
      ext s
      rw [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro hs
        exact ⟨s / c, hs, by rw [smul_eq_mul, mul_div_cancel₀ s hcne]⟩
      · rintro ⟨b, hb, hbs⟩
        rw [← hbs, smul_eq_mul, mul_div_cancel_left₀ b hcne]
        exact hb
    rw [hpre, addHaar_smul_of_nonneg (volume : Measure ℝ) hc.le B, Module.finrank_self, pow_one]
  -- adding the measurable shift `h a` does not change the fiberwise pushforward
  have hfib : ∀ a : α, Measure.map (fun s : ℝ => (s - h a) / c) (volume : Measure ℝ)
      = ENNReal.ofReal c • (volume : Measure ℝ) := by
    intro a
    have hcomp : (fun s : ℝ => (s - h a) / c)
        = (fun s : ℝ => s / c) ∘ (fun s : ℝ => s - h a) := rfl
    rw [hcomp, ← Measure.map_map (f := fun s : ℝ => s - h a) (g := fun s : ℝ => s / c)
        (measurable_id.div_const c) (measurable_id.sub measurable_const),
      map_sub_right_eq_self, hdiv_map]
  -- skew product: the fiber maps are measure preserving up to the constant `ofReal c`
  have hmain := MeasurePreserving.skew_product (μa := μ) (μb := μ)
      (μc := (volume : Measure ℝ)) (μd := ENNReal.ofReal c • (volume : Measure ℝ))
      (MeasurePreserving.id μ) (g := fun (a : α) (s : ℝ) => (s - h a) / c)
      (by fun_prop) (Filter.Eventually.of_forall hfib)
  rw [Measure.prod_smul_right] at hmain
  exact hmain.map_eq

theorem shear_volume {d : ℕ} (i : Fin d) {c : ℝ} (hc : 0 < c)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    (hgi : ∀ x y : Fin d → ℝ, (∀ m : Fin d, m ≠ i → x m = y m) → g x = g y)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    MeasureTheory.volume ((fun x : Fin d → ℝ => Function.update x i (c * x i + g x)) '' A)
      = ENNReal.ofReal c * MeasureTheory.volume A := by
  have hd : 0 < d := by have := i.isLt; omega
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  -- split off the coordinate `i`
  let e1 : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let h : (Fin n → ℝ) → ℝ := fun f => g (e1.symm (0, f))
  let T : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) := fun x => Function.update x i (c * x i + g x)
  let Tinv : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) := fun y => Function.update y i ((y i - g y)/c)
  let F : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => ((p.1 - h p.2)/c, p.2)
  have e1_apply : ∀ x : Fin (n+1) → ℝ, e1 x = (x i, Fin.removeNth i x) := fun x => rfl
  have e1_symm : ∀ (a : ℝ) (f : Fin n → ℝ), e1.symm (a, f) = Fin.insertNth i a f := fun a f => rfl
  have hh : Measurable h :=
    hg.comp (e1.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hcne : c ≠ 0 := ne_of_gt hc
  -- `g` agrees with `h` evaluated on the remaining coordinates
  have hEg : ∀ x : Fin (n+1) → ℝ, h (Fin.removeNth i x) = g x := by
    intro x
    show g (e1.symm (0, Fin.removeNth i x)) = g x
    rw [e1_symm, Fin.insertNth_removeNth]
    exact hgi (Function.update x i 0) x (by intro m hm; rw [Function.update_apply, if_neg hm])
  have hT_apply : ∀ x, (T x) i = c * x i + g x := by
    intro x
    show Function.update x i (c * x i + g x) i = c * x i + g x
    rw [Function.update_apply, if_pos rfl]
  have hgT : ∀ x, g (T x) = g x := by
    intro x
    show g (Function.update x i (c * x i + g x)) = g x
    exact hgi _ x (by intro m hm; rw [Function.update_apply, if_neg hm])
  have hTinv_apply : ∀ y, (Tinv y) i = (y i - g y)/c := by
    intro y
    show Function.update y i ((y i - g y)/c) i = (y i - g y)/c
    rw [Function.update_apply, if_pos rfl]
  have hgTinv : ∀ y, g (Tinv y) = g y := by
    intro y
    show g (Function.update y i ((y i - g y)/c)) = g y
    exact hgi _ y (by intro m hm; rw [Function.update_apply, if_neg hm])
  have hupd_self : ∀ (x : Fin (n+1) → ℝ) (v : ℝ),
      Function.update (Function.update x i v) i (x i) = x := by
    intro x v
    rw [Function.update_idem, Function.update_eq_self]
  -- `T` and `Tinv` are mutually inverse
  have hTinv_T : ∀ x, Tinv (T x) = x := by
    intro x
    have hdiv : ((T x) i - g (T x))/c = x i := by
      rw [hT_apply x, hgT x, div_eq_iff hcne]
      ring
    show Function.update (T x) i (((T x) i - g (T x))/c) = x
    rw [hdiv]
    show Function.update (Function.update x i (c * x i + g x)) i (x i) = x
    exact hupd_self x (c * x i + g x)
  have hT_Tinv : ∀ y, T (Tinv y) = y := by
    intro y
    have hdiv : c * ((Tinv y) i) + g (Tinv y) = y i := by
      rw [hTinv_apply y, hgTinv y, mul_div_cancel₀ _ hcne]
      ring
    show Function.update (Tinv y) i (c * (Tinv y) i + g (Tinv y)) = y
    rw [hdiv]
    show Function.update (Function.update y i ((y i - g y)/c)) i (y i) = y
    exact hupd_self y ((y i - g y)/c)
  have hImg : T '' A = Tinv ⁻¹' A := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      show Tinv (T x) ∈ A
      rw [hTinv_T]; exact hx
    · intro hz
      exact ⟨Tinv z, hz, hT_Tinv z⟩
  have hFmeas : Measurable F := by
    show Measurable (fun p : ℝ × (Fin n → ℝ) => ((p.1 - h p.2)/c, p.2))
    fun_prop
  have hGmeas : Measurable (fun p : (Fin n → ℝ) × ℝ => (p.1, (p.2 - h p.1)/c)) := by
    fun_prop
  -- the fiberwise affine map on `ℝ × (Fin n → ℝ)`: transfer the auxiliary lemma by swapping
  have hFmap : Measure.map F (volume : Measure (ℝ × (Fin n → ℝ)))
      = ENNReal.ofReal c • (volume : Measure (ℝ × (Fin n → ℝ))) := by
    show Measure.map F ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      = ENNReal.ofReal c • ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
    have hG := bwLocal825_shear_fiber_volume_aux (volume : Measure (Fin n → ℝ)) hh hc
    have hswap_Ra : Measure.map (fun p : ℝ × (Fin n → ℝ) => Prod.swap p)
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        = (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ) := Measure.prod_swap
    have hswap_aR : Measure.map (fun p : (Fin n → ℝ) × ℝ => Prod.swap p)
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
        = (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) := Measure.prod_swap
    have hfun : F = (fun p : (Fin n → ℝ) × ℝ => Prod.swap p) ∘
        ((fun p : (Fin n → ℝ) × ℝ => (p.1, (p.2 - h p.1)/c)) ∘
          (fun p : ℝ × (Fin n → ℝ) => Prod.swap p)) := by
      funext p
      rcases p with ⟨a, f⟩
      rfl
    rw [hfun]
    rw [← Measure.map_map measurable_swap (hGmeas.comp measurable_swap),
        ← Measure.map_map hGmeas measurable_swap, hswap_Ra, hG,
        Measure.map_smul (ENNReal.ofReal c) _ _, hswap_aR]
  have he1 : MeasurePreserving (⇑e1) volume volume :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) i
  have hfun_Tinv : Tinv = ⇑e1.symm ∘ (F ∘ ⇑e1) := by
    funext y
    show Function.update y i ((y i - g y)/c) = e1.symm (F (e1 y))
    have hFe : F (e1 y) = ((y i - h (Fin.removeNth i y))/c, Fin.removeNth i y) := by
      rw [e1_apply]
    rw [hFe, e1_symm, Fin.insertNth_removeNth, hEg y]
  have hTinv_meas : Measurable Tinv := by
    rw [hfun_Tinv]
    exact e1.symm.measurable.comp (hFmeas.comp e1.measurable)
  have hmapTinv : Measure.map Tinv volume = ENNReal.ofReal c • volume := by
    rw [hfun_Tinv]
    rw [← Measure.map_map e1.symm.measurable (hFmeas.comp e1.measurable),
        ← Measure.map_map hFmeas e1.measurable, he1.map_eq, hFmap,
        Measure.map_smul (ENNReal.ofReal c) _ _,
        he1.symm.map_eq]
  have hmapA : (Measure.map Tinv volume) A = volume (Tinv ⁻¹' A) :=
    Measure.map_apply hTinv_meas hA
  rw [hmapTinv, Measure.smul_apply, smul_eq_mul] at hmapA
  rw [hImg]
  exact hmapA.symm

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.shear_volume_measurable -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open MeasureTheory

/-- The shear map `x ↦ Function.update x i (c * x i + g x)` is a bijection whose inverse
`y ↦ Function.update y i ((y i - g y)/c)` is measurable when `g` is.  Hence it maps measurable
sets to measurable sets, and (by `shear_volume`) multiplies Lebesgue measure by `c`. -/
theorem shear_volume_measurable {d : ℕ} (i : Fin d) {c : ℝ} (hc : 0 < c)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    (hgi : ∀ x y : Fin d → ℝ, (∀ m : Fin d, m ≠ i → x m = y m) → g x = g y)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    MeasureTheory.volume ((fun x : Fin d → ℝ => Function.update x i (c * x i + g x)) '' A)
      = ENNReal.ofReal c * MeasureTheory.volume A
    ∧ MeasurableSet ((fun x : Fin d → ℝ => Function.update x i (c * x i + g x)) '' A) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x => Function.update x i (c * x i + g x)
  let Tinv : (Fin d → ℝ) → (Fin d → ℝ) := fun y => Function.update y i ((y i - g y) / c)
  have hT_apply : ∀ x, T x i = c * x i + g x := by
    intro x
    show Function.update x i (c * x i + g x) i = c * x i + g x
    rw [Function.update_apply, if_pos rfl]
  have hTinv_apply : ∀ y, Tinv y i = (y i - g y) / c := by
    intro y
    show Function.update y i ((y i - g y) / c) i = (y i - g y) / c
    rw [Function.update_apply, if_pos rfl]
  -- The inverse shear is measurable, since `g` is.
  have hTinv_meas : Measurable Tinv := by
    show Measurable (fun y : Fin d → ℝ => Function.update y i ((y i - g y) / c))
    rw [measurable_pi_iff]
    intro j
    have hcoord : (fun y : Fin d → ℝ => Function.update y i ((y i - g y) / c) j)
        = fun y : Fin d → ℝ => if j = i then (y i - g y) / c else y j := by
      funext y
      rw [Function.update_apply]
    rw [hcoord]
    by_cases hj : j = i
    · have : (fun y : Fin d → ℝ => if j = i then (y i - g y) / c else y j)
          = fun y : Fin d → ℝ => (y i - g y) / c := by
        funext y
        rw [if_pos hj]
      rw [this]
      exact ((measurable_pi_apply i).sub hg).div_const c
    · have : (fun y : Fin d → ℝ => if j = i then (y i - g y) / c else y j)
          = fun y : Fin d → ℝ => y j := by
        funext y
        rw [if_neg hj]
      rw [this]
      exact measurable_pi_apply j
  have hupd_self : ∀ (x : Fin d → ℝ) (v : ℝ),
      Function.update (Function.update x i v) i (x i) = x := by
    intro x v
    rw [Function.update_idem, Function.update_eq_self]
  have hgT : ∀ x, g (T x) = g x := by
    intro x
    apply hgi
    intro m hm
    show Function.update x i (c * x i + g x) m = x m
    rw [Function.update_apply, if_neg hm]
  have hgTinv : ∀ y, g (Tinv y) = g y := by
    intro y
    apply hgi
    intro m hm
    show Function.update y i ((y i - g y) / c) m = y m
    rw [Function.update_apply, if_neg hm]
  have hTinv_T : ∀ x, Tinv (T x) = x := by
    intro x
    have hdiv : ((T x) i - g (T x)) / c = x i := by
      rw [hT_apply x, hgT x, div_eq_iff hcne]
      ring
    show Function.update (T x) i (((T x) i - g (T x)) / c) = x
    rw [hdiv]
    show Function.update (Function.update x i (c * x i + g x)) i (x i) = x
    exact hupd_self x (c * x i + g x)
  have hT_Tinv : ∀ y, T (Tinv y) = y := by
    intro y
    have hdiv : c * ((Tinv y) i) + g (Tinv y) = y i := by
      rw [hTinv_apply y, hgTinv y]
      field_simp [hcne]
      ring
    show Function.update (Tinv y) i (c * (Tinv y) i + g (Tinv y)) = y
    rw [hdiv]
    show Function.update (Function.update y i ((y i - g y) / c)) i (y i) = y
    exact hupd_self y ((y i - g y) / c)
  -- `T` is a bijection, so the image of `A` is the preimage of `A` under `Tinv`.
  have hImg : T '' A = Tinv ⁻¹' A := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      show Tinv (T x) ∈ A
      rw [hTinv_T x]
      exact hx
    · intro hz
      exact ⟨Tinv z, hz, hT_Tinv z⟩
  change MeasureTheory.volume (T '' A) = ENNReal.ofReal c * MeasureTheory.volume A
      ∧ MeasurableSet (T '' A)
  refine ⟨?_, ?_⟩
  · exact shear_volume i hc hg hgi hA
  · rw [hImg]
    exact hA.preimage hTinv_meas

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.diag_telescope -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

/-- Telescoping sum of successive differences over an initial segment of `Fin d`. -/
private theorem bwLocal827_telescope_sum {d : ℕ} (lam : Fin (d+1) → ℝ) (m : Fin d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ m),
        (lam i.succ - lam i.castSucc)) = lam m.succ - lam 0 := by
  let F : ℕ → ℝ := fun n => lam ⟨n % (d + 1), Nat.mod_lt n (Nat.succ_pos d)⟩
  have hFa : ∀ (n : ℕ) (hn : n < d + 1), F n = lam ⟨n, hn⟩ := by
    intro n hn
    simp only [F, Nat.mod_eq_of_lt hn]
  have h1 : F (m.val + 1) = lam m.succ := by
    rw [hFa (m.val + 1) (by omega)]
    congr 1
  have h0 : F 0 = lam 0 := by
    rw [hFa 0 (by omega)]
    congr 1
  rw [← h1, ← h0, ← Finset.sum_range_sub F (m.val + 1)]
  refine Finset.sum_bij
    (fun a (_ : a ∈ Finset.univ.filter (fun i : Fin d => i ≤ m)) => a.val) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range]
    have : (a : ℕ) ≤ m.val := by
      have := (Finset.mem_filter.mp ha).2
      rwa [Fin.le_def] at this
    omega
  · intro a1 _ a2 _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_range] at hb
    refine ⟨⟨b, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · intro a _
    rw [hFa (a.val + 1) (by omega), hFa a.val (by omega)]
    congr 2

theorem diag_telescope {d : ℕ} (lam : Fin (d+1) → ℝ) (hlam0 : lam 0 = 0) (m : Fin d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ m),
        (lam i.succ - lam i.castSucc) / 2) = lam m.succ / 2 := by
  rw [← Finset.sum_div, bwLocal827_telescope_sum lam m, hlam0, sub_zero]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.offDiag_meas_dep -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open scoped BigOperators

theorem offDiag_meas_dep {d : ℕ} (lam : Fin (d+1) → ℝ)
    (c : Fin d → (Fin d → ℝ) → (Fin d → ℝ))
    (hcmeas : ∀ i, Measurable (c i))
    (hcdep : ∀ (i : Fin d) (x y : Fin d → ℝ), (∀ m, i ≤ m → x m = y m) → c i x = c i y)
    (m : Fin d) :
    Measurable (offDiag lam c m) ∧
    (∀ x y : Fin d → ℝ, (∀ j : Fin d, m < j → x j = y j) →
      offDiag lam c m x = offDiag lam c m y) := by
  constructor
  · -- Measurability: a finite sum of measurable terms.
    unfold offDiag
    apply Finset.measurable_sum
    intro i _
    exact Measurable.const_mul ((measurable_pi_apply m).comp (hcmeas i)) _
  · -- Dependence only on coordinates `j > m`.
    intro x y hxy
    unfold offDiag
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    rw [hcdep i x y]
    intro k hk
    exact hxy k (lt_of_lt_of_le (not_le.mp hi.2) hk)

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.prod_Iic_succ -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

theorem prod_Iic_succ {n : ℕ} (i : Fin n) {M : Type*} [CommMonoid M] (f : Fin (n+1) → M) :
    (∏ j : Fin (n+1), (if j ≤ i.succ then f j else 1))
      = (∏ j : Fin (n+1), (if j ≤ i.castSucc then f j else 1)) * f i.succ := by
  -- Identify the two index sets as `{j | j ≤ i.succ}` and `{j | j ≤ i.castSucc}`.
  have hset : Finset.univ.filter (fun j : Fin (n+1) => j ≤ i.succ)
      = insert i.succ (Finset.univ.filter (fun j : Fin (n+1) => j ≤ i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with h' | h'
      · exact Or.inl h'
      · right
        have h1 : (j : ℕ) < (i : ℕ) + 1 := by
          rw [Fin.lt_def, Fin.val_succ] at h'
          exact h'
        rw [Fin.le_def, Fin.val_castSucc]
        omega
    · rintro (rfl | h)
      · exact le_rfl
      · exact le_trans h (Fin.castSucc_le_succ i)
  have hnotmem : i.succ ∉ Finset.univ.filter (fun j : Fin (n+1) => j ≤ i.castSucc) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_le_of_gt (Fin.castSucc_lt_succ (i := i))
  -- Rewrite both `if ... then f j else 1` products as products over the index sets.
  rw [← Finset.prod_filter (p := fun j : Fin (n+1) => j ≤ i.succ) f,
      ← Finset.prod_filter (p := fun j : Fin (n+1) => j ≤ i.castSucc) f]
  -- The larger index set is the smaller one with `i.succ` adjoined.
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.centroidMap_volume -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators

private lemma bwLocal830_prod_le_zero {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin (n+1) → M) :
    (∏ j : Fin (n+1), (if j ≤ (0 : Fin (n+1)) then f j else 1)) = f 0 := by
  refine Finset.prod_eq_single (0 : Fin (n+1)) ?_ ?_
  · intro b _ hb
    exact if_neg (fun hle => hb (Fin.ext (by simpa using hle)))
  · intro h; exact absurd (Finset.mem_univ (0 : Fin (n+1))) h

private lemma bwLocal830_prod_le_last {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin (n+1) → M) :
    (∏ j : Fin (n+1), (if j ≤ Fin.last n then f j else 1)) = ∏ j, f j := by
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [if_pos (Fin.le_last j)]

private theorem bwLocal830_triangular_map_volume {d : ℕ} (Φ : (Fin d → ℝ) → (Fin d → ℝ))
    (cc : Fin d → ℝ) (hcc : ∀ i, 0 < cc i)
    (g : Fin d → (Fin d → ℝ) → ℝ) (hgmeas : ∀ i, Measurable (g i))
    (hgdep : ∀ (i : Fin d) (x y : Fin d → ℝ), (∀ m : Fin d, i < m → x m = y m) → g i x = g i y)
    (hΦ : ∀ (x : Fin d → ℝ) (m : Fin d), Φ x m = cc m * x m + g m x)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    MeasureTheory.volume (Φ '' A) = (∏ i : Fin d, ENNReal.ofReal (cc i)) * MeasureTheory.volume A
      ∧ MeasurableSet (Φ '' A) := by
  classical
  rcases d with _ | n
  · have hΦid : Φ = id := funext (fun x => Subsingleton.elim (Φ x) x)
    have himg : Φ '' A = A := by rw [hΦid]; exact Set.image_id A
    rw [himg]
    exact ⟨by simp, hA⟩
  · let T : Fin (n+1) → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) :=
      fun m x => Function.update x m (cc m * x m + g m x)
    let Φp : Fin (n+1) → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) :=
      fun m x j => if j ≤ m then Φ x j else x j
    let PK : Fin (n+1) → ENNReal :=
      fun m => ∏ j : Fin (n+1), (if j ≤ m then ENNReal.ofReal (cc j) else 1)
    have hΦp : ∀ (m : Fin (n+1)) (x : Fin (n+1) → ℝ) (j : Fin (n+1)),
        Φp m x j = if j ≤ m then Φ x j else x j := fun m x j => rfl
    have hT : ∀ (m : Fin (n+1)) (x : Fin (n+1) → ℝ),
        T m x = Function.update x m (cc m * x m + g m x) := fun m x => rfl
    have hweak : ∀ (i : Fin (n+1)) (x y : Fin (n+1) → ℝ),
        (∀ m : Fin (n+1), m ≠ i → x m = y m) → g i x = g i y := by
      intro i x y hxy
      exact hgdep i x y (fun m hm => hxy m (ne_of_gt hm))
    have hPK0 : PK 0 = ENNReal.ofReal (cc 0) := by
      show (∏ j : Fin (n+1), (if j ≤ (0 : Fin (n+1)) then ENNReal.ofReal (cc j) else 1)) = _
      exact bwLocal830_prod_le_zero (fun j : Fin (n+1) => ENNReal.ofReal (cc j))
    have hPKl : PK (Fin.last n) = ∏ i : Fin (n+1), ENNReal.ofReal (cc i) := by
      show (∏ j : Fin (n+1), (if j ≤ Fin.last n then ENNReal.ofReal (cc j) else 1)) = _
      exact bwLocal830_prod_le_last (fun j : Fin (n+1) => ENNReal.ofReal (cc j))
    have key : ∀ m : Fin (n+1), volume (Φp m '' A) = PK m * volume A
        ∧ MeasurableSet (Φp m '' A) := by
      intro m
      refine Fin.induction (motive := fun m => volume (Φp m '' A) = PK m * volume A
        ∧ MeasurableSet (Φp m '' A)) ?_ ?_ m
      · have h0 : Φp 0 = T 0 := by
          funext x j
          rw [hΦp, hT, Function.update_apply]
          by_cases hj : j = 0
          · subst j
            rw [if_pos le_rfl, if_pos rfl, hΦ]
          · rw [if_neg hj]
            have hlt : ¬ (j ≤ (0 : Fin (n+1))) := fun hle => hj (Fin.ext (by simpa using hle))
            rw [if_neg hlt]
        rw [h0, hPK0]
        exact shear_volume_measurable (d := n+1) (0 : Fin (n+1)) (c := cc 0) (hcc 0)
          (hgmeas 0) (hweak 0) hA
      · intro i ih
        have heq : Φp i.succ = T i.succ ∘ Φp i.castSucc := by
          funext x j
          rw [Function.comp_apply, hΦp, hT, Function.update_apply]
          by_cases hj : j = i.succ
          · subst j
            have hcast : ¬ ((i.succ : Fin (n+1)) ≤ i.castSucc) := by
              rw [Fin.le_iff_val_le_val]
              simp
            have hg_eq : g (i.succ) (Φp i.castSucc x) = g (i.succ) x :=
              hgdep i.succ (Φp i.castSucc x) x (fun m hm => by
                rw [hΦp]
                have hnot : ¬ (m ≤ i.castSucc) := by
                  rw [Fin.le_iff_val_le_val]
                  simp only [Fin.val_castSucc]
                  rw [Fin.lt_iff_val_lt_val] at hm
                  simp only [Fin.val_succ] at hm
                  omega
                rw [if_neg hnot])
            rw [if_pos le_rfl, if_pos rfl, hΦp, if_neg hcast, hΦ, hg_eq]
          · rw [if_neg hj, hΦp]
            have hiff : (j ≤ i.succ) ↔ (j ≤ i.castSucc) := by
              rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
              simp only [Fin.val_castSucc, Fin.val_succ]
              constructor
              · intro h
                have hjv : (j : ℕ) ≠ i.val + 1 := by
                  intro hc; exact hj (Fin.ext (by rw [hc]; rfl))
                omega
              · intro h; omega
            by_cases hle : j ≤ i.succ
            · rw [if_pos hle, if_pos (hiff.mp hle)]
            · rw [if_neg hle, if_neg (fun h => hle (hiff.mpr h))]
        have himg : (T i.succ ∘ Φp i.castSucc) '' A = T i.succ '' (Φp i.castSucc '' A) :=
          Set.image_comp (T i.succ) (Φp i.castSucc) A
        have hPKsucc : PK i.succ = PK i.castSucc * ENNReal.ofReal (cc i.succ) := by
          show (∏ j : Fin (n+1), (if j ≤ i.succ then ENNReal.ofReal (cc j) else 1)) = _
          rw [prod_Iic_succ]
        have hmain := shear_volume_measurable (d := n+1) (i.succ) (c := cc i.succ) (hcc i.succ)
          (hgmeas i.succ) (hweak i.succ) ih.2
        rw [heq, himg]
        constructor
        · rw [hmain.1, ih.1, hPKsucc]
          ac_rfl
        · exact hmain.2
    have hlast : Φp (Fin.last n) = Φ := by
      funext x j
      rw [hΦp, if_pos (Fin.le_last j)]
    have hthis := key (Fin.last n)
    rw [hlast, hPKl] at hthis
    exact hthis

private theorem bwLocal830_centMap_eq_local {d : ℕ} (lam : Fin (d+1) → ℝ) (hlam0 : lam 0 = 0)
    (c : Fin d → (Fin d → ℝ) → (Fin d → ℝ))
    (hcfix : ∀ (i : Fin d) (x : Fin d → ℝ) (m : Fin d), i ≤ m → c i x m = x m)
    (m : Fin d) (x : Fin d → ℝ) :
    (∑ i : Fin d, lamStep lam i • c i x) m = (lam m.succ / 2) * x m + offDiag lam c m x := by
  rw [offDiag_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin d => i ≤ m) (f := fun i : Fin d => lamStep lam i * (c i x) m)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ m), lamStep lam i * (c i x) m)
      = (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ m), lamStep lam i) * x m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [hcfix i x m hi.2]
  rw [h1, show (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ m), lamStep lam i)
      = lam m.succ / 2 from by simpa only [lamStep_apply] using diag_telescope lam hlam0 m]

theorem centroidMap_volume {d : ℕ} (lam : Fin (d+1) → ℝ) (hlam0 : lam 0 = 0)
    (hpos : ∀ i : Fin d, 0 < lam i.succ)
    (c : Fin d → (Fin d → ℝ) → (Fin d → ℝ))
    (hcmeas : ∀ i, Measurable (c i))
    (hcfix : ∀ (i : Fin d) (x : Fin d → ℝ) (m : Fin d), i ≤ m → c i x m = x m)
    (hcdep : ∀ (i : Fin d) (x y : Fin d → ℝ), (∀ m, i ≤ m → x m = y m) → c i x = c i y)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    MeasureTheory.volume.real
        ((fun x : Fin d → ℝ => ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x) '' A)
      = (∏ i : Fin d, lam i.succ / 2) * MeasureTheory.volume.real A
    ∧ MeasureTheory.NullMeasurableSet
        ((fun x : Fin d → ℝ => ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x) '' A)
        MeasureTheory.volume := by
  classical
  have hcc : ∀ i : Fin d, 0 < lam i.succ / 2 := fun i => by
    have := hpos i; linarith
  have hmain := bwLocal830_triangular_map_volume
    (Φ := fun x : Fin d → ℝ => ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x)
    (cc := fun m : Fin d => lam m.succ / 2)
    (hcc := hcc)
    (g := fun (m : Fin d) (x : Fin d → ℝ) => offDiag lam c m x)
    (hgmeas := fun m => (offDiag_meas_dep lam c hcmeas hcdep m).1)
    (hgdep := fun i x y h => (offDiag_meas_dep lam c hcmeas hcdep i).2 x y h)
    (hΦ := fun x m => by
      have h := bwLocal830_centMap_eq_local lam hlam0 c hcfix m x
      simpa only [lamStep_apply] using h)
    hA
  obtain ⟨hv, hm⟩ := hmain
  constructor
  · rw [Measure.real_def, Measure.real_def, hv, ENNReal.toReal_mul, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [ENNReal.toReal_ofReal (by have := hpos i; linarith)]
  · exact hm.nullMeasurableSet

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.lam_castSucc_le_succ -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

/-- Monotonicity of the sequence `lam` along the shift `n ↦ n+1` extends to the
comparison of the `castSucc` embedding with the `succ` embedding: if `lam 0 = 0`,
if `lam` is positive on the positive indices and nondecreasing there, then
`lam i.castSucc ≤ lam i.succ` for every `i`. -/
theorem lam_castSucc_le_succ {d : ℕ} (lam : Fin (d+1) → ℝ) (hlam0 : lam 0 = 0)
    (hpos : ∀ i : Fin d, 0 < lam i.succ)
    (hmono : ∀ i j : Fin d, i ≤ j → lam i.succ ≤ lam j.succ) (i : Fin d) :
    lam i.castSucc ≤ lam i.succ := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos'
  · -- `i = 0`: use `lam 0 = 0` and positivity at index `1`.
    have hd : 0 < d := by omega
    have hcs : i.castSucc = (0 : Fin (d+1)) := Fin.ext (by simp [Fin.val_castSucc]; omega)
    have hk : (⟨0, hd⟩ : Fin d).succ = i.succ := Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hcs, hlam0, ← hk]
    exact le_of_lt (hpos ⟨0, hd⟩)
  · -- `i > 0`: `i.castSucc` is the successor of `i - 1`, so monotonicity applies.
    have hd : i.val - 1 < d := by omega
    have hle : (⟨i.val - 1, hd⟩ : Fin d) ≤ i := by
      simp only [Fin.le_def]; exact Nat.sub_le _ _
    have hs : (⟨i.val - 1, hd⟩ : Fin d).succ = i.castSucc :=
      Fin.ext (by simp [Fin.val_castSucc]; omega)
    rw [← hs]
    exact hmono _ i hle

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.half_sub_mem_interior -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

theorem half_sub_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)} (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) {u v : Fin d → ℝ} (hu : u ∈ interior K) (hv : v ∈ interior K) :
    (1/2 : ℝ) • (u - v) ∈ interior K := by
  have hvK : v ∈ K := interior_subset hv
  have hnvK : -v ∈ K := hsym v hvK
  have hmem : (1/2 : ℝ) • u + (1/2 : ℝ) • (-v) ∈ interior K :=
    hKc.combo_interior_self_mem_interior hu hnvK (by norm_num) (by norm_num) (by norm_num)
  have heq : (1/2 : ℝ) • (u - v) = (1/2 : ℝ) • u + (1/2 : ℝ) • (-v) := by
    rw [smul_sub, smul_neg, sub_eq_add_neg]
  rwa [heq]

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.centroidMap_lattice_free -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The centroid map is injective modulo the lattice

For a lattice `Λ ⊆ ℝᵈ`, a symmetric convex body `K` with `p, q ∈ interior K`, and `λ` satisfying
the flag hypotheses of Minkowski's second theorem, the "centroid combination"

`∑ᵢ ((λ_{i+1} - λ_i)/2) • c i p - ∑ᵢ ((λ_{i+1} - λ_i)/2) • c i q`

of two interior points `p ≠ q` is never a lattice vector.  This is the injectivity-modulo-`Λ`
step in the section-map (Davenport/Estermann) proof of Minkowski's second theorem.

The argument: let `k` be the largest index with `p k ≠ q k`.  Since `c i` depends only on the
coordinates `≥ i`, the vectors `c i p` and `c i q` coincide for `i > k`, so the combination
only involves `i ≤ k`.  Writing `α i = (λ_{i+1} - λ_i)/2 ≥ 0` and `w i = c i p - c i q`, all the
`w i / 2` lie in `interior K`, and `∑_{i ≤ k} α i = λ_{k+1}/2` by telescoping.  Hence the
combination lies in `λ_{k+1} • interior K = interior (λ_{k+1} • K)`, while its `k`-th coordinate
equals `(λ_{k+1}/2) * (p k - q k) ≠ 0`, contradicting the flag hypothesis at `k`.
-/

open scoped Pointwise

namespace Work.BW.Minkowski2

/-- Telescoping: the increments `lam i.succ - lam i.castSucc` over the initial segment
`{i : Fin d | i ≤ k}` sum to `lam k.succ - lam 0`. -/
lemma sum_incr_filter {d : ℕ} (lam : Fin (d+1) → ℝ) (k : Fin d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), (lam i.succ - lam i.castSucc))
      = lam k.succ - lam 0 := by
  have main : ∀ n : ℕ, ∀ k : Fin d, k.val = n →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), (lam i.succ - lam i.castSucc))
        = lam k.succ - lam 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hf : Finset.univ.filter (fun i : Fin d => i ≤ k) = {k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          apply Fin.ext
          rw [Fin.le_def] at h
          omega
        · intro h
          subst h
          exact le_rfl
      rw [hf, Finset.sum_singleton]
      have hcs : (k.castSucc : Fin (d+1)) = 0 := by
        apply Fin.ext
        simpa only [Fin.val_castSucc, Fin.val_zero] using hk
      rw [hcs]
    | succ n ih =>
      intro k hk
      have hnd : n < d := by omega
      have hkn : k.val = n + 1 := by omega
      have hsub : ∀ (i : Fin d), i ≤ k ↔ i = k ∨ i ≤ (⟨n, hnd⟩ : Fin d) := by
        intro i
        constructor
        · intro hi
          rw [Fin.le_def] at hi
          by_cases h : i = k
          · exact Or.inl h
          · refine Or.inr ?_
            rw [Fin.le_def]
            simp only [Fin.val_mk]
            have hne : i.val ≠ k.val := by
              intro hc
              exact h (Fin.ext hc)
            omega
        · rintro (rfl | hi)
          · exact le_rfl
          · rw [Fin.le_def] at hi ⊢
            simp only [Fin.val_mk] at hi
            omega
      have hfil : Finset.univ.filter (fun i : Fin d => i ≤ k)
          = insert k (Finset.univ.filter (fun i : Fin d => i ≤ (⟨n, hnd⟩ : Fin d))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact hsub i
      have hnk : k ∉ Finset.univ.filter (fun i : Fin d => i ≤ (⟨n, hnd⟩ : Fin d)) := by
        rw [Finset.mem_filter]
        rintro ⟨-, hle⟩
        rw [Fin.le_def] at hle
        simp only [Fin.val_mk] at hle
        omega
      rw [hfil, Finset.sum_insert hnk]
      rw [ih (⟨n, hnd⟩ : Fin d) rfl]
      have hcs : (k.castSucc : Fin (d+1)) = (⟨n, hnd⟩ : Fin d).succ := by
        apply Fin.ext
        simpa only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk] using hkn
      rw [hcs]
      ring
  exact main k.val k rfl

theorem centroidMap_lattice_free {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (hKc : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (lam : Fin (d+1) → ℝ) (hlam0 : lam 0 = 0) (hpos : ∀ i : Fin d, 0 < lam i.succ)
    (hmono : ∀ i j : Fin d, i ≤ j → lam i.succ ≤ lam j.succ)
    (hflag : ∀ (i : Fin d) (z : Fin d → ℝ), z ∈ (Λ : Set (Fin d → ℝ)) →
      z ∈ interior (Work.BW.smulSet (lam i.succ) K) → ∀ m : Fin d, i ≤ m → z m = 0)
    (c : Fin d → (Fin d → ℝ) → (Fin d → ℝ))
    (hcint : ∀ (i : Fin d) (x : Fin d → ℝ), x ∈ interior K → c i x ∈ interior K)
    (hcfix : ∀ (i : Fin d) (x : Fin d → ℝ) (m : Fin d), i ≤ m → c i x m = x m)
    (hcdep : ∀ (i : Fin d) (x y : Fin d → ℝ), (∀ m, i ≤ m → x m = y m) → c i x = c i y)
    {p q : Fin d → ℝ} (hp : p ∈ interior K) (hq : q ∈ interior K) (hpq : p ≠ q) :
    ∀ z ∈ (Λ : Set (Fin d → ℝ)),
      (∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i p)
        - (∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i q) ≠ z := by
  have hincr : ∀ (k : Fin d),
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), (lam i.succ - lam i.castSucc))
        = lam k.succ - lam 0 := fun k => sum_incr_filter lam k
  have hlam_mono : ∀ (i : Fin d), lam i.castSucc ≤ lam i.succ :=
    fun i => lam_castSucc_le_succ lam hlam0 hpos hmono i
  have hhalf : ∀ {u v : Fin d → ℝ}, u ∈ interior K → v ∈ interior K →
      (1/2 : ℝ) • (u - v) ∈ interior K := fun hu hv => half_sub_mem_interior hKc hsym hu hv
  intro z hz hzeq
  set α : Fin d → ℝ := fun i => (lam i.succ - lam i.castSucc) / 2 with hαdef
  have hα_def : ∀ i : Fin d, α i = (lam i.succ - lam i.castSucc) / 2 := fun i => by
    simp only [hαdef]
  have hα_nonneg : ∀ i : Fin d, 0 ≤ α i := by
    intro i
    rw [hα_def i]
    exact div_nonneg (by linarith [hlam_mono i]) (by norm_num)
  obtain ⟨k, hkne, hkmax⟩ : ∃ k : Fin d, p k ≠ q k ∧ ∀ m : Fin d, k < m → p m = q m := by
    have hex : ∃ m : Fin d, p m ≠ q m := by
      by_contra h
      exact hpq (funext fun m => by by_contra hm; exact h ⟨m, hm⟩)
    let T : Finset (Fin d) := Finset.univ.filter (fun m : Fin d => p m ≠ q m)
    have hTne : T.Nonempty := by
      obtain ⟨m, hm⟩ := hex
      exact ⟨m, by simp [T, hm]⟩
    refine ⟨T.max' hTne, ?_, ?_⟩
    · have hmem := Finset.max'_mem T hTne
      simpa [T] using hmem
    · intro m hm
      by_contra hne
      have hle : m ≤ T.max' hTne := Finset.le_max' T m (by simp [T, hne])
      exact absurd hle (not_le.mpr hm)
  have hw : ∀ i : Fin d, k < i → c i p - c i q = 0 := by
    intro i hi
    have hdep : ∀ m : Fin d, i ≤ m → p m = q m := fun m him => hkmax m (lt_of_lt_of_le hi him)
    rw [hcdep i p q hdep, sub_self]
  have hzeqα : (∑ i : Fin d, α i • c i p) - (∑ i : Fin d, α i • c i q) = z := by
    simpa only [hαdef] using hzeq
  have hsum1 : (∑ i : Fin d, α i • (c i p - c i q)) = z := by
    have h2 : (∑ i : Fin d, α i • (c i p - c i q))
        = (∑ i : Fin d, α i • c i p) - (∑ i : Fin d, α i • c i q) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_sub]
    rw [h2, hzeqα]
  have hSz : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), α i • (c i p - c i q)) = z := by
    rw [← hsum1]
    refine Finset.sum_subset (fun i _ => Finset.mem_univ i) ?_
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hw i (lt_of_not_ge hi), smul_zero]
  have hcoord : ∀ m : Fin d, k ≤ m → z m =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), α i) * (p m - q m) := by
    intro m hm
    rw [← hSz]
    rw [Finset.sum_apply]
    have hfix : ∀ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k),
        (α i • (c i p - c i q)) m = α i * (p m - q m) := by
      intro i hi
      have hik : i ≤ k := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
      rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hcfix i p m (le_trans hik hm),
        hcfix i q m (le_trans hik hm)]
    trans (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), α i * (p m - q m))
    · exact Finset.sum_congr rfl hfix
    · exact (Finset.sum_mul _ _ _).symm
  have hαsum : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), α i)
      = lam k.succ / 2 := by
    rw [show (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k), α i)
        = (∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k),
            (lam i.succ - lam i.castSucc) / 2) from
      Finset.sum_congr rfl fun i _ => hα_def i]
    rw [← Finset.sum_div, hincr k, hlam0, sub_zero]
  have hzk : z k ≠ 0 := by
    rw [hcoord k le_rfl, hαsum]
    have hl_ne : (0:ℝ) < lam k.succ / 2 := by linarith [hpos k]
    exact mul_ne_zero (ne_of_gt hl_ne) (sub_ne_zero.mpr hkne)
  set Y : Fin d → ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k),
      (2 * α i / lam k.succ) • ((1/2 : ℝ) • (c i p - c i q)) with hY
  have hy : Y ∈ interior K := by
    rw [hY]
    refine (hKc.interior).sum_mem ?_ ?_ ?_
    · intro i _
      exact div_nonneg (by linarith [hα_nonneg i]) (le_of_lt (hpos k))
    · rw [← Finset.sum_div, ← Finset.mul_sum, hαsum]
      have hl_ne : lam k.succ ≠ 0 := ne_of_gt (hpos k)
      rw [show 2 * (lam k.succ / 2) = lam k.succ by ring, div_self hl_ne]
    · intro i _
      exact hhalf (hcint i p hp) (hcint i q hq)
  have hsy : lam k.succ • Y = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≤ k),
      α i • (c i p - c i q) := by
    rw [hY]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← mul_assoc, mul_div_cancel₀ (2 * α i) (ne_of_gt (hpos k))]
      ring
  have hzint : z ∈ interior (Work.BW.smulSet (lam k.succ) K) := by
    rw [Work.BW.smulSet_eq, interior_smul₀ (ne_of_gt (hpos k)) K, ← hSz, ← hsy]
    exact Set.smul_mem_smul_set hy
  exact hzk (hflag k z hz hzint k le_rfl)

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.volume_le_volume_fundamentalDomain -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open MeasureTheory
open scoped Pointwise

/-- **Minkowski / lattice packing bound.**  If `Λ` is a countable lattice in `Fin d → ℝ`
(i.e. an additive subgroup of the ambient space), `F` a fundamental domain for `Λ` and `S` a
null-measurable set which contains no two points differing by a nonzero element of `Λ`, then
`vol S ≤ vol F`.

The proof is the classical "translate into the fundamental domain" argument: the sets
`g +ᵥ S ∩ F` (for `g : Λ`) are pairwise disjoint as sets (any point of the intersection would
produce two points of `S` differing by the nonzero lattice element `g' - g`), and they are all
contained in `F`.  Hence `measure_le_of_pairwise_disjoint` applied to the fundamental domain
gives `vol S ≤ vol F`. -/
theorem volume_le_volume_fundamentalDomain {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [Countable Λ] (F : Set (Fin d → ℝ))
    (hF : MeasureTheory.IsAddFundamentalDomain Λ.toAddSubgroup F MeasureTheory.volume)
    {S : Set (Fin d → ℝ)} (hS : MeasureTheory.NullMeasurableSet S MeasureTheory.volume)
    (h : ∀ z ∈ (Λ : Set (Fin d → ℝ)), z ≠ 0 → ∀ x ∈ S, x + z ∉ S) :
    MeasureTheory.volume S ≤ MeasureTheory.volume F := by
  -- It suffices that the translates `g +ᵥ S ∩ F` are pairwise a.e.-disjoint.
  refine hF.measure_le_of_pairwise_disjoint hS ?_
  refine Pairwise.aedisjoint fun g g' hgg' => ?_
  rw [Function.onFun]
  -- in fact they are disjoint as sets
  refine Set.disjoint_left.mpr ?_
  intro x hx hx'
  simp only [Set.mem_inter_iff] at hx hx'
  obtain ⟨hxg, -⟩ := hx
  obtain ⟨hxg', -⟩ := hx'
  rw [Set.mem_vadd_set] at hxg hxg'
  obtain ⟨y, hyS, hyx⟩ := hxg
  obtain ⟨y', hy'S, hy'x⟩ := hxg'
  rw [AddSubmonoid.vadd_def, vadd_eq_add] at hyx hy'x
  -- `z = g' - g` is a nonzero element of the lattice
  have hzmem : ((g' - g : Λ.toAddSubgroup) : Fin d → ℝ) ∈ (Λ : Set (Fin d → ℝ)) := by
    have h1 : ((g' - g : Λ.toAddSubgroup) : Fin d → ℝ) ∈ (Λ.toAddSubgroup : Set (Fin d → ℝ)) :=
      (g' - g).2
    simpa using h1
  have hzne : ((g' - g : Λ.toAddSubgroup) : Fin d → ℝ) ≠ 0 := by
    intro hzero
    apply hgg'
    have hsub : (g' - g : Λ.toAddSubgroup) = 0 := by
      apply Subtype.ext
      simpa using hzero
    exact (sub_eq_zero.mp hsub).symm
  -- and `y' + z = y` is a point of `S`
  have hsum : (g : Fin d → ℝ) + y = (g' : Fin d → ℝ) + y' := by rw [hyx, hy'x]
  have hcoe : ((g' - g : Λ.toAddSubgroup) : Fin d → ℝ) = (g' : Fin d → ℝ) - (g : Fin d → ℝ) := by
    simp
  have heq : y' + ((g' - g : Λ.toAddSubgroup) : Fin d → ℝ) = y := by
    rw [hcoe]
    linear_combination -hsum
  exact h _ hzmem hzne y' hy'S (heq ▸ hyS)

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.core_aligned -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW.Minkowski2

open MeasureTheory
open scoped Pointwise

theorem core_aligned {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (F : Set (Fin d → ℝ)) [Countable Λ]
    (hF : MeasureTheory.IsAddFundamentalDomain Λ.toAddSubgroup F MeasureTheory.volume)
    (hFfin : MeasureTheory.volume F ≠ ⊤)
    (K : Set (Fin d → ℝ)) (hKc : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) (hKcl : IsClosed K)
    (hKbd : Bornology.IsBounded K) (hKi : (interior K).Nonempty)
    (lam : Fin (d+1) → ℝ) (hlam0 : lam 0 = 0) (hpos : ∀ i : Fin d, 0 < lam i.succ)
    (hmono : ∀ i j : Fin d, i ≤ j → lam i.succ ≤ lam j.succ)
    (hflag : ∀ (i : Fin d) (z : Fin d → ℝ), z ∈ (Λ : Set (Fin d → ℝ)) →
      gauge K z < lam i.succ → ∀ m : Fin d, i ≤ m → z m = 0) :
    (∏ i : Fin d, lam i.succ) * MeasureTheory.volume.real K
      ≤ (2:ℝ)^d * MeasureTheory.volume.real F := by
  classical
  -- Section maps: choices `c i x` of a point of `K` with the same coordinates `≥ i` as `x`,
  -- measurably, mapping `interior K` into itself.
  obtain ⟨c, hcmeas, _hcK, hcint, hcfix, hcdep⟩ := section_maps K hKc hsym hKcl hKbd hKi
  have h0 : (0 : Fin d → ℝ) ∈ interior K := zero_mem_interior_of_symm hKc hsym hKi
  -- Restate the flag hypothesis in terms of `interior (λ • K)`.
  have hflagI : ∀ (i : Fin d) (z : Fin d → ℝ), z ∈ (Λ : Set (Fin d → ℝ)) →
      z ∈ interior (Work.BW.smulSet (lam i.succ) K) → ∀ m : Fin d, i ≤ m → z m = 0 := by
    intro i z hz hzi m hm
    exact hflag i z hz ((mem_interior_smulSet_iff_gauge_lt hKc h0 (hpos i) z).mp hzi) m hm
  -- The centroid map and the fact that its image of `interior K` has no two points differing by a
  -- nonzero lattice vector.
  have havoid : ∀ z ∈ (Λ : Set (Fin d → ℝ)), z ≠ 0 →
      ∀ x ∈ (fun x : Fin d → ℝ => ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x)
            '' (interior K),
        x + z ∉ (fun x : Fin d → ℝ => ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x)
            '' (interior K) := by
    rintro z hz hz0 x ⟨p, hp, rfl⟩ ⟨q, hq, hqx⟩
    have hqx' : (∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i q)
        = (∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i p) + z := hqx
    have hne : p ≠ q := by
      rintro rfl
      have hcancel :
          (∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i p) + z
            = (∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i p) + 0 := by
        rw [add_zero]
        exact hqx'.symm
      exact hz0 (add_left_cancel hcancel)
    exact (centroidMap_lattice_free Λ K hKc hsym lam hlam0 hpos hmono hflagI c hcint hcfix
      hcdep hq hp (Ne.symm hne)) z hz (by rw [hqx']; abel)
  -- Volume of the image.
  have himg := centroidMap_volume lam hlam0 hpos c hcmeas hcfix hcdep
    (isOpen_interior (s := K)).measurableSet
  have hle : MeasureTheory.volume ((fun x : Fin d → ℝ =>
        ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x) '' (interior K))
      ≤ MeasureTheory.volume F :=
    volume_le_volume_fundamentalDomain Λ F hF himg.2 havoid
  have hle' : MeasureTheory.volume.real ((fun x : Fin d → ℝ =>
        ∑ i : Fin d, ((lam i.succ - lam i.castSucc) / 2) • c i x) '' (interior K))
      ≤ MeasureTheory.volume.real F :=
    ENNReal.toReal_mono hFfin hle
  -- `K` and its interior have the same volume (the frontier of a convex set is null).
  have hinter : MeasureTheory.volume (interior K) = MeasureTheory.volume K := by
    have hfr : MeasureTheory.volume (frontier K) = 0 :=
      Convex.addHaar_frontier MeasureTheory.volume hKc
    have hdiff : K \ interior K ⊆ frontier K := by
      intro x hx
      rw [frontier_eq_closure_inter_closure]
      exact ⟨by rw [hKcl.closure_eq]; exact hx.1, by rw [closure_compl]; exact hx.2⟩
    have hunion : interior K ∪ (K \ interior K) = K := by
      ext x
      constructor
      · rintro (h | h)
        · exact interior_subset h
        · exact h.1
      · intro hx
        by_cases h : x ∈ interior K
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    refine le_antisymm (MeasureTheory.measure_mono interior_subset) ?_
    calc MeasureTheory.volume K
        = MeasureTheory.volume (interior K ∪ (K \ interior K)) := by rw [hunion]
      _ ≤ MeasureTheory.volume (interior K) + MeasureTheory.volume (K \ interior K) :=
            MeasureTheory.measure_union_le _ _
      _ ≤ MeasureTheory.volume (interior K) + MeasureTheory.volume (frontier K) :=
            add_le_add le_rfl (MeasureTheory.measure_mono hdiff)
      _ = MeasureTheory.volume (interior K) := by rw [hfr, add_zero]
  have hreal : MeasureTheory.volume.real (interior K) = MeasureTheory.volume.real K := by
    rw [Measure.real_def, Measure.real_def, hinter]
  -- Combine.
  have h1 : (∏ i : Fin d, lam i.succ / 2) * MeasureTheory.volume.real K
      ≤ MeasureTheory.volume.real F := by
    rw [← hreal, ← himg.1]
    exact hle'
  have h2 : (∏ i : Fin d, lam i.succ / 2) = (∏ i : Fin d, lam i.succ) / (2:ℝ)^d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h2] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^d)] at h1
  rw [mul_comm (MeasureTheory.volume.real F) ((2:ℝ)^d)] at h1
  exact h1

end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.flag_gauge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The gauge form of the flag of successive minima

If the standard basis vectors `eᵢ` of `ℝᵈ` are lattice vectors of `Λ` realising the successive
minima of a convex, symmetric body `K` (`eᵢ ∈ succMinBody Λ K (i+1) • K`), then every lattice
vector `z ∈ Λ` of `K`-gauge `< succMinBody Λ K (i+1)` vanishes in the coordinates `≥ i`.

In other words `Λ ∩ {gauge K < succMinBody Λ K (i+1)}` is contained in the coordinate subspace
`span {e₀, …, e_{i-1}}` — the "aligned flag" hypothesis of Minkowski's second inequality
(`Work.BW.Minkowski2.core_aligned`).

`Work.BW.Minkowski2.succMinBody_interior` gives the corresponding statement at level `i+1` (that
is, vanishing from coordinate `i+1`), which is *weaker* than what is needed here. The sharp form is
obtained by re-running its argument at the first index `j₀` with `succMinBody Λ K (i+1) ≤
succMinBody Λ K j₀`; in the remaining case, where `succMinBody Λ K i = succMinBody Λ K (i+1)`, the
weaker form applies directly. Concretely: if `z ∈ Λ` does not vanish from coordinate `i` and
`gauge K z < succMinBody Λ K (i+1)`, then `z, e₀, …, e_{i-1}` are independent lattice vectors lying
in `λ • K` for `λ = max (gauge-level) (succMinBody Λ K i)`; if `λ < succMinBody Λ K (i+1)` this
contradicts the definition of the successive minimum, and otherwise
`succMinBody Λ K i = succMinBody Λ K (i+1)` and `Work.BW.Minkowski2.succMinBody_interior` at level
`i` finishes the job.

The bridge from `interior (λ • K)` to `gauge K z < λ` is
`Work.BW.Minkowski2.mem_interior_smulSet_iff_gauge_lt`.
-/

namespace Work.BW.Minkowski2

open MeasureTheory Module
open scoped Pointwise

theorem flag_gauge {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    (hKc : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) (hKi : (interior K).Nonempty)
    (hstd : ∀ i : Fin d, Work.BW.stdVec i ∈ Λ)
    (hreal : ∀ i : Fin d,
      Work.BW.stdVec i ∈ Work.BW.smulSet (Work.BW.succMinBody Λ K (i.1 + 1)) K)
    (i : Fin d) (z : Fin d → ℝ) (hz : z ∈ Λ)
    (hg : gauge K z < Work.BW.succMinBody Λ K (i.1 + 1)) :
    ∀ m : Fin d, i ≤ m → z m = 0 := by
  classical
  have h0i : (0 : Fin d → ℝ) ∈ interior K := zero_mem_interior_of_convex_symm hKc hsym hKi
  have h0K : (0 : Fin d → ℝ) ∈ K := interior_subset h0i
  have hlam_pos : 0 < Work.BW.succMinBody Λ K (i.1 + 1) :=
    succMinBody_pos Λ K hreal (by omega) (by omega)
  have hint : z ∈ interior (Work.BW.smulSet (Work.BW.succMinBody Λ K (i.1 + 1)) K) :=
    (mem_interior_smulSet_iff_gauge_lt hKc h0i hlam_pos z).mpr hg
  obtain ⟨μ, hμpos, hμlt, hzμ⟩ :=
    exists_smul_lt_of_mem_interior hlam_pos (by rwa [Work.BW.smulSet_eq] at hint)
  set V : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ (Set.range (fun j : Fin i.1 => Work.BW.stdVec ⟨j.1, by omega⟩)) with hV
  have hVanish : ∀ x ∈ V, ∀ m : Fin d, i.1 ≤ (m : ℕ) → x m = 0 := by
    intro x hx m hm
    refine Submodule.span_induction (p := fun x (_ : x ∈ V) => x m = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      have hne : m ≠ (⟨j.1, by omega⟩ : Fin d) := by
        intro hcon
        have h2 : (m : ℕ) = j.1 := by simpa using congrArg Fin.val hcon
        omega
      simp [Work.BW.stdVec, hne]
    · simp
    · intro a b ha hb hpa hpb; simp [hpa, hpb]
    · intro c a ha hpa; simp [hpa]
  have hV_of_vanish : ∀ x : Fin d → ℝ, (∀ m : Fin d, i.1 ≤ (m : ℕ) → x m = 0) → x ∈ V := by
    intro x hx
    have hsum : (∑ j : Fin i.1, x ⟨j.1, by omega⟩ • Work.BW.stdVec ⟨j.1, by omega⟩) = x := by
      ext m
      by_cases hm : (m : ℕ) < i.1
      · rw [Finset.sum_apply]
        rw [Finset.sum_eq_single (⟨m.1, hm⟩ : Fin i.1)]
        · simp [Work.BW.stdVec]
        · intro b _ hb
          have hne : m ≠ (⟨b.1, by omega⟩ : Fin d) := by
            intro hcon
            exact hb (Fin.ext (by simpa using (congrArg Fin.val hcon).symm))
          simp [Work.BW.stdVec, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_apply, Finset.sum_eq_zero]
        · exact (hx m (by omega)).symm
        · intro b _
          have hne : m ≠ (⟨b.1, by omega⟩ : Fin d) := by
            intro hcon
            have h2 : (m : ℕ) = b.1 := by simpa using congrArg Fin.val hcon
            omega
          simp [Work.BW.stdVec, hne]
    rw [← hsum]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))
  have hzV : z ∈ V := by
    by_contra hnot
    rcases Nat.eq_zero_or_pos i.1 with hk0 | hk1
    · -- i.1 = 0
      have hz0 : z ≠ 0 := by
        intro hz0
        apply hnot
        rw [hV, hz0]
        exact Submodule.zero_mem _
      have hfin : i.1 + 1 ≤ Module.finrank ℝ
          (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (μ • K))) := by
        have hmem : z ∈ Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (μ • K)) :=
          Submodule.subset_span ⟨hz, hzμ⟩
        have hpos : 0 < Module.finrank ℝ
            (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (μ • K))) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, hmem⟩, by simpa using hz0⟩
        have h1 : 1 ≤ Module.finrank ℝ
            (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (μ • K))) := by omega
        rw [hk0]
        exact h1
      exact (not_le_finrank_of_lt_succMinBody Λ K hμlt) ⟨hμpos, hfin⟩
    · have hposk : 0 < Work.BW.succMinBody Λ K i.1 :=
        succMinBody_pos Λ K hreal (by omega) (by omega)
      have htailind : LinearIndependent ℝ
          (fun j : Fin i.1 => (Work.BW.stdVec ⟨j.1, by omega⟩ : Fin d → ℝ)) := by
        have h := (stdVec_linearIndependent d).comp
          (fun j : Fin i.1 => (⟨j.1, by omega⟩ : Fin d))
          (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
        exact h
      rcases lt_or_ge (Work.BW.succMinBody Λ K i.1) (Work.BW.succMinBody Λ K (i.1 + 1))
        with hltk | hgek
      · -- Case A : lam_k < lam_{k+1}
        set lamstar : ℝ := max μ (Work.BW.succMinBody Λ K i.1) with hlamstar
        have hlamlt : lamstar < Work.BW.succMinBody Λ K (i.1 + 1) := by
          rw [hlamstar]; exact max_lt hμlt hltk
        have hlampos : 0 < lamstar := lt_of_lt_of_le hμpos (le_max_left _ _)
        have hzstar : z ∈ lamstar • K :=
          smul_set_subset_smul_of_le hKc h0K (le_of_lt hμpos) (le_max_left _ _) hzμ
        have hfinrank : i.1 + 1 ≤ Module.finrank ℝ
            (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ (lamstar • K))) := by
          have hind : LinearIndependent ℝ
              (Fin.cons z (fun j : Fin i.1 => (Work.BW.stdVec ⟨j.1, by omega⟩ : Fin d → ℝ))) :=
            LinearIndependent.finCons htailind (by
              intro hmem
              exact hnot hmem)
          have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range
              (Fin.cons z (fun j : Fin i.1 => (Work.BW.stdVec ⟨j.1, by omega⟩ : Fin d → ℝ)))))
              = i.1 + 1 := by
            rw [finrank_span_eq_card hind, Fintype.card_fin]
          rw [← hcard]
          refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
          rintro x ⟨n, rfl⟩
          refine Submodule.subset_span ⟨?_, ?_⟩
          · induction n using Fin.cases with
            | zero => simpa using hz
            | succ j => simpa using hstd ⟨j.1, by omega⟩
          · induction n using Fin.cases with
            | zero => simpa using hzstar
            | succ j =>
              have hjle : j.1 + 1 ≤ i.1 := by omega
              have hmono : Work.BW.succMinBody Λ K (j.1 + 1)
                  ≤ Work.BW.succMinBody Λ K i.1 :=
                succMinBody_mono Λ K hjle (ne_of_gt hposk)
              have h1 : Work.BW.stdVec ⟨j.1, by omega⟩
                  ∈ Work.BW.succMinBody Λ K (j.1 + 1) • K := by
                have h2 := hreal ⟨j.1, by omega⟩
                rwa [Work.BW.smulSet_eq] at h2
              exact smul_set_subset_smul_of_le hKc h0K (succMinBody_nonneg Λ K _)
                (le_trans hmono (le_max_right _ _)) h1
        exact (not_le_finrank_of_lt_succMinBody Λ K hlamlt) ⟨hlampos, hfinrank⟩
      · -- Case B : lam_k ≥ lam_{k+1}
        have hmono : Work.BW.succMinBody Λ K i.1 ≤ Work.BW.succMinBody Λ K (i.1 + 1) :=
          succMinBody_mono Λ K (by omega) (ne_of_gt hlam_pos)
        have heq : Work.BW.succMinBody Λ K i.1 = Work.BW.succMinBody Λ K (i.1 + 1) :=
          le_antisymm hmono hgek
        have hint' : z ∈ interior (Work.BW.smulSet (Work.BW.succMinBody Λ K i.1) K) := by
          rw [← heq] at hint
          exact hint
        exact hnot (hV_of_vanish z
          (succMinBody_interior Λ K hKc hsym hstd hreal i.1 (by omega) (by omega) z hz hint'))
  intro m hm
  exact hVanish z hzV m (by omega)


end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.Minkowski2.minkowski_second_lattice -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Matrix Module
open scoped Pointwise

namespace Work.BW.Minkowski2

/-- **Minkowski's second inequality for the standard lattice `ℤᵈ`**: for a closed, bounded, convex
body `K` symmetric about the origin with nonempty interior,
`(∏ j : Fin d, succMinBody (latOf 1) K (j+1)) * volume.real K ≤ 2^d`.

The proof is the "aligned form + pullback" route.

* `Work.BW.Minkowski2.core_aligned` is Minkowski's second inequality in aligned form: for a lattice
  `Λ` with fundamental domain `F`, if the lattice points of `K`-gauge `< λ_{i+1}` lie in the
  coordinate subspace `{x | x m = 0, m ≥ i}`, then `∏ λ ⱼ * vol K ≤ 2^d * vol F`.
* `Work.BW.Minkowski2.flag_gauge` supplies that aligned hypothesis when the standard basis
  vectors `eᵢ ∈ Λ` realise the successive minima (`eᵢ ∈ succMinBody Λ K (i+1) • K`); it is the
  `gauge` form of `succMinBody_interior`, using
  `Work.BW.Minkowski2.mem_interior_smulSet_iff_gauge_lt`.
* For a general `K`, take the realising minimisers `v` of `Work.BW.Minkowski2.exists_min_vecs K`,
  the matrix `M i j = (v j i : ℝ)` and the change of variables `Work.BW.transZ z`. Pulling `K` and
  `ℤᵈ` back along it produces the pair `Λ' = Work.BW.latPull z (latOf 1)`, `K' = transZ z ⁻¹' K`
  for which the standard basis vectors are lattice points realising the successive minima, and whose
  successive minima agree with those of `K` with respect to `ℤᵈ`
  (`Work.BW.Minkowski2.succMinBody_comap_linearEquiv`).
* `Work.BW.Minkowski2.isAddFundamentalDomain_comap` provides a fundamental domain `Fr` for `Λ'`
  (the preimage of the standard half-open cube), while `Work.BW.Minkowski2.vol_preimage_transZ`
  computes `vol K' = vol K / |det M|` and `vol Fr = 1 / |det M|`; the factor `|det M|` cancels. -/
theorem minkowski_second_lattice {d : ℕ} (K : Set (Fin d → ℝ)) (hKc : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hKcl : IsClosed K) (hKbd : Bornology.IsBounded K)
    (hKi : (interior K).Nonempty) :
    (∏ j : Fin d, Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (j.1 + 1))
      * MeasureTheory.volume.real K ≤ (2 : ℝ) ^ d := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have huniv : MeasureTheory.volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [MeasureTheory.Measure.real_def,
        show (MeasureTheory.volume : Measure (Fin 0 → ℝ)) =
          MeasureTheory.Measure.pi (fun _ : Fin 0 => (MeasureTheory.volume : Measure ℝ)) from
          MeasureTheory.volume_pi,
        MeasureTheory.Measure.pi_empty_univ]
      norm_num
    have hle : MeasureTheory.volume.real K ≤ 1 := by
      rw [← huniv]
      exact MeasureTheory.measureReal_mono (Set.subset_univ K)
    simpa using hle
  · obtain ⟨v, hvind, hvval⟩ := Work.BW.Minkowski2.exists_min_vecs K hKc hsym hKcl hKbd hKi
    set z : Fin d → Fin d → ℝ := fun j i => ((v j i : ℤ) : ℝ) with hzdef
    set M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => z j i) with hMdef
    have hMcol : M.col = (fun i => fun j => ((v i j : ℤ) : ℝ)) := by
      funext i j
      rw [hMdef]
      rfl
    have hMdet : M.det ≠ 0 := by
      have hunit : IsUnit M :=
        Matrix.linearIndependent_cols_iff_isUnit.mp (by rw [hMcol]; exact hvind)
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
    let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Work.BW.transZ z
    have hTmul : T = M.mulVecLin := by
      rw [hMdef]
      rfl
    have hTinj : Function.Injective T := by
      have h2 : ⇑(M.mulVecLin) = M.mulVec := by
        funext w; exact Matrix.mulVecLin_apply M w
      have h3 : ⇑T = M.mulVec := by rw [hTmul, h2]
      rw [h3]
      exact Matrix.mulVec_injective_of_det_ne_zero hMdet
    let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofInjectiveEndo T hTinj
    have hTe : ⇑e = ⇑T := LinearEquiv.coe_ofInjectiveEndo T hTinj
    have he : e.toLinearMap = T := LinearMap.ext (fun w => congrFun hTe w)
    set K' : Set (Fin d → ℝ) := T ⁻¹' K with hK'def
    set Λ' : Submodule ℤ (Fin d → ℝ) :=
      Work.BW.latPull z (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) with hΛ'def
    have hTz : Work.BW.transZ z = e.toLinearMap := by
      rw [show (Work.BW.transZ z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = T from rfl, he.symm]
    have hΛeq : Λ' = ZLattice.comap ℝ (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) e.toLinearMap := by
      rw [hΛ'def, Work.BW.latPull, hTz]
    have hlam_eq (j : ℕ) : Work.BW.succMinBody Λ' K' j =
        Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K j := by
      rw [hΛeq, hK'def, ← hTe]
      exact Work.BW.Minkowski2.succMinBody_comap_linearEquiv e
        (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K j
    have hstd : ∀ i : Fin d, Work.BW.stdVec i ∈ Λ' := by
      intro i
      rw [hΛ'def, Work.BW.mem_latPull, Work.BW.transZ_stdVec]
      exact (Work.BW.Minkowski2.mem_latOf_one (fun j => ((v i j : ℤ) : ℝ))).mpr ⟨v i, rfl⟩
    have hreal : ∀ i : Fin d, Work.BW.stdVec i ∈
        Work.BW.smulSet (Work.BW.succMinBody Λ' K' (i.1 + 1)) K' := by
      intro i
      have hvi := hvval i
      rw [← hlam_eq (i.1 + 1)] at hvi
      rw [hK'def, Work.BW.mem_smulSet] at hvi ⊢
      obtain ⟨k, hk, hk_eq⟩ := hvi
      refine ⟨e.symm k, ?_, ?_⟩
      · show T (e.symm k) ∈ K
        rw [← hTe]
        simpa using hk
      · apply hTinj
        rw [map_smul]
        have h1 : T (Work.BW.stdVec i) = (fun j => ((v i j : ℤ) : ℝ)) := by
          rw [Work.BW.transZ_stdVec]
        have h2 : T (e.symm k) = k := by
          rw [← hTe]
          simp
        rw [h2, h1, hk_eq]
    have hcomp := Work.BW.Minkowski2.isAddFundamentalDomain_comap T hTinj
    set Fr : Set (Fin d → ℝ) := T ⁻¹' ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d)) with hFrdef
    have hF : MeasureTheory.IsAddFundamentalDomain Λ'.toAddSubgroup Fr MeasureTheory.volume := hcomp.1
    haveI : Countable Λ' := hcomp.2
    have hvolFr : MeasureTheory.volume.real Fr = 1 / |M.det| := by
      have h1 : MeasureTheory.volume.real Fr =
          MeasureTheory.volume.real (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) / |M.det| := by
        rw [hFrdef]
        exact Work.BW.Minkowski2.vol_preimage_transZ z hMdet _
      rw [h1, ZSpan.volume_real_fundamentalDomain (Pi.basisFun ℝ (Fin d))]
      have hmat : Matrix.of (⇑(Pi.basisFun ℝ (Fin d))) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j
        simp only [Matrix.of_apply, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
        by_cases h : i = j <;> simp [h, eq_comm]
      rw [hmat, Matrix.det_one]
      norm_num
    have hvolK : MeasureTheory.volume.real K' = MeasureTheory.volume.real K / |M.det| := by
      rw [hK'def]
      exact Work.BW.Minkowski2.vol_preimage_transZ z hMdet K
    have hfin : MeasureTheory.volume Fr ≠ ⊤ := by
      intro htop
      have h0 : MeasureTheory.volume.real Fr = 0 := by
        rw [MeasureTheory.Measure.real_def, htop]; simp
      rw [hvolFr] at h0
      exact (div_ne_zero one_ne_zero (abs_ne_zero.mpr hMdet)) h0
    have hK'c : Convex ℝ K' := by rw [hK'def]; exact hKc.linear_preimage T
    have hK'sym : ∀ x ∈ K', -x ∈ K' := by
      intro x hx
      rw [hK'def] at hx ⊢
      show T (-x) ∈ K
      rw [map_neg]
      exact hsym (T x) hx
    have hTcont : Continuous T := T.continuous_of_finiteDimensional
    have hK'cl : IsClosed K' := by rw [hK'def]; exact hKcl.preimage hTcont
    have hK'bd : Bornology.IsBounded K' := by
      have himg : K' = (fun x => e.symm x) '' K := by
        rw [hK'def]
        ext x
        constructor
        · intro hx
          exact ⟨T x, hx, by rw [← hTe]; exact e.symm_apply_apply x⟩
        · rintro ⟨k, hk, rfl⟩
          show T (e.symm k) ∈ K
          rw [← hTe]
          simpa using hk
      rw [himg]
      exact Bornology.IsBounded.image
        (e.symm.toContinuousLinearEquiv : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) hKbd
    have hK'i : (interior K').Nonempty := by
      obtain ⟨x, hx⟩ := hKi
      have hopen : IsOpen (T ⁻¹' interior K) := isOpen_interior.preimage hTcont
      have hsub : T ⁻¹' interior K ⊆ interior K' :=
        interior_maximal (fun y hy => by simpa [hK'def] using interior_subset hy) hopen
      refine ⟨e.symm x, hsub ?_⟩
      show T (e.symm x) ∈ interior K
      rw [← hTe]
      simpa using hx
    have hposK : ∀ i : Fin d, 0 < Work.BW.succMinBody Λ' K' (i.1 + 1) := fun i =>
      Work.BW.Minkowski2.succMinBody_pos Λ' K' hreal (by omega) (by omega)
    let lam : Fin (d+1) → ℝ :=
      Fin.cases (0:ℝ) (fun i : Fin d => Work.BW.succMinBody Λ' K' (i.1 + 1))
    have hlam0 : lam 0 = 0 := by
      change Fin.cases (0:ℝ) (fun i : Fin d => Work.BW.succMinBody Λ' K' (i.1 + 1))
        (0 : Fin (d+1)) = (0:ℝ)
      exact Fin.cases_zero
    have hlamS : ∀ i : Fin d, lam i.succ = Work.BW.succMinBody Λ' K' (i.1 + 1) := by
      intro i
      change Fin.cases (0:ℝ) (fun i : Fin d => Work.BW.succMinBody Λ' K' (i.1 + 1)) i.succ
        = Work.BW.succMinBody Λ' K' (i.1 + 1)
      exact Fin.cases_succ i
    have hcore := Work.BW.Minkowski2.core_aligned Λ' Fr hF hfin K' hK'c hK'sym hK'cl hK'bd hK'i
      lam hlam0
      (fun i => by rw [hlamS i]; exact hposK i)
      (fun i j hij => by
        rw [hlamS i, hlamS j]
        exact Work.BW.Minkowski2.succMinBody_mono Λ' K' (by omega) (ne_of_gt (hposK j)))
      (fun i w hw hg => by
        rw [hlamS i] at hg
        exact Work.BW.Minkowski2.flag_gauge Λ' K' hK'c hK'sym hK'i hstd hreal i w hw hg)
    have hprod : (∏ i : Fin d, lam i.succ)
        = ∏ j : Fin d, Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (j.1 + 1) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [hlamS i, hlam_eq (i.1 + 1)]
    have hmain : (∏ j : Fin d, Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (j.1 + 1))
        * (MeasureTheory.volume.real K / |M.det|) ≤ (2:ℝ)^d * (1 / |M.det|) := by
      rw [← hprod, ← hvolK, ← hvolFr]
      exact hcore
    have hD : 0 < |M.det| := abs_pos.mpr hMdet
    have hne : |M.det| ≠ 0 := ne_of_gt hD
    have hfinal := mul_le_mul_of_nonneg_right hmain (le_of_lt hD)
    have e1 : (∏ j : Fin d, Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (j.1 + 1))
        * (MeasureTheory.volume.real K / |M.det|) * |M.det|
        = (∏ j : Fin d, Work.BW.succMinBody (Work.BW.latOf (1 : Matrix (Fin d) (Fin d) ℤ)) K (j.1 + 1))
          * MeasureTheory.volume.real K := by
      rw [mul_assoc, div_mul_cancel₀ _ hne]
    have e2 : ((2:ℝ)^d * (1 / |M.det|)) * |M.det| = (2:ℝ)^d := by
      rw [mul_assoc, one_div, inv_mul_cancel₀ hne, mul_one]
    rw [e1, e2] at hfinal
    exact hfinal


end Work.BW.Minkowski2

end

/- SOURCE: Submission.Work.BW.minkowski_second_l1 -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Minkowski's second inequality for the weighted `ℓ¹` body

Minkowski's second inequality for the lattice `A ℤⁿ` (`A` an integer matrix with `det A ≠ 0`) and
the weighted `ℓ¹` body `{x | ∑ᵢ cᵢ |xᵢ| ≤ 1}` (`cᵢ > 0`):

`∏ j, succMin (latOf A) (wl1 c) (j+1) ≤ n! * |det A| * ∏ i, c i`.

Assembly:

* `Work.BW.basisRed_bridge` identifies the successive minima of `A ℤⁿ` with respect to `wl1 c`
  with those of `ℤⁿ` with respect to the weighted norm `wNorm A c = wl1 c ∘ A`;
* `Work.BW.Minkowski2.volume_wNorm_ball` computes the volume of the unit ball of that norm:
  `2 ^ n / (n! * (∏ i, c i) * |det A|)`;
* `Work.BW.Minkowski2.minkowski_second_lattice` is Minkowski's second inequality for the
  standard lattice `ℤⁿ` and a symmetric convex body `K`:
  `(∏ j, succMinBody (latOf 1) K (j+1)) * volume.real K ≤ 2 ^ n`;
* `Work.BW.Minkowski2.wNorm_bound_of_int` specialises it to `K = {y | wNorm A c y ≤ 1}` and
  converts `succMinBody (latOf 1)` into `succMinL (wNorm A c)`.

Dividing the second inequality by the volume of `{wNorm A c ≤ 1}` (which is
`2 ^ n / (n! * (∏ i, c i) * |det A|)`) gives the claim.
-/

namespace Work.BW

theorem minkowski_second_l1 {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    ∏ j : Fin n, Work.BW.succMin (Work.BW.latOf A) (Work.BW.wl1 c) (j.1 + 1)
      ≤ (n.factorial : ℝ) * |((A.det : ℤ) : ℝ)| * ∏ i, c i := by
  have hbound := Minkowski2.wNorm_bound_of_int
    (fun d K hKc hsym hKcl hKbd hKi =>
      Minkowski2.minkowski_second_lattice K hKc hsym hKcl hKbd hKi)
    hn A hA c hc
  calc ∏ j : Fin n, Work.BW.succMin (Work.BW.latOf A) (Work.BW.wl1 c) (j.1 + 1)
      = ∏ j : Fin n, Work.BW.succMinL (Work.BW.wNorm A c) (j.1 + 1) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        exact (basisRed_bridge A hA c (j.1 + 1)).symm
    _ ≤ (n.factorial : ℝ) * |((A.det : ℤ) : ℝ)| * ∏ i, c i := hbound

end Work.BW

end

/- SOURCE: Submission.Work.BW.minkowski_basis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# minkowski_basis — Minkowski II + BW L4 (p. 27–28); 3–5k lines, medium risk

**Claim.** Let the lattice `Ω = Aℤⁿ` have `det A ≠ 0`, and let `F(x) = ∑cᵢ|xᵢ|`. Then some basis
`AU` with `U ∈ GL_n(ℤ)` satisfies `∏ F(col_j) ≤ (n!)²/2^{n-1}·|det A|·∏cᵢ`.

**Proof.**
1. `vol{F<1} = 2ⁿ/(n!∏cᵢ)`.
2. Minkowski's second inequality `λ₁⋯λₙ·vol ≤ 2ⁿ det` gives `∏λ ≤ n!∏cᵢ|det A|`.
   * Mathlib has only the **first** convex-body result
     (`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`).
   * The second must be proved. Estermann's or Henk's short proof works, or Davenport's for
     general convex bodies.
3. BW L4 turns successive-minima vectors into a basis with `F(w₁) ≤ λ₁` and `F(w_j) ≤ jλ_j/2`.
   The argument (BW p. 28) is a nearest-integer reduction.

**Tightness.** The constant is exactly consumed at `r = n`: `κ'(n)κ(n) = C(n,d)` with
equality. So do not weaken `(n!)²/2^{n-1}`.

**Used by.** `kummer_reduction` (§9) and `group_reduction` (§10/§21, the primitive forms).
-/

namespace Work.BW

/-- Minkowski's second inequality for the weighted `ℓ¹` body `F(x) = ∑ cᵢ|xᵢ|` combined with BW
L4 (a basis with `F(w₁) ≤ λ₁`, `F(w_j) ≤ jλ_j/2`): the lattice `A ℤⁿ` has a basis
`A U` (`U ∈ GL_n(ℤ)`) with `∏_j F(col_j) ≤ (n!)²/2^{n-1} · |det A| · ∏ cᵢ`. -/
theorem minkowski_basis {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
      ∏ j, (∑ i, c i * |(((A * U) i j : ℤ) : ℝ)|) ≤
        ((n.factorial : ℝ) ^ 2 / 2 ^ (n - 1)) * |((A.det : ℤ) : ℝ)| * ∏ i, c i := by
  -- BW L4: reduce the successive-minima vectors to a basis of the lattice `A ℤⁿ`.
  obtain ⟨U, hU, hUbound⟩ := basis_reduction_l1 hn A hA c hc
  refine ⟨U, hU, ?_⟩
  -- Minkowski's second inequality (sharp form) for the weighted `ℓ¹` body.
  have hMink := minkowski_second_l1 hn A hA c hc
  have hcpos : (0 : ℝ) ≤ (n.factorial : ℝ) / (2 : ℝ) ^ (n - 1) := by positivity
  have hstep : (n.factorial : ℝ) / (2 : ℝ) ^ (n - 1) *
        ∏ j : Fin n, succMin (latOf A) (wl1 c) (j.1 + 1)
      ≤ (n.factorial : ℝ) / (2 : ℝ) ^ (n - 1) *
        ((n.factorial : ℝ) * |((A.det : ℤ) : ℝ)| * ∏ i, c i) :=
    mul_le_mul_of_nonneg_left hMink hcpos
  have hmain : ∏ j, (∑ i, c i * |(((A * U) i j : ℤ) : ℝ)|)
      ≤ ((n.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (n - 1)) * |((A.det : ℤ) : ℝ)| * ∏ i, c i := by
    have h1 : ∏ j, (∑ i, c i * |(((A * U) i j : ℤ) : ℝ)|)
        = ∏ j : Fin n, wl1 c (fun i => (((A * U) i j : ℤ) : ℝ)) := rfl
    rw [h1]
    refine le_trans hUbound (le_trans hstep ?_)
    exact le_of_eq (by ring)
  exact hmain

end Work.BW

end

/- SOURCE: Submission.Work.BW.det_cols_eq_sign_minorJ -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Determinant of the square submatrix of `M` whose columns are the (distinct) columns `c b` of
`J`: it equals `± minorJ M J hJ`. -/
theorem det_cols_eq_sign_minorJ {ρ r : ℕ} (M : Fin ρ → Fin r → ℤ) {J : Finset (Fin r)}
    (hJ : J.card = ρ) {c : Fin ρ → Fin r} (hc : Function.Injective c) (hcJ : ∀ b, c b ∈ J) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Matrix.det (fun a b => (M a (c b) : ℝ)) = ε * ((minorJ M J hJ : ℤ) : ℝ) := by
  classical
  -- `c` is an injection from `Fin ρ` into `J`, hence (finite equal cardinals) a bijection onto `J`.
  let f : Fin ρ → ↥J := fun b => ⟨c b, hcJ b⟩
  have hf_inj : Function.Injective f := fun a b h => hc (Subtype.ext_iff.mp h)
  -- the permutation of `Fin ρ` that reorders the increasing enumeration of `J` into `c`.
  let σ : Equiv.Perm (Fin ρ) :=
    Equiv.ofBijective (fun b => (J.orderIsoOfFin hJ).symm (f b))
      ⟨fun a b h => hf_inj ((J.orderIsoOfFin hJ).symm.injective h),
        Finite.injective_iff_surjective.mp
          (fun a b h => hf_inj ((J.orderIsoOfFin hJ).symm.injective h))⟩
  have hσ : ∀ b, J.orderEmbOfFin hJ (σ b) = c b := by
    intro b
    have h1 : (J.orderIsoOfFin hJ) (σ b) = f b := by
      show (J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).symm (f b)) = f b
      exact OrderIso.apply_symm_apply _ _
    have h2 := congrArg Subtype.val h1
    simpa [f] using h2
  -- the matrix of the `J.orderEmbOfFin`-indexed columns, over `ℤ` and over `ℝ`.
  let M' : Matrix (Fin ρ) (Fin ρ) ℤ := fun a b => M a (J.orderEmbOfFin hJ b)
  let A : Matrix (Fin ρ) (Fin ρ) ℝ := fun a b => (M a (J.orderEmbOfFin hJ b) : ℝ)
  have hB : (fun a b => (M a (c b) : ℝ)) = A.submatrix id σ := by
    ext a b
    rw [Matrix.submatrix_apply]
    show (M a (c b) : ℝ) = (M a (J.orderEmbOfFin hJ (σ b)) : ℝ)
    rw [hσ b]
  have hmin : minorJ M J hJ = M'.det := rfl
  have hA : A.det = ((minorJ M J hJ : ℤ) : ℝ) := by
    rw [hmin, Int.cast_det]
    rfl
  refine ⟨(Equiv.Perm.sign σ : ℝ), ?_, ?_⟩
  · -- the sign of a permutation of `ℤ` is `±1`.
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · left; rw [h]; simp
    · right; rw [h]; norm_num
  · rw [hB, Matrix.det_permute', hA]

end Work.BW

end

/- SOURCE: Submission.Work.BW.det_updateCol_eq_sign_minorJ -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Cramer's determinant step: for a `ρ × r` integer matrix `M`, a `ρ`-element column set `J` and
an index `i ∉ J`, replacing the `b`-th column of the `ρ × ρ` submatrix on `J` by the `i`-th column
of `M` produces the minor on the column set `(J \ {c_b}) ∪ {i}` (`c_b = J.orderEmbOfFin hJ b`), up
to sign. -/
theorem det_updateCol_eq_sign_minorJ {ρ r : ℕ} (M : Fin ρ → Fin r → ℤ)
    {J : Finset (Fin r)} (hJ : J.card = ρ) {i : Fin r} (hi : i ∉ J) (b : Fin ρ) :
    ∃ (hcard : (insert i (J.erase (J.orderEmbOfFin hJ b))).card = ρ) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧
      (Matrix.updateCol (fun k l : Fin ρ => (M k (J.orderEmbOfFin hJ l) : ℝ)) b
          (fun k => (M k i : ℝ))).det =
        ε * ((minorJ M (insert i (J.erase (J.orderEmbOfFin hJ b))) hcard : ℤ) : ℝ) := by
  classical
  -- The new column set `J' = insert i (J.erase c_b)` has cardinality `ρ`, because `i ∉ J`.
  have hcbJ : J.orderEmbOfFin hJ b ∈ J := J.orderEmbOfFin_mem hJ b
  have hcard : (insert i (J.erase (J.orderEmbOfFin hJ b))).card = ρ := by
    rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hcbJ, hJ]
    have hb := b.isLt
    omega
  -- The column map of the updated matrix: column `b` is replaced by the `i`-th column of `M`.
  let c : Fin ρ → Fin r := fun l => if l = b then i else J.orderEmbOfFin hJ l
  have hc : Function.Injective c := by
    intro l1 l2 h
    simp only [c] at h
    by_cases h1 : l1 = b
    · rw [if_pos h1] at h
      by_cases h2 : l2 = b
      · rw [if_pos h2] at h; rw [h1, h2]
      · rw [if_neg h2] at h
        exact absurd (h ▸ J.orderEmbOfFin_mem hJ l2) hi
    · rw [if_neg h1] at h
      by_cases h2 : l2 = b
      · rw [if_pos h2] at h
        exact absurd (h ▸ J.orderEmbOfFin_mem hJ l1) hi
      · rw [if_neg h2] at h
        exact (J.orderEmbOfFin hJ).injective h
  have hcJ' : ∀ l, c l ∈ insert i (J.erase (J.orderEmbOfFin hJ b)) := by
    intro l
    by_cases hl : l = b
    · dsimp only [c]; rw [if_pos hl]; exact Finset.mem_insert_self _ _
    · dsimp only [c]; rw [if_neg hl]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨fun hh => hl ((J.orderEmbOfFin hJ).injective hh), J.orderEmbOfFin_mem hJ l⟩))
  -- Apply the column-permutation lemma to the column map `c` and the set `J'`.
  obtain ⟨ε, hε, hdet⟩ := det_cols_eq_sign_minorJ M hcard hc hcJ'
  refine ⟨hcard, ε, hε, ?_⟩
  have hmat : Matrix.updateCol (fun k l : Fin ρ => (M k (J.orderEmbOfFin hJ l) : ℝ)) b
        (fun k => (M k i : ℝ)) = fun a l => (M a (c l) : ℝ) := by
    ext a l
    by_cases hl : l = b
    · simp [Matrix.updateCol, Function.update, hl, c]
    · simp [Matrix.updateCol, Function.update, hl, c]
  rw [hmat, hdet]

end Work.BW

end

/- SOURCE: Submission.Work.BW.hmax_move -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Moving the weight across the maximising inequality: if `J` maximises `|Δ_{J'}| ∏_{J'} a` over
all `ρ`-element `J'`, and `i ∉ J`, `c ∈ J`, then `a i · |Δ_{(J\{c})∪{i}}| ≤ a c · |Δ_J|`. -/
theorem hmax_move {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (J : Finset (Fin r)) (hJ : J.card = ρ)
    (hmax : ∀ (J' : Finset (Fin r)) (hJ' : J'.card = ρ),
      |(minorJ M J' hJ' : ℝ)| * ∏ i ∈ J', a i ≤ |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i)
    {i : Fin r} (hi : i ∉ J) {c : Fin r} (hc : c ∈ J)
    (hcard : (insert i (J.erase c)).card = ρ) :
    a i * |(minorJ M (insert i (J.erase c)) hcard : ℝ)| ≤ a c * |(minorJ M J hJ : ℝ)| := by
  have hi' : i ∉ J.erase c := by simp [Finset.mem_erase, hi]
  have hc' : c ∉ J.erase c := by simp
  -- Split off the moved index and the replaced index from the two products.
  have h1 : ∏ x ∈ insert i (J.erase c), a x = a i * ∏ x ∈ J.erase c, a x :=
    Finset.prod_insert hi'
  have h2 : ∏ x ∈ J, a x = a c * ∏ x ∈ J.erase c, a x := by
    conv_lhs => rw [← Finset.insert_erase hc]
    rw [Finset.prod_insert hc']
  -- Apply maximality to the competitor `(J \ {c}) ∪ {i}`.
  have key := hmax (insert i (J.erase c)) hcard
  rw [h1, h2] at key
  have hp_pos : 0 < ∏ x ∈ J.erase c, a x := Finset.prod_pos (fun x _ => ha x)
  rw [← mul_assoc, ← mul_assoc] at key
  have key2 := (mul_le_mul_iff_of_pos_right hp_pos).mp key
  calc a i * |(minorJ M (insert i (J.erase c)) hcard : ℝ)|
      = |(minorJ M (insert i (J.erase c)) hcard : ℝ)| * a i := by ring
    _ ≤ |(minorJ M J hJ : ℝ)| * a c := key2
    _ = a c * |(minorJ M J hJ : ℝ)| := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.cramer_dominated -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix

namespace Work.BW

/-- Cramer domination on the ℝ-span of the rows of `M`: when `J` maximises `|Δ_J| ∏_{J} a`, every
coordinate of every vector in the span is dominated by the weighted sum over the coordinates in
`J`. -/
theorem cramer_dominated {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (J : Finset (Fin r)) (hJ : J.card = ρ)
    (hmax : ∀ (J' : Finset (Fin r)) (hJ' : J'.card = ρ),
      |(minorJ M J' hJ' : ℝ)| * ∏ i ∈ J', a i ≤ |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i)
    (hΔ : minorJ M J hJ ≠ 0) (q : Fin ρ → ℝ) (i : Fin r) :
    a i * |∑ k, q k * (M k i : ℝ)| ≤ ∑ i' ∈ J, a i' * |∑ k, q k * (M k i' : ℝ)| := by
  classical
  -- Write `M qᵀ` as the function `v` so that the goal only involves `v`.
  change a i * |(fun j : Fin r => ∑ k, q k * (M k j : ℝ)) i| ≤
    ∑ i' ∈ J, a i' * |(fun j : Fin r => ∑ k, q k * (M k j : ℝ)) i'|
  set v : Fin r → ℝ := fun j => ∑ k, q k * (M k j : ℝ) with hvdef
  by_cases hi : i ∈ J
  · -- If `i ∈ J`, the left hand side is one term of the sum.
    exact Finset.single_le_sum (fun i' _ => mul_nonneg (le_of_lt (ha i')) (abs_nonneg _)) hi
  · -- Otherwise, Cramer's rule expresses `v i` in the basis of the `J`-columns.
    let M' : Matrix (Fin ρ) (Fin ρ) ℤ := fun k b => M k (J.orderEmbOfFin hJ b)
    let A : Matrix (Fin ρ) (Fin ρ) ℝ := fun k b => (M k (J.orderEmbOfFin hJ b) : ℝ)
    let w : Fin ρ → ℝ := fun k => (M k i : ℝ)
    -- `A` is the `J`-column submatrix of `M`, and `A.det = Δ_J`.
    have hAdet : A.det = ((minorJ M J hJ : ℤ) : ℝ) := by
      have h2 : A = (Int.castRingHom ℝ).mapMatrix M' := rfl
      rw [h2, (RingHom.map_det (Int.castRingHom ℝ) M').symm]
      rfl
    have hAne : A.det ≠ 0 := by
      rw [hAdet, Int.cast_ne_zero]
      exact hΔ
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAne
    -- `x` solves `A x = w`, so `v i = ∑_b u_b x_b` with `u = Aᵀ q`.
    set x : Fin ρ → ℝ := A⁻¹ *ᵥ w with hxdef
    set u : Fin ρ → ℝ := fun b => ∑ k, q k * A k b with hudef
    have hAx : A *ᵥ x = w := by
      rw [hxdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    have hu_v : ∀ b, u b = v (J.orderEmbOfFin hJ b) := by
      intro b
      rw [hudef, hvdef]
    -- The Cramer identity `v i = ∑_b u_b x_b`.
    have hkey : v i = ∑ b, u b * x b := by
      have h1 : v i = ∑ k, q k * w k := by rw [hvdef]
      have h2 : ∑ b, u b * x b = ∑ k, q k * w k := by
        calc ∑ b, u b * x b
            = ∑ b, (∑ k, q k * A k b) * x b := by rw [hudef]
          _ = ∑ b, ∑ k, (q k * A k b) * x b := by simp only [Finset.sum_mul]
          _ = ∑ k, ∑ b, (q k * A k b) * x b := Finset.sum_comm
          _ = ∑ k, q k * ∑ b, A k b * x b := by
                apply Finset.sum_congr rfl; intro k _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro b _
                ring
          _ = ∑ k, q k * (A *ᵥ x) k := by
                apply Finset.sum_congr rfl; intro k _
                rw [Matrix.mulVec_apply]
                simp [dotProduct, Matrix.row_apply]
          _ = ∑ k, q k * w k := by rw [hAx]
      rw [h1, h2]
    have habs : |∑ b, u b * x b| ≤ ∑ b, |u b| * |x b| := by
      calc |∑ b, u b * x b| ≤ ∑ b, |u b * x b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b, |u b| * |x b| := by simp only [abs_mul]
    -- Each Cramer coefficient is dominated: `a i |x b| ≤ a c_b`, `c_b = J.orderEmbOfFin hJ b`.
    have per_b (b : Fin ρ) : a i * |x b| ≤ a (J.orderEmbOfFin hJ b) := by
      obtain ⟨hcard, ε, hε, hdet⟩ := det_updateCol_eq_sign_minorJ M hJ hi b
      have hCramer : A.det * x b = (Matrix.updateCol A b w).det := by
        have h := congr_fun (Matrix.det_smul_inv_mulVec_eq_cramer A w hunit) b
        rw [← hxdef, Matrix.cramer_apply] at h
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have hmul : A.det * x b
          = ε * ((minorJ M (insert i (J.erase (J.orderEmbOfFin hJ b))) hcard : ℤ) : ℝ) := by
        rw [hCramer]
        exact hdet
      have hεabs : |ε| = 1 := by rcases hε with h | h <;> simp [h]
      have habs' : |A.det| * |x b|
          = |((minorJ M (insert i (J.erase (J.orderEmbOfFin hJ b))) hcard : ℤ) : ℝ)| := by
        have h := congrArg abs hmul
        rw [abs_mul, abs_mul, hεabs, one_mul] at h
        exact h
      have hmove := hmax_move M a ha J hJ hmax hi (Finset.orderEmbOfFin_mem J hJ b) hcard
      rw [← habs', ← hAdet] at hmove
      have hpos : 0 < |A.det| := abs_pos.mpr hAne
      have h2 : (a i * |x b|) * |A.det| ≤ a (J.orderEmbOfFin hJ b) * |A.det| := by
        nlinarith [hmove]
      exact le_of_mul_le_mul_right h2 hpos
    have hbound : a i * |v i| ≤ ∑ b, a (J.orderEmbOfFin hJ b) * |u b| := by
      rw [hkey]
      calc a i * |∑ b, u b * x b|
          ≤ a i * ∑ b, |u b| * |x b| := mul_le_mul_of_nonneg_left habs (le_of_lt (ha i))
        _ = ∑ b, a i * (|u b| * |x b|) := by rw [Finset.mul_sum]
        _ ≤ ∑ b, a (J.orderEmbOfFin hJ b) * |u b| := by
              apply Finset.sum_le_sum; intro b _
              calc a i * (|u b| * |x b|) = (a i * |x b|) * |u b| := by ring
                _ ≤ a (J.orderEmbOfFin hJ b) * |u b| :=
                    mul_le_mul_of_nonneg_right (per_b b) (abs_nonneg _)
    have hsum : (∑ b, a (J.orderEmbOfFin hJ b) * |u b|)
        = ∑ i' ∈ J, a i' * |v i'| := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J hJ]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro b _
      rw [hu_v b]
      rfl
    calc a i * |v i| ≤ ∑ b, a (J.orderEmbOfFin hJ b) * |u b| := hbound
      _ = ∑ i' ∈ J, a i' * |v i'| := hsum

end Work.BW

end

/- SOURCE: Submission.Work.BW.prim_basis_from_minors -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Block C1: a Minkowski-reduced primitive basis from maximal minors

`Work.BW.prim_basis_from_minors`. Let `L` be the saturated rank-`ρ` lattice in `ℤ^r` spanned by the
rows of `M`, and let `J` maximise `|Δ_J| ∏_{i∈J} aᵢ` over the `ρ`-element sets of columns. The
proof projects `L` to the coordinates in `J` (an isomorphism onto a sublattice of `ℤ^ρ` of
covolume `|Δ_J|`), applies `Work.BW.minkowski_basis` to that projection with the weights
`a|_{J}`, and lifts the resulting basis `U` back to `M' = Uᵀ M`. Cramer's rule on the `J`-columns of
`M` shows that every lattice vector `x` satisfies `aᵢ|xᵢ| ≤ ∑_{j∈J} aⱼ|xⱼ|` for `i ∉ J`
(this is `Work.BW.cramer_dominated`, whose bound on the Cramer coefficients is exactly the
maximality of `J` through `Work.BW.det_cols_eq_sign_minorJ`), whence
`∑ᵢ aᵢ|xᵢ| ≤ r ∑_{j∈J} aⱼ|xⱼ|` and the two bounds multiply to the stated constant.

Nonvanishing of `Δ_J` is not a hypothesis: `Work.BW.exists_det_submatrix_ne_zero` supplies a
nonzero minor, and maximality then forces `Δ_J ≠ 0`.
-/

open Matrix

namespace Work.BW

/-- Block C1. For a saturated rank-`ρ` lattice with basis rows `M` and weights `a > 0`, let `J`
maximise `|Δ_J| ∏_{i∈J} aᵢ`. Then the lattice has a basis `M'` with
`∏_j ∑ᵢ aᵢ|M'_{ji}| ≤ 2^{1-ρ} (ρ!)² r^ρ |Δ_J| ∏_{i∈J} aᵢ`. Route: Cramer gives
`aᵢ|xᵢ| ≤ ∑_{j∈J} aⱼ|xⱼ|` on the lattice span, so `∑ aᵢ|xᵢ| ≤ r ∑_{j∈J} aⱼ|xⱼ|`; apply
`minkowski_basis` to the projection on the `J` coordinates (covolume `|Δ_J|`) and lift. -/
theorem prim_basis_from_minors {r ρ : ℕ} (hρ : 1 ≤ ρ) (hρr : ρ ≤ r) (M : Fin ρ → Fin r → ℤ)
    (hM : PrimSys M) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (J : Finset (Fin r)) (hJ : J.card = ρ)
    (hmax : ∀ (J' : Finset (Fin r)) (hJ' : J'.card = ρ),
      |(minorJ M J' hJ' : ℝ)| * ∏ i ∈ J', a i ≤ |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i) :
    ∃ M' : Fin ρ → Fin r → ℤ, PrimSys M' ∧
      Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
      ∏ j, ∑ i, a i * |(M' j i : ℝ)| ≤
        (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ *
          |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i := by
  -- Step 1: the maximising minor does not vanish
  have hΔ : minorJ M J hJ ≠ 0 := by
    obtain ⟨J', hJ', hdet⟩ := exists_det_submatrix_ne_zero (K := ℚ)
      (A := fun j i => (M j i : ℚ)) hM.1
    have hbridge : ∀ (f : Fin ρ → Fin r),
        ((Matrix.det (fun a b : Fin ρ => M a (f b)) : ℤ) : ℚ)
          = (Matrix.submatrix (fun j i => (M j i : ℚ)) id f).det := by
      intro f
      have h' : ((Matrix.det (fun a b : Fin ρ => M a (f b)) : ℤ) : ℚ)
          = (Matrix.map (fun a b : Fin ρ => M a (f b)) (fun z : ℤ => (z : ℚ))).det :=
        Int.cast_det (fun a b : Fin ρ => M a (f b))
      have hmat : Matrix.map (fun a b : Fin ρ => M a (f b)) (fun z : ℤ => (z : ℚ))
          = Matrix.submatrix (fun j i => (M j i : ℚ)) id f := rfl
      rw [h', hmat]
    have hdet1 : ((minorJ M J' hJ' : ℤ) : ℚ) ≠ 0 := by
      show ((Matrix.det (fun a b : Fin ρ => M a (J'.orderEmbOfFin hJ' b)) : ℤ) : ℚ) ≠ 0
      rw [hbridge (J'.orderEmbOfFin hJ')]
      exact hdet
    have hmin_ne : minorJ M J' hJ' ≠ 0 := fun h0 => hdet1 (by simp [h0])
    have hpos : 0 < |(minorJ M J' hJ' : ℝ)| * ∏ i ∈ J', a i := by
      refine mul_pos ?_ (Finset.prod_pos (fun i _ => ha i))
      rw [abs_pos]
      exact_mod_cast hmin_ne
    have hpos2 : 0 < |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i := lt_of_lt_of_le hpos (hmax J' hJ')
    have h3 : (0 : ℝ) < ∏ i ∈ J, a i := Finset.prod_pos (fun i _ => ha i)
    have hpos3 : 0 < |(minorJ M J hJ : ℝ)| := by nlinarith [hpos2, h3]
    exact fun h0 => by simp [h0] at hpos3
  -- Step 2: Minkowski on the projection to the coordinates of J
  let N : Matrix (Fin ρ) (Fin ρ) ℤ := (fun a b : Fin ρ => M a (J.orderEmbOfFin hJ b))ᵀ
  have hNd : N.det = minorJ M J hJ :=
    Matrix.det_transpose (fun a b : Fin ρ => M a (J.orderEmbOfFin hJ b))
  have hNne : N.det ≠ 0 := by rw [hNd]; exact hΔ
  let c : Fin ρ → ℝ := fun i => a (J.orderEmbOfFin hJ i)
  have hcpos : ∀ i, 0 < c i := fun i => ha _
  have hρpos : 0 < ρ := lt_of_lt_of_le Nat.zero_lt_one hρ
  obtain ⟨U, hUunit, hmink⟩ := minkowski_basis hρpos N hNne c hcpos
  have hcprod : ∏ i, c i = ∏ i ∈ J, a i := by
    have h := Finset.prod_image (s := Finset.univ)
      (g := (J.orderEmbOfFin hJ : Fin ρ → Fin r)) (f := fun i => a i)
      (by intro x _ y _ hxy; exact (J.orderEmbOfFin hJ).injective hxy)
    rw [Finset.image_orderEmbOfFin_univ J hJ] at h
    simp only [c]
    exact h.symm
  -- Step 3: the lifted basis
  let M' : Fin ρ → Fin r → ℤ := fun j i => ∑ k, U k j * M k i
  have hAU : ∀ (i j : Fin ρ), (N * U) i j = M' j (J.orderEmbOfFin hJ i) := by
    intro i j
    simp only [N, M', Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  -- Step 4: pointwise domination, then the product bound
  have hMi : ∀ (j : Fin ρ) (i : Fin r),
      (M' j i : ℝ) = ∑ k, (U k j : ℝ) * (M k i : ℝ) := by
    intro j i
    simp only [M']
    push_cast
    rfl
  have hpt : ∀ j : Fin ρ, ∑ i, a i * |(M' j i : ℝ)| ≤
      (r : ℝ) * (∑ i, c i * |(((N * U) i j : ℤ) : ℝ)|) := by
    intro j
    have h1 : ∀ i : Fin r, a i * |(M' j i : ℝ)| ≤ ∑ i' ∈ J, a i' * |(M' j i' : ℝ)| := by
      intro i
      have hcd := cramer_dominated M a ha J hJ hmax hΔ (fun k => (U k j : ℝ)) i
      simp only [hMi] at hcd ⊢
      exact hcd
    calc ∑ i, a i * |(M' j i : ℝ)| ≤ ∑ i, ∑ i' ∈ J, a i' * |(M' j i' : ℝ)| :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = (r : ℝ) * ∑ i' ∈ J, a i' * |(M' j i' : ℝ)| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (r : ℝ) * ∑ i, c i * |(((N * U) i j : ℤ) : ℝ)| := by
          congr 1
          have h := Finset.sum_image (s := Finset.univ)
            (g := (J.orderEmbOfFin hJ : Fin ρ → Fin r))
            (f := fun i' => a i' * |(M' j i' : ℝ)|)
            (by intro x _ y _ hxy; exact (J.orderEmbOfFin hJ).injective hxy)
          rw [Finset.image_orderEmbOfFin_univ J hJ] at h
          rw [h]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp only [c, hAU x j]
  have hfin : ∏ j, ∑ i, a i * |(M' j i : ℝ)| ≤
      (r : ℝ) ^ ρ * ∏ j, (∑ i, c i * |(((N * U) i j : ℤ) : ℝ)|) := by
    calc ∏ j, ∑ i, a i * |(M' j i : ℝ)|
        ≤ ∏ j, ((r : ℝ) * ∑ i, c i * |(((N * U) i j : ℤ) : ℝ)|) :=
          Finset.prod_le_prod
            (fun j _ => Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (ha i)) (abs_nonneg _)))
            (fun j _ => hpt j)
      _ = (r : ℝ) ^ ρ * ∏ j, (∑ i, c i * |(((N * U) i j : ℤ) : ℝ)|) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmink' : ∏ j, (∑ i, c i * |(((N * U) i j : ℤ) : ℝ)|) ≤
      ((ρ.factorial : ℝ) ^ 2 / 2 ^ (ρ - 1)) * |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i := by
    rw [← hcprod, ← hNd]
    exact hmink
  have hbound : ∏ j, ∑ i, a i * |(M' j i : ℝ)| ≤
      (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ *
        |(minorJ M J hJ : ℝ)| * ∏ i ∈ J, a i := by
    refine le_trans hfin (le_trans (mul_le_mul_of_nonneg_left hmink' (by positivity)) ?_)
    have h2 : (2 : ℝ) ^ (1 - (ρ : ℤ)) = ((2 : ℝ) ^ (ρ - 1))⁻¹ := by
      have h1 : (1 : ℤ) - (ρ : ℤ) = -(((ρ - 1 : ℕ)) : ℤ) := by omega
      calc (2 : ℝ) ^ (1 - (ρ : ℤ)) = (2 : ℝ) ^ (-(((ρ - 1 : ℕ)) : ℤ)) := by rw [h1]
        _ = ((2 : ℝ) ^ (((ρ - 1 : ℕ)) : ℤ))⁻¹ := _root_.zpow_neg (2 : ℝ) ((ρ - 1 : ℕ) : ℤ)
        _ = ((2 : ℝ) ^ (ρ - 1))⁻¹ := by rw [zpow_natCast]
    refine le_of_eq ?_
    rw [h2, div_eq_mul_inv]
    ring
  -- Step 5: invertibility of U over ℤ
  obtain ⟨V, hUV, hVU⟩ : ∃ V : Matrix (Fin ρ) (Fin ρ) ℤ, U * V = 1 ∧ V * U = 1 := by
    have hUi : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hUunit
    obtain ⟨u, hu⟩ : ∃ u : (Matrix (Fin ρ) (Fin ρ) ℤ)ˣ, (u : Matrix (Fin ρ) (Fin ρ) ℤ) = U :=
      ⟨hUi.unit, IsUnit.unit_spec hUi⟩
    exact ⟨↑(u⁻¹), by rw [← hu]; exact Units.mul_inv u, by rw [← hu]; exact Units.inv_mul u⟩
  have hspan : Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      have hx : (M' j : Fin r → ℤ) = ∑ k, (U k j) • (M k) := by
        ext i
        simp [M', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx]
      exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      have hkey : ∀ l : Fin ρ, ∑ k, V k j * U l k = if j = l then 1 else 0 := by
        intro l
        have h1 : (Vᵀ * Uᵀ : Matrix (Fin ρ) (Fin ρ) ℤ) = 1 := by
          rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
        have h2 := congr_fun (congr_fun h1 j) l
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h2
      have hsumi : ∀ i, ∑ k, V k j * (∑ l, U l k * M l i) = M j i := by
        intro i
        calc ∑ k, V k j * (∑ l, U l k * M l i)
            = ∑ k, ∑ l, V k j * U l k * M l i := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun l _ => by ring)
          _ = ∑ l, ∑ k, V k j * U l k * M l i := Finset.sum_comm
          _ = ∑ l, (∑ k, V k j * U l k) * M l i := by
              exact Finset.sum_congr rfl (fun l _ => (Finset.sum_mul _ _ _).symm)
          _ = M j i := by
              rw [Finset.sum_eq_single j]
              · simp [hkey j]
              · intro l _ hl; rw [hkey l, if_neg (fun h => hl h.symm), zero_mul]
              · intro hj; exact absurd (Finset.mem_univ j) hj
      have hx : (M j : Fin r → ℤ) = ∑ k, (V k j) • (M' k) := by
        ext i
        simp only [M', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (hsumi i).symm
      rw [hx]
      exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hliM : ∀ (g' : Fin ρ → ℚ), (∑ k, g' k • (fun i => (M k i : ℚ))) = 0 → ∀ k, g' k = 0 := by
    have h := hM.1
    rwa [Fintype.linearIndependent_iff] at h
  refine ⟨M', ⟨?_, ?_⟩, hspan, hbound⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg' : ∀ i, ∑ j, g j * (M' j i : ℚ) = 0 := by
      intro i
      have h := congr_fun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hsum : ∑ k, (∑ j, (U k j : ℚ) * g j) • (fun i => (M k i : ℚ)) = 0 := by
      funext i
      have hstep : ∑ k, (∑ j, (U k j : ℚ) * g j) * ((M k i : ℤ) : ℚ)
          = ∑ j, g j * ((M' j i : ℤ) : ℚ) := by
        simp only [M']
        push_cast
        calc ∑ k, (∑ j, ↑(U k j) * g j) * ↑(M k i)
            = ∑ k, ∑ j, (↑(U k j) * g j) * ↑(M k i) := by
              refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.sum_mul]
          _ = ∑ j, ∑ k, (↑(U k j) * g j) * ↑(M k i) := Finset.sum_comm
          _ = ∑ j, g j * ∑ k, ↑(U k j) * ↑(M k i) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun k _ => by ring)
      calc (∑ k, (∑ j, (U k j : ℚ) * g j) • (fun i => (M k i : ℚ))) i
          = ∑ k, (∑ j, (U k j : ℚ) * g j) * ((M k i : ℤ) : ℚ) := by
            simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = ∑ j, g j * ((M' j i : ℤ) : ℚ) := hstep
        _ = 0 := hg' i
    have hgg' : ∀ k, (∑ j, (U k j : ℚ) * g j) = 0 := fun k => hliM _ hsum k
    have hgid : g j = ∑ k, (V j k : ℚ) * (∑ l, (U k l : ℚ) * g l) := by
      have hkey : ∀ l : Fin ρ, ∑ k, (V j k : ℚ) * (U k l : ℚ) = if j = l then 1 else 0 := by
        intro l
        have h2 := congr_fun (congr_fun hVU j) l
        simp only [Matrix.mul_apply, Matrix.one_apply] at h2
        have h3 := congrArg (fun z : ℤ => (z : ℚ)) h2
        push_cast at h3
        simpa using h3
      rw [eq_comm]
      calc ∑ k, (V j k : ℚ) * (∑ l, (U k l : ℚ) * g l)
          = ∑ k, ∑ l, (V j k : ℚ) * ((U k l : ℚ) * g l) := by
            refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.mul_sum]
        _ = ∑ l, ∑ k, (V j k : ℚ) * ((U k l : ℚ) * g l) := Finset.sum_comm
        _ = ∑ l, (∑ k, (V j k : ℚ) * (U k l : ℚ)) * g l := by
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = g j := by
            rw [Finset.sum_eq_single j]
            · simp [hkey j]
            · intro l _ hl; rw [hkey l, if_neg (fun h => hl h.symm), zero_mul]
            · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hgid]
    exact Finset.sum_eq_zero (fun k _ => by rw [hgg' k, mul_zero])
  · intro x m hm hx
    rw [hspan] at hx ⊢
    exact hM.2 x m hm hx


end Work.BW

end

/- SOURCE: Submission.Work.BW.DefsMP -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Definitions for the partial-degeneracy reduction in `multiplicity_prop` (install next to
`DefsMult` as `Submission/Work/BW/DefsMP.lean`, namespace `Work.BW`). `σ : Fin N' → Fin r`
enumerates (increasingly) the torus coordinates `i` with `𝒟 (i.succ) ≥ 1`. -/

/-- Index map `Fin (N'+1) → Fin (r+1)`: `0 ↦ 0`, `j.succ ↦ (σ j).succ`. -/
def liftIdx {N' r : ℕ} (σ : Fin N' → Fin r) : Fin (N' + 1) → Fin (r + 1) :=
  fun i => Fin.cases (motive := fun _ => Fin (r + 1)) 0 (fun j => (σ j).succ) i

/-- Extension by zero of a lattice basis on the coordinates `range σ` to all of `Fin r`. -/
noncomputable def extM {N' r ρ : ℕ} (σ : Fin N' → Fin r) (M' : Fin ρ → Fin N' → ℤ) :
    Fin ρ → Fin r → ℤ :=
  fun j => Function.extend σ (M' j) 0

end Work.BW

end

/- SOURCE: Submission.Work.BW.zeroDeg_reduce -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity_prop partial-degeneracy reduction; MULT_PROP_CHECK.md below). Your node is `zeroDeg_reduce`. Definitions: Submission.Work.BW.DefsMP (liftIdx, extM; imports DefsB). Import siblings; do not reprove them.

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

/-! ### Auxiliary lemmas for `zeroDeg_reduce` -/

/-- `liftIdx σ` sends `0` to `0`. -/
lemma zeroDeg_liftIdx_zero {N' r : ℕ} (σ : Fin N' → Fin r) : liftIdx σ 0 = 0 := rfl

/-- `liftIdx σ` sends `j.succ` to `(σ j).succ`. -/
lemma zeroDeg_liftIdx_succ {N' r : ℕ} (σ : Fin N' → Fin r) (j : Fin N') :
    liftIdx σ j.succ = (σ j).succ := rfl

/-- `liftIdx σ` is injective whenever `σ` is. -/
lemma zeroDeg_liftIdx_injective {N' r : ℕ} {σ : Fin N' → Fin r} (hσ : Function.Injective σ) :
    Function.Injective (liftIdx σ) := by
  intro a b h
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨k, rfl⟩
    · rfl
    · simp only [liftIdx, Fin.cases_zero, Fin.cases_succ] at h
      exact absurd h.symm (Fin.succ_ne_zero (σ k))
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨k, rfl⟩
    · simp only [liftIdx, Fin.cases_zero, Fin.cases_succ] at h
      exact absurd h (Fin.succ_ne_zero (σ j))
    · simp only [liftIdx, Fin.cases_succ, Fin.succ_inj] at h
      rw [hσ h]

/-- Reindex a sum from `Fin r` to `Fin N'` along an injective `σ`, when the summand vanishes
off the range of `σ`. -/
lemma zeroDeg_sum_range_eq {A : Type*} [AddCommMonoid A] {N' r : ℕ} (σ : Fin N' → Fin r)
    (hσ : Function.Injective σ) (G : Fin r → A) (hG : ∀ i, i ∉ Set.range σ → G i = 0) :
    ∑ i : Fin r, G i = ∑ j : Fin N', G (σ j) := by
  have h1 : (Finset.univ.filter (fun i : Fin r => i ∈ Set.range σ)).sum G =
      (Finset.univ : Finset (Fin r)).sum G := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hG i hi
  have h2 : (Finset.univ.filter (fun i : Fin r => i ∈ Set.range σ)) =
      (Finset.univ : Finset (Fin N')).map ⟨σ, hσ⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  rw [← h1, h2, Finset.sum_map, Function.Embedding.coeFn_mk]

/-- `derC` commutes with the renaming `liftIdx σ`: the terms of `derC` indexed by coordinates
outside `range σ` vanish, and the remaining ones are the derivatives of the renamed polynomial. -/
lemma zeroDeg_derC_rename_liftIdx {N' r : ℕ} (σ : Fin N' → Fin r)
    (hσ : Function.Injective σ) (v : Fin (r+1) → ℂ) (Q' : MvPolynomial (Fin (N'+1)) ℂ) :
    MvPolynomial.rename (liftIdx σ) (derC (v ∘ liftIdx σ) Q') =
      derC v (MvPolynomial.rename (liftIdx σ) Q') := by
  have hφ : Function.Injective (liftIdx σ) := zeroDeg_liftIdx_injective hσ
  have hvars : ((MvPolynomial.rename (liftIdx σ) Q').vars : Set (Fin (r+1))) ⊆
      Set.range (liftIdx σ) := by
    intro a ha
    have h2 := MvPolynomial.vars_rename (liftIdx σ) Q' ha
    rw [Finset.mem_image] at h2
    obtain ⟨b, _, hb⟩ := h2
    exact ⟨b, hb⟩
  have hG : ∀ i : Fin r, i ∉ Set.range σ →
      MvPolynomial.C (v i.succ) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.succ (MvPolynomial.rename (liftIdx σ) Q') = 0 := by
    intro i hi
    have hmem : i.succ ∉ (MvPolynomial.rename (liftIdx σ) Q').vars := by
      intro hc
      obtain ⟨b, hb⟩ := hvars hc
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · rw [zeroDeg_liftIdx_zero] at hb
        exact absurd hb.symm (Fin.succ_ne_zero i)
      · rw [zeroDeg_liftIdx_succ] at hb
        exact hi ⟨j, Fin.succ_inj.mp hb⟩
    simp [MvPolynomial.pderiv_eq_zero_of_notMem_vars hmem]
  have hpd : ∀ a : Fin (N'+1), MvPolynomial.rename (liftIdx σ) (MvPolynomial.pderiv a Q') =
      MvPolynomial.pderiv (liftIdx σ a) (MvPolynomial.rename (liftIdx σ) Q') :=
    fun a => (MvPolynomial.pderiv_rename hφ a Q').symm
  simp only [derC, map_add, map_mul, map_sum, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Function.comp_apply, hpd, zeroDeg_liftIdx_zero, zeroDeg_liftIdx_succ]
  rw [zeroDeg_sum_range_eq σ hσ _ hG]

/-- Iterated version of `zeroDeg_derC_rename_liftIdx`. -/
lemma zeroDeg_iterate_derC_rename_liftIdx {N' r : ℕ} (σ : Fin N' → Fin r)
    (hσ : Function.Injective σ) (v : Fin (r+1) → ℂ) (n : ℕ)
    (Q' : MvPolynomial (Fin (N'+1)) ℂ) :
    MvPolynomial.rename (liftIdx σ) ((derC (v ∘ liftIdx σ))^[n] Q') =
      (derC v)^[n] (MvPolynomial.rename (liftIdx σ) Q') := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      zeroDeg_derC_rename_liftIdx σ hσ, ih]

/-- `applyW` commutes with the renaming `liftIdx σ` (stated for an arbitrary list of steps). -/
lemma zeroDeg_foldr_rename_applyW {N' r q : ℕ} (σ : Fin N' → Fin r)
    (hσ : Function.Injective σ) (w : Fin q → Fin (r+1) → ℂ) (t : Fin q → ℕ)
    (l : List (Fin q)) (Q' : MvPolynomial (Fin (N'+1)) ℂ) :
    MvPolynomial.rename (liftIdx σ)
        (l.foldr (fun m Q' => (derC ((w m) ∘ liftIdx σ))^[t m] Q') Q') =
      l.foldr (fun m Q => (derC (w m))^[t m] Q) (MvPolynomial.rename (liftIdx σ) Q') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, ih,
      zeroDeg_iterate_derC_rename_liftIdx σ hσ (w a) (t a)]

/-- Partial degeneracy, step 1 (renaming). If `P` has degree `0` in every torus variable outside
`range σ`, it is the rename of a polynomial `P'` in `N' + 1` variables, with the same partial
degrees, and every derivative evaluation transfers: the derivations `derC v` lose only
the terms `C(vᵢ) Yᵢ ∂ᵢ` with `∂ᵢ P = 0`, and `ptTheta θ s ∘ liftIdx σ = ptTheta (θ ∘ σ) s`. Proof:
`MvPolynomial.exists_rename_eq_of_vars_subset_range`, `MvPolynomial.eval_rename`,
`pderiv_rename`, induction along `List.finRange`. Size 0.6–1.2k. -/
theorem zeroDeg_reduce {r N' q : ℕ} (σ : Fin N' → Fin r) (hσ : StrictMono σ)
    (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hZ : ∀ i : Fin r, i ∉ Set.range σ → P.degreeOf i.succ = 0) :
    ∃ P' : MvPolynomial (Fin (N' + 1)) ℂ, MvPolynomial.rename (liftIdx σ) P' = P ∧
      (∀ i, P'.degreeOf i = P.degreeOf (liftIdx σ i)) ∧
      ∀ (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ) (θ : Fin r → ℂ) (s : ℕ),
        MvPolynomial.eval (ptTheta θ s) (applyW w t P) =
          MvPolynomial.eval (ptTheta (θ ∘ σ) s) (applyW (fun k => w k ∘ liftIdx σ) t P') := by
  have hσi : Function.Injective σ := hσ.injective
  have hφ : Function.Injective (liftIdx σ) := zeroDeg_liftIdx_injective hσi
  have hsub : ↑P.vars ⊆ Set.range (liftIdx σ) := by
    intro a ha
    have ha' : P.degreeOf a ≠ 0 := (MvPolynomial.mem_vars_iff_degreeOf_ne_zero).mp ha
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · exact ⟨0, zeroDeg_liftIdx_zero σ⟩
    · have hi : i ∈ Set.range σ := by
        by_contra hc
        exact ha' (hZ i hc)
      obtain ⟨j, hj⟩ := hi
      exact ⟨j.succ, by rw [zeroDeg_liftIdx_succ, hj]⟩
  obtain ⟨P', hP'⟩ :=
    MvPolynomial.exists_rename_eq_of_vars_subset_range P (liftIdx σ) hφ hsub
  refine ⟨P', hP', ?_, ?_⟩
  · intro i
    rw [← hP', MvPolynomial.degreeOf_rename_of_injective hφ i]
  · intro w t θ s
    have key := zeroDeg_foldr_rename_applyW σ hσi w t (List.finRange q) P'
    simp only [applyW]
    rw [← hP', ← key, MvPolynomial.eval_rename]
    have hpt : (ptTheta θ s) ∘ (liftIdx σ) = ptTheta (θ ∘ σ) s := by
      funext a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
        simp [ptTheta, liftIdx, Fin.cases_zero, Fin.cases_succ, Function.comp_apply]
    rw [hpt]

end Work.BW

end

/- SOURCE: Submission.Work.BW.ker_c_eq_span_B -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open BigOperators

namespace Work.BW

/-- If `c : Fin (r - 1) → Fin r → ℚ` has linearly independent rows and `B ≠ 0` lies in the
kernel of the corresponding linear map, then the kernel is exactly the line spanned by `B`. -/
theorem ker_c_eq_span_B {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (B : Fin r → ℤ) (hB : B ≠ 0) (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0) :
    ∀ u : Fin r → ℚ, (∀ m, ∑ i, c m i * u i = 0) →
      ∃ t : ℚ, u = fun i => t * (B i : ℚ) := by
  intro u hu
  -- View `c` as a matrix and the defining system as its `mulVecLin`.
  let M : Matrix (Fin (r - 1)) (Fin r) ℚ := fun m i => c m i
  have hrow : M.row = c := by funext m i; rfl
  have hL : LinearIndependent ℚ M.row := by rw [hrow]; exact hc
  -- The rank of `M` is the number of its (independent) rows, namely `r - 1`.
  have hrank : M.rank = r - 1 := by
    rw [LinearIndependent.rank_matrix hL, Fintype.card_fin]
  let f : (Fin r → ℚ) →ₗ[ℚ] (Fin (r-1) → ℚ) := M.mulVecLin
  have hf : ∀ v : Fin r → ℚ, f v = fun m => ∑ i, c m i * v i := by
    intro v
    funext m
    change M.mulVec v m = ∑ i, c m i * v i
    rw [Matrix.mulVec_apply]
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  -- `B` cast to `ℚ` is a nonzero element of the kernel.
  let Bq : Fin r → ℚ := fun i => (B i : ℚ)
  have hBq_ne : Bq ≠ 0 := by
    intro h0
    apply hB
    funext i
    have h1 : Bq i = 0 := by simpa using congr_fun h0 i
    simp only [Bq] at h1
    exact_mod_cast h1
  have hBq_ker : Bq ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]
    funext m
    simpa [Bq] using hcB m
  have hfinrange : Module.finrank ℚ (LinearMap.range f) = r - 1 := by
    change M.rank = r - 1
    exact hrank
  -- Rank-nullity forces the kernel to be one-dimensional.
  have hnull : Module.finrank ℚ (LinearMap.ker f) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hfinrange, Module.finrank_fin_fun] at hrn
    have hle : Module.finrank ℚ (LinearMap.ker f) ≤ 1 := by omega
    have hge : 1 ≤ Module.finrank ℚ (LinearMap.ker f) := by
      rw [Submodule.one_le_finrank_iff]
      intro hbot
      rw [hbot] at hBq_ker
      exact hBq_ne (by simpa using hBq_ker)
    omega
  have hker_eq : LinearMap.ker f = ℚ ∙ Bq :=
    eq_span_singleton_of_mem_of_finrank_eq_one hnull hBq_ker hBq_ne
  have hu_ker : u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]
    funext m
    simpa using hu m
  rw [hker_eq] at hu_ker
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hu_ker
  exact ⟨t, by rw [← ht]; funext i; simp [Bq]⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.quotient_reduction -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## The quotient (partial-degeneracy) reduction for `multiplicity_prop`

This file proves `quotient_reduction`: given a nonzero polynomial `P` whose degree in the
variable `Y_{i+1}` is `< 1` (i.e. `P` does not involve `Y_{i+1}`), and a vanishing condition
for the invariant derivatives `applyDer c t₀ t` at the points `ptS ℓ s`, we may drop the
coordinate `i` (on which `B` is nonzero), rename `P` on the remaining coordinates, and the
vanishing transports to `applyW`-derivatives at the points `ptTheta (exp ∘ ℓ ∘ σ) s`.

The mathematical heart is the linear-algebra fact `qr_span_w_top`: the vectors
`e₀` and `(0, c m ∘ σ)` span `ℂ^{N'+1}`. -/

/-- `e₀ ∘ liftIdx σ = e₀`: the only preimage of the coordinate `0` under `liftIdx σ` is `0`. -/
lemma qr_pi_single {N' r : ℕ} (σ : Fin N' → Fin r) :
    (Pi.single (0 : Fin (r+1)) (1:ℂ)) ∘ (liftIdx σ) = Pi.single (0 : Fin (N'+1)) (1:ℂ) := by
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp [Function.comp_apply, liftIdx, Fin.cases_zero]
  · simp [Function.comp_apply, liftIdx, Fin.cases_succ]

/-- `(0, c) ∘ liftIdx σ = (0, c ∘ σ)` for the invariant-derivation vectors. -/
lemma qr_cons {N' r : ℕ} (σ : Fin N' → Fin r) (c : Fin r → ℚ) :
    (Fin.cons 0 (fun i : Fin r => ((c i : ℚ):ℂ))) ∘ (liftIdx σ) =
      (Fin.cons 0 (fun j : Fin N' => ((c (σ j) : ℚ):ℂ))) := by
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;>
    simp [Function.comp_apply, liftIdx, Fin.cases_zero, Fin.cases_succ]

/-- `ptTheta (exp ∘ ℓ) s = ptS ℓ s`. -/
lemma qr_ptS {r : ℕ} (ℓ : Fin r → ℂ) (s : ℕ) :
    ptTheta (fun j => Complex.exp (ℓ j)) s = ptS ℓ s := by
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp [ptTheta, ptS]
  · simp only [ptTheta, ptS, Fin.cons_succ]
    exact (Complex.exp_nat_mul (ℓ k) s).symm

/-- The rows `(c m (σ j))_j` span `ℚ^N` whenever `σ` is injective, avoids the coordinate `k`
with `B k ≠ 0`, and `B` generates the kernel of `c`. -/
lemma qr_rat_rows_span {N r : ℕ} (σ : Fin N → Fin r) (hσ : Function.Injective σ)
    (c : Fin (r-1) → Fin r → ℚ) (B : Fin r → ℤ)
    (hker : ∀ u : Fin r → ℚ, (∀ m, ∑ i, c m i * u i = 0) →
      ∃ t : ℚ, u = fun i => t * (B i : ℚ))
    (k : Fin r) (hk : k ∉ Set.range σ) (hBk : B k ≠ 0) :
    Submodule.span ℚ (Set.range (fun m : Fin (r-1) => (fun j : Fin N => c m (σ j)))) = ⊤ := by
  classical
  let M : Matrix (Fin (r-1)) (Fin N) ℚ := fun m j => c m (σ j)
  have hrow : M.row = (fun m : Fin (r-1) => (fun j : Fin N => c m (σ j))) := rfl
  have hmulvec : ∀ (v : Fin N → ℚ) (m : Fin (r-1)), (M.mulVec v) m = ∑ j, c m (σ j) * v j := by
    intro v m; rw [Matrix.mulVec_apply]; rfl
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv1 : M.mulVecLin v = 0 := LinearMap.mem_ker.mp hv
    have hv0 : M.mulVec v = 0 := by rwa [Matrix.mulVecLin_apply] at hv1
    have hu : ∀ m, ∑ i, c m i * (Function.extend σ v 0 : Fin r → ℚ) i = 0 := by
      intro m
      rw [zeroDeg_sum_range_eq σ hσ (fun i => c m i * (Function.extend σ v 0 : Fin r → ℚ) i)
            (fun i hi => by
              rw [Function.extend_apply' (f := σ) v (0 : Fin r → ℚ) i
                    (by simpa [Set.mem_range] using hi)]
              simp)]
      simp only [Function.Injective.extend_apply hσ v (0 : Fin r → ℚ)]
      rw [← hmulvec v m]
      exact congr_fun hv0 m
    obtain ⟨t, ht⟩ := hker _ hu
    have huk : (Function.extend σ v 0 : Fin r → ℚ) k = 0 := by
      rw [Function.extend_apply' (f := σ) v (0 : Fin r → ℚ) k (by simpa [Set.mem_range] using hk)]
      simp
    have hBk' : ((B k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hBk
    have ht0 : t = 0 := by
      have h1 := congr_fun ht k
      rw [huk] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hBk'
    funext j
    have h2 := congr_fun ht (σ j)
    rw [Function.Injective.extend_apply hσ v (0 : Fin r → ℚ) j] at h2
    rw [ht0, zero_mul] at h2
    exact h2
  have hrank : M.rank = N := by
    rw [Matrix.rank]
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj] at h
    rw [show Module.finrank ℚ ↥(⊥ : Submodule ℚ (Fin N → ℚ)) = 0 from finrank_bot ℚ _,
        add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  rw [← hrow]
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row M, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The `w`-family `(e₀, (0, c m ∘ σ))` spans `ℂ^{N+1}`. -/
theorem qr_span_w_top {N r : ℕ} (σ : Fin N → Fin r) (hσ : Function.Injective σ)
    (c : Fin (r - 1) → Fin r → ℚ) (B : Fin r → ℤ)
    (hker : ∀ u : Fin r → ℚ, (∀ m, ∑ i, c m i * u i = 0) →
      ∃ t : ℚ, u = fun i => t * (B i : ℚ))
    (k : Fin r) (hk : k ∉ Set.range σ) (hBk : B k ≠ 0)
    (w : Fin (r - 1 + 1) → Fin (N + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (N + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun j : Fin N => ((c m (σ j) : ℚ) : ℂ))) :
    Submodule.span ℂ (Set.range w) = ⊤ := by
  classical
  set v : Fin (r-1) → Fin N → ℚ := fun m j => c m (σ j) with hv
  set vC : Fin (r-1) → Fin N → ℂ := fun m j => ((c m (σ j) : ℚ) : ℂ) with hvC
  have hrowtop : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [hv]; exact qr_rat_rows_span σ hσ c B hker k hk hBk
  have hbasis_span : Submodule.span ℂ (Set.range (fun j : Fin N => Pi.single j (1:ℂ))) = ⊤ := by
    have h : Set.range (fun j : Fin N => Pi.single j (1:ℂ)) = Set.range (Pi.basisFun ℂ (Fin N)) := by
      congr 1; funext j; exact (Pi.basisFun_apply ℂ (Fin N) j).symm
    rw [h, (Pi.basisFun ℂ (Fin N)).span_eq]
  have hbasis_sub : Set.range (fun j : Fin N => Pi.single j (1:ℂ))
      ⊆ Set.range (fun x : Fin N → ℚ => fun j => (x j : ℂ)) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j (1:ℚ), by funext j'; by_cases h : j' = j <;> simp [h]⟩
  have hcoe_span : Submodule.span ℂ (Set.range (fun x : Fin N → ℚ => fun j => (x j : ℂ))) = ⊤ :=
    le_antisymm le_top (by rw [← hbasis_span]; exact Submodule.span_mono hbasis_sub)
  have hcoe_le : Submodule.span ℂ (Set.range (fun x : Fin N → ℚ => fun j => (x j : ℂ)))
      ≤ Submodule.span ℂ (Set.range vC) := by
    apply Submodule.span_le.mpr
    rintro x ⟨ξ, rfl⟩
    change (fun j => (ξ j : ℂ)) ∈ Submodule.span ℂ (Set.range vC)
    have hmem : ξ ∈ Submodule.span ℚ (Set.range v) := by rw [hrowtop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun m => ((a m : ℚ) : ℂ), ?_⟩
    funext j
    have hj : ∑ m, a m * (c m (σ j)) = ξ j := by
      have := congr_fun ha j
      simpa only [Finset.sum_apply, Pi.smul_apply, hv, smul_eq_mul] using this
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [hvC, ← hj]
    push_cast
    simp only [smul_eq_mul]
  have hCtop : Submodule.span ℂ (Set.range vC) = ⊤ :=
    le_antisymm le_top (by rw [← hcoe_span]; exact hcoe_le)
  have e0_mem : w 0 ∈ Submodule.span ℂ (Set.range w) := Submodule.subset_span ⟨0, rfl⟩
  have cons0_mem : ∀ γ : Fin N → ℂ, Fin.cons 0 γ ∈ Submodule.span ℂ (Set.range w) := by
    intro γ
    have hmem : γ ∈ Submodule.span ℂ (Set.range vC) := by rw [hCtop]; exact Submodule.mem_top
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    have hlin : Fin.cons 0 (∑ m : Fin (r-1), b m • vC m)
        = ∑ m : Fin (r-1), b m • (Fin.cons 0 (vC m)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
      · simp only [Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_zero, Finset.sum_const_zero]
      · simp only [Fin.cons_succ, Finset.sum_apply, Pi.smul_apply]
    have heq : Fin.cons 0 γ = ∑ m : Fin (r-1), b m • w m.succ := by
      rw [← hb, hlin]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [hw1 m]
    rw [heq]
    exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m.succ, rfl⟩))
  rw [Submodule.eq_top_iff']
  intro δ
  have hdecomp : δ = (δ 0) • w 0 + Fin.cons 0 (Fin.tail δ) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
    · simp [hw0, Fin.cons_zero, Pi.single_eq_same, smul_eq_mul]
    · simp only [hw0, Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero l), smul_zero, zero_add]
      rfl
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ e0_mem) (cons0_mem (Fin.tail δ))

set_option maxHeartbeats 2000000 in
/-- **Quotient (partial-degeneracy) reduction.** If `P ≠ 0` has `deg_{Y_{i+1}} P < 1` and the
invariant derivatives of `P` vanish on the cyclic semigroup points `ptS ℓ s` up to the budgets
`𝒮, 𝒯`, then on the coordinates `Zᶜ` (where `Z = {j : 𝒟 j.succ < 1}`) `P` is the rename of a
nonzero polynomial `P'` in `N' + 1 ≤ r` variables, whose `applyW`-derivatives (with the
transported `w` and points `ptTheta (exp ∘ ℓ ∘ σ)`) vanish on the corresponding budgets. -/
theorem quotient_reduction {r : ℕ} (P : MvPolynomial (Fin (r + 1)) ℂ) (hP : P ≠ 0)
    (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j) (h𝒟0 : 1 ≤ 𝒟 0)
    (Sq Tq : ℕ → ℕ) (𝒮 𝒯 : ℝ)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (c : Fin (r - 1) → Fin r → ℚ) (B : Fin r → ℤ) (hB : B ≠ 0)
    (hker : ∀ u : Fin r → ℚ, (∀ m, ∑ i, c m i * u i = 0) →
      ∃ t : ℚ, u = fun i => t * (B i : ℚ))
    (ℓ : Fin r → ℂ)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0)
    (i : Fin r) (hi : 𝒟 i.succ < 1) (hBi : B i ≠ 0) :
    ∃ (N' : ℕ) (σ : Fin N' → Fin r) (P' : MvPolynomial (Fin (N' + 1)) ℂ) (δ : Fin (N' + 1) → ℝ)
      (w : Fin (r - 1 + 1) → Fin (N' + 1) → ℂ),
      N' < r ∧ Function.Injective σ ∧ i ∉ Set.range σ ∧ P' ≠ 0 ∧
      (∀ j, 0 ≤ δ j) ∧ 1 ≤ δ 0 ∧ (∀ j, 1 ≤ ⌊δ j⌋₊) ∧
      (∀ j, P'.degreeOf j ≤ ⌊δ j⌋₊) ∧
      Submodule.span ℂ (Set.range w) = ⊤ ∧
      (∀ j, δ j = 𝒟 (liftIdx σ j)) ∧
      (∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ))) ∧
      w 0 = Pi.single (0 : Fin (N' + 1)) (1 : ℂ) ∧
      (∀ s, s ≤ ∑ m ∈ Finset.range (N' + 1), Sq m → ∀ t : Fin (r - 1 + 1) → ℕ,
        ∑ k, t k ≤ ∑ m ∈ Finset.range (N' + 1), Tq m →
        MvPolynomial.eval (ptTheta (fun j => Complex.exp (ℓ (σ j))) s) (applyW w t P') = 0) := by
  classical
  have _hB : B ≠ 0 := hB
  -- `Z` is the set of coordinates where `𝒟 ≥ 1`; `σ` enumerates `Z` increasingly.
  set Z : Finset (Fin r) := Finset.univ.filter (fun k => 1 ≤ 𝒟 k.succ) with hZdef
  have hi_not_mem : i ∉ Z := by
    simp only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_le.mpr hi
  set σ : Fin Z.card → Fin r := ⇑(Z.orderEmbOfFin rfl) with hσdef
  have hσmono : StrictMono σ := (Z.orderEmbOfFin rfl).strictMono
  have hσinj : Function.Injective σ := hσmono.injective
  have hσrange : Set.range σ = ↑Z := Finset.range_orderEmbOfFin Z rfl
  have hi_range : i ∉ Set.range σ := by rw [hσrange]; exact hi_not_mem
  have hσge : ∀ j, 1 ≤ 𝒟 (σ j).succ := by
    intro j
    have := Finset.orderEmbOfFin_mem Z rfl j
    simpa only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hσlt : ∀ k, k ∉ Set.range σ → 𝒟 k.succ < 1 := by
    intro k hk
    have hks : k ∉ Z := fun h => hk (by rw [hσrange]; exact h)
    simp only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and] at hks
    exact not_le.mp hks
  have hN'lt : Z.card < r := by
    have hssub : Z ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ Z, fun h => hi_not_mem (h ▸ Finset.mem_univ i)⟩
    simpa using Finset.card_lt_card hssub
  have hZdeg : ∀ k, k ∉ Set.range σ → P.degreeOf k.succ = 0 := by
    intro k hk
    have hlt : (P.degreeOf k.succ : ℝ) < 1 := lt_of_le_of_lt (hdeg k.succ) (hσlt k hk)
    have : P.degreeOf k.succ < 1 := by exact_mod_cast hlt
    omega
  obtain ⟨P', hP'ren, hP'deg, hP'transfer⟩ :=
    zeroDeg_reduce (q := r - 1 + 1) σ hσmono P hZdeg
  -- the invariant-derivation family `W` on the big torus and the transported family `w`
  let W : Fin (r - 1 + 1) → Fin (r + 1) → ℂ :=
    Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun ii : Fin r => ((c m ii : ℚ) : ℂ)))
  let w : Fin (r - 1 + 1) → Fin (Z.card + 1) → ℂ :=
    Fin.cons (Pi.single (0 : Fin (Z.card + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun j : Fin Z.card => ((c m (σ j) : ℚ) : ℂ)))
  have hWdef : W = Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun ii : Fin r => ((c m ii : ℚ) : ℂ))) := rfl
  have hwdef : w = Fin.cons (Pi.single (0 : Fin (Z.card + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun j : Fin Z.card => ((c m (σ j) : ℚ) : ℂ))) := rfl
  have hWw : (fun k => W k ∘ liftIdx σ) = w := by
    rw [hWdef, hwdef]
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · rw [Fin.cons_zero, Fin.cons_zero]; exact qr_pi_single σ
    · rw [Fin.cons_succ, Fin.cons_succ]; exact qr_cons σ (c m)
  have hw0 : w 0 = Pi.single (0 : Fin (Z.card + 1)) (1 : ℂ) := by
    rw [hwdef]; exact Fin.cons_zero _ _
  have hw1 : ∀ m : Fin (r - 1),
      w m.succ = Fin.cons 0 (fun j : Fin Z.card => ((c m (σ j) : ℚ) : ℂ)) := by
    intro m; rw [hwdef]; exact Fin.cons_succ _ _ _
  have hδnn : ∀ j : Fin (Z.card + 1), (0:ℝ) ≤ (fun j => 𝒟 (liftIdx σ j)) j := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [zeroDeg_liftIdx_zero]; linarith [h𝒟0]
    · simp only [zeroDeg_liftIdx_succ]; linarith [hσge k]
  have hδ0 : (1:ℝ) ≤ (fun j => 𝒟 (liftIdx σ j)) 0 := by
    simp only [zeroDeg_liftIdx_zero]; exact h𝒟0
  have hδ1 : ∀ j : Fin (Z.card + 1), (1:ℕ) ≤ ⌊(fun j => 𝒟 (liftIdx σ j)) j⌋₊ := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [zeroDeg_liftIdx_zero]; exact (Nat.one_le_floor_iff _).mpr h𝒟0
    · simp only [zeroDeg_liftIdx_succ]; exact (Nat.one_le_floor_iff _).mpr (hσge k)
  have hdeg' : ∀ j : Fin (Z.card + 1), P'.degreeOf j ≤ ⌊(fun j => 𝒟 (liftIdx σ j)) j⌋₊ := by
    intro j
    rw [hP'deg j]
    exact Nat.le_floor (by simpa using hdeg (liftIdx σ j))
  refine ⟨Z.card, σ, P', (fun j => 𝒟 (liftIdx σ j)), w,
    hN'lt, hσinj, hi_range, ?_, hδnn, hδ0, hδ1, hdeg', ?_, ?_, hw1, hw0, ?_⟩
  · intro h0; exact hP (by rw [← hP'ren, h0, map_zero])
  · rw [hwdef]
    exact qr_span_w_top σ hσinj c B hker i hi_range hBi w hw0 hw1
  · intro j; rfl
  · intro s hs t ht
    have hsub : Finset.range (Z.card + 1) ⊆ Finset.range (r + 1) := Finset.range_mono (by omega)
    have hSbound : (s : ℝ) ≤ 𝒮 := by
      have hle : (∑ m ∈ Finset.range (Z.card + 1), Sq m) ≤ (∑ m ∈ Finset.range (r + 1), Sq m) :=
        Finset.sum_le_sum_of_subset hsub
      have h1 : (s : ℝ) ≤ ((∑ m ∈ Finset.range (Z.card + 1), Sq m : ℕ) : ℝ) := by
        exact_mod_cast hs
      have h2 : ((∑ m ∈ Finset.range (Z.card + 1), Sq m : ℕ) : ℝ) ≤
          ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) := by exact_mod_cast hle
      linarith [h1, h2, hSsum]
    have hTbound : ((t 0 + ∑ m : Fin (r - 1), t m.succ : ℕ) : ℝ) ≤ 𝒯 := by
      have hle : (∑ m ∈ Finset.range (Z.card + 1), Tq m) ≤ (∑ m ∈ Finset.range (r + 1), Tq m) :=
        Finset.sum_le_sum_of_subset hsub
      have ht' : (t 0 + ∑ m : Fin (r - 1), t m.succ) ≤ ∑ m ∈ Finset.range (Z.card + 1), Tq m := by
        simpa only [Fin.sum_univ_succ] using ht
      have h1 : ((t 0 + ∑ m : Fin (r - 1), t m.succ : ℕ) : ℝ) ≤
          ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) := by
        exact_mod_cast le_trans ht' hle
      linarith [h1, hTsum]
    have hT := hP'transfer W t (fun j => Complex.exp (ℓ j)) s
    have hθσ : (fun j => Complex.exp (ℓ j)) ∘ σ = (fun j => Complex.exp (ℓ (σ j))) := by
      funext j; rfl
    rw [hWdef, hWw, hθσ, qr_ptS, applyW_cons_eq_applyDer] at hT
    exact hT.symm.trans (hvan s hSbound (t 0) (fun m => t m.succ) hTbound)

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_lieSubDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Linear algebra around `lieSub`

Shared vocabulary for `Work.BW.finrank_lieSub`.

The Lie algebra of `G = G_a × G_m^N` is `ℂ^{N+1}` (coordinate `0` is the `G_a` direction).
The subgroup `G' = G_a^ε × ker 𝒵` has Lie algebra `lieSub N ρ ε M` (see
`Submission/Work/BW/DefsMult.lean`). Writing `V = ℂ^{N+1}` and `U = ℂ^N`, the coordinate `0`
splits `V ≃ ℂ × U` as `v ↦ (v 0, lieTail v)`, with inverse `u ↦ lieCons u` for the zero
`G_a`-coordinate; the `ρ` characters have exponent matrix `M`, giving the linear map
`mLie M : U → ℂ^ρ`. Then

* `lieSub N ρ ε M = (if ε then ⊤ else ker (lieProj0 N)) ⊓ ker (mLie M ∘ lieTail N)`.

This file contains the definitions plus the elementary rewriting lemmas; the dimension
computations live in `Submission/Work/BW/finrank_lieSub.lean`.
-/

namespace Work.BW

noncomputable section

/-- The tail projection `ℂ^{N+1} → ℂ^N`, `v ↦ (v 1, …, v N)` (dropping the `G_a` coordinate). -/
def lieTail (N : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun v := fun i => v i.succ
  map_add' x y := by funext i; rfl
  map_smul' a x := by funext i; rfl

/-- `ℂ^N → ℂ^{N+1}`, `u ↦ (0, u)`: the zero `G_a`-coordinate embedding. -/
def lieCons (N : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun u := Fin.cons 0 u
  map_add' x y := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' a x := by funext i; refine Fin.cases ?_ ?_ i <;> simp

/-- The `G_a`-coordinate projection on `ℂ^{N+1}`. -/
abbrev lieProj0 (N : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) 0

/-- The exponent matrix `M`, cast entrywise to `ℂ`, as a linear map `ℂ^N → ℂ^ρ`
(so that the `j`-th character is `mLie M · j`). -/
def mLie {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) : (Fin N → ℂ) →ₗ[ℂ] (Fin ρ → ℂ) :=
  (Matrix.of (fun j i => ((M j i : ℂ)))).mulVecLin

@[simp] lemma lieTail_apply {N : ℕ} (v : Fin (N + 1) → ℂ) (i : Fin N) :
    lieTail N v i = v i.succ := rfl

@[simp] lemma lieTail_cons {N : ℕ} (a : ℂ) (u : Fin N → ℂ) :
    lieTail N (Fin.cons a u) = u := by funext i; rfl

@[simp] lemma lieTail_lieCons {N : ℕ} (u : Fin N → ℂ) :
    lieTail N (lieCons N u) = u := rfl

lemma lieCons_injective (N : ℕ) : Function.Injective (lieCons N) := by
  intro u v h
  have := congrArg (lieTail N) h
  simpa using this

/-- A vector with vanishing `G_a`-coordinate is the embedding of its own tail. -/
lemma lieCons_lieTail_of_apply_zero {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v 0 = 0) :
    lieCons N (lieTail N v) = v := by
  conv_rhs => rw [← Fin.cons_self_tail v]
  rw [hv]
  rfl

lemma lieTail_surjective (N : ℕ) : Function.Surjective (lieTail N : _ → (Fin N → ℂ)) :=
  fun u => ⟨lieCons N u, rfl⟩

lemma mLie_apply {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (u : Fin N → ℂ) (j : Fin ρ) :
    mLie M u j = ∑ i : Fin N, (M j i : ℂ) * u i := by
  simp [mLie, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]

/-- The `ρ` character forms restricted to `ℂ^{N+1}` cut out the kernel of `mLie M ∘ lieTail`. -/
lemma iInf_ker_lieSub {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) :
    (⨅ j : Fin ρ, LinearMap.ker
        (∑ i : Fin N, ((M j i : ℂ)) •
          LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ))
      = LinearMap.ker ((mLie M).comp (lieTail N)) := by
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have h : ∀ j : Fin ρ,
      ((∑ i : Fin N, ((M j i : ℂ)) •
          LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ) v)
        = mLie M (lieTail N v) j := by
    intro j
    rw [mLie_apply]
    simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · intro hv
    funext j
    rw [← h j]
    exact hv j
  · intro hv j
    rw [h j]
    exact congrFun hv j

/-- `lieSub` in terms of the tail coordinates: the `ε`-part (`⊤`, or the hyperplane
`v 0 = 0`) intersected with the kernel of the characters. -/
lemma lieSub_eq_inf_ker_comp {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (ε : Bool) :
    lieSub N ρ ε M =
      (if ε then ⊤ else LinearMap.ker (lieProj0 N)) ⊓
        LinearMap.ker ((mLie M).comp (lieTail N)) := by
  simp only [lieSub, iInf_ker_lieSub M]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_ker_mLie -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Base change of linear independence along `ℚ → ℂ`: if the rows of an integer matrix `M` are
`ℚ`-linearly independent, then the rows `fun i => (M j i : ℂ)` of the entrywise cast matrix are
`ℂ`-linearly independent. -/
theorem linearIndependent_int_cast_row {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    LinearIndependent ℂ (fun j i => (M j i : ℂ)) := by
  have h := (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℂ)
      (v := fun (j : Fin ρ) (i : Fin N) => (M j i : ℚ))).mpr hM
  have hfun : (fun j i => (M j i : ℂ))
      = (fun j => ⇑(algebraMap ℚ ℂ) ∘ (fun i => (M j i : ℚ))) := by
    funext j i
    simp
  rw [hfun]
  exact h

/-- The kernel of `mLie M : ℂ^N → ℂ^ρ`, the matrix-vector map of the entrywise cast of the integer
matrix `M`, has dimension `N - ρ` whenever `ρ ≤ N` and the rows of `M` are `ℚ`-linearly
independent. The rows being independent over `ℚ` means (by base change along `ℚ → ℂ`) that they
stay independent over `ℂ`, so the map has rank `ρ` and rank–nullity gives `N - ρ`. -/
theorem finrank_ker_mLie {N ρ : ℕ} (hρN : ρ ≤ N) (M : Fin ρ → Fin N → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    Module.finrank ℂ (LinearMap.ker (mLie M)) = N - ρ := by
  have hMℂ : LinearIndependent ℂ (fun j i => (M j i : ℂ)) := linearIndependent_int_cast_row M hM
  have key := finrank_ker_mulVecLin_fin (F := ℂ) (M := ρ) (N := N)
    (a := fun j i => (M j i : ℂ)) hMℂ
  rw [show mLie M = (Matrix.of (fun j i => (M j i : ℂ))).mulVecLin from rfl]
  exact key

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_ker_comp_of_surjective -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem finrank_ker_comp_of_surjective {K V U W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (e : V →ₗ[K] U) (g : U →ₗ[K] W) (he : Function.Surjective e)
    (hg : Function.Surjective g) :
    Module.finrank K (LinearMap.ker (g.comp e)) = Module.finrank K V - Module.finrank K W := by
  have hsurj : Function.Surjective (g.comp e) := hg.comp he
  have hrange : (g.comp e).range = ⊤ := LinearMap.range_eq_top_of_surjective _ hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.comp e)
  rw [hrange, finrank_top] at h1
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.map_lieCons_ker_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem map_lieCons_ker_eq {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) :
    (LinearMap.ker (mLie M)).map (lieCons N) =
      LinearMap.ker (lieProj0 N) ⊓ LinearMap.ker ((mLie M).comp (lieTail N)) := by
  ext v
  constructor
  · intro hv
    rw [Submodule.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker]
      simp [lieProj0, lieCons]
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, lieTail_lieCons]
      exact LinearMap.mem_ker.mp hu
  · intro hv
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hv
    obtain ⟨hv0, hv1⟩ := hv
    rw [Submodule.mem_map]
    refine ⟨lieTail N v, LinearMap.mem_ker.mpr hv1, ?_⟩
    exact lieCons_lieTail_of_apply_zero (by simpa [lieProj0] using hv0)

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_lieSub -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Dimension of the Lie algebra of `G' = G_a^ε × ker 𝒵`

`lieSub N ρ ε M ⊂ ℂ^{N+1} = Lie G` is the Lie algebra of the algebraic subgroup
`G' = G_a^ε × ker 𝒵 ⊂ G = G_a × G_m^N` cut out by the `ρ` characters whose exponent matrix is the
`ρ × N` integer matrix `M` (rows `ℚ`-linearly independent):

`lieSub N ρ ε M = (if ε then ⊤ else {v 0 = 0}) ⊓ ⋂ⱼ ker (∑ᵢ Mⱼᵢ vᵢ)`.

Since the character forms only involve the `G_m`-coordinates, and the rows of `M` are
independent over `ℚ` (hence over `ℂ`, by base change), they cut out a subspace of codimension `ρ`
in `ℂ^N`; the extra `G_a`-coordinate contributes `1` exactly when `ε = true`. Hence

`finrank ℂ (lieSub N ρ ε M) = N + 1 - ((if ε then 0 else 1) + ρ)`.
-/

namespace Work.BW

/-- The matrix–vector map `mLie M : ℂ^N → ℂ^ρ` is surjective when the rows of `M` are
`ℚ`-linearly independent: its kernel has dimension `N - ρ`, so its range has dimension `ρ`, which
is the whole target. -/
lemma mLie_surjective {N ρ : ℕ} (hρN : ρ ≤ N) (M : Fin ρ → Fin N → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    Function.Surjective (mLie M) := by
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker (mLie M)
  rw [finrank_ker_mLie hρN M hM] at hrn
  have hdim : Module.finrank ℂ (Fin N → ℂ) = N := by simp
  rw [hdim] at hrn
  have hdimρ : Module.finrank ℂ (Fin ρ → ℂ) = ρ := by simp
  rw [hdimρ]
  omega

theorem finrank_lieSub {N ρ : ℕ} (hρN : ρ ≤ N) (M : Fin ρ → Fin N → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) (ε : Bool) :
    Module.finrank ℂ (lieSub N ρ ε M) = N + 1 - ((if ε then 0 else 1) + ρ) := by
  have hker := finrank_ker_mLie hρN M hM
  have hsurj := mLie_surjective hρN M hM
  cases ε with
  | false =>
    -- `lieCons` identifies `ker (mLie M)` with `lieSub N ρ false M` inside `ℂ^{N+1}`
    have hlie : lieSub N ρ false M = (LinearMap.ker (mLie M)).map (lieCons N) := by
      rw [lieSub_eq_inf_ker_comp M false, map_lieCons_ker_eq M]
      simp
    rw [show Module.finrank ℂ (lieSub N ρ false M)
          = Module.finrank ℂ ((LinearMap.ker (mLie M)).map (lieCons N)) from
        congrArg (fun s : Submodule ℂ (Fin (N + 1) → ℂ) => Module.finrank ℂ s) hlie,
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (lieCons N)
        (lieCons_injective N) (LinearMap.ker (mLie M)))).symm, hker]
    have hif : (if (false : Bool) then (0 : ℕ) else 1) = 1 := by simp
    rw [hif]
    omega
  | true =>
    -- the `G_a`-coordinate is free, so `lieSub N ρ true M = ker (mLie M ∘ lieTail N)`
    have hlie : lieSub N ρ true M = LinearMap.ker ((mLie M).comp (lieTail N)) := by
      rw [lieSub_eq_inf_ker_comp M true]
      simp
    rw [show Module.finrank ℂ (lieSub N ρ true M)
          = Module.finrank ℂ (LinearMap.ker ((mLie M).comp (lieTail N))) from
        congrArg (fun s : Submodule ℂ (Fin (N + 1) → ℂ) => Module.finrank ℂ s) hlie,
      finrank_ker_comp_of_surjective (lieTail N) (mLie M) (lieTail_surjective N) hsurj]
    have hif : (if (true : Bool) then (0 : ℕ) else 1) = 0 := by simp
    have hfV : Module.finrank ℂ (Fin (N + 1) → ℂ) = N + 1 := by simp
    have hfρ : Module.finrank ℂ (Fin ρ → ℂ) = ρ := by simp
    rw [hfV, hfρ, hif]
    omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.transversal_gen_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A reduced data package for the transversal exclusion (`ε = true`)

`Work.BW.multiplicity_engine` proves the transversal exclusion `ze_bad_true` for the full
`ZEData` package, which carries the logarithmic-form data `B`, `ℓ`, `𝒮` and the exclusion
conditions (E0), (E2), (E3) — none of which is used by the argument.

Downstream (e.g. `Work.BW.transversal_true_gen`) one wants the same exclusion with the cyclic
point `exp ∘ ℓ` replaced by an *arbitrary* family `ℓ : Fin N → ℂ` (the point `θ`), and with only
the hypotheses the proof actually consumes. This file collects exactly those hypotheses in the
small structure `ZEDataG`, so that the cancellation/exclusion lemmas can be stated for it.
-/

namespace Work.BW

open scoped BigOperators

/-- The hypotheses consumed by the transversal exclusion in the `ε = true` case, in the
dimension `N` in which the zero estimate is applied, with an arbitrary cyclic family
`ℓ : Fin N → ℂ`:

* `hNr` — the ambient dimension dominates the zero-estimate dimension;
* `δ` — the degree bounds, with `hδnn`, `hδ1` (integrality: `⌊δ i⌋₊ ≥ 1`);
* `Sq`, `Tq` — the step sequences, nonincreasing along `m < N` (`hSa`, `hTa`);
* `hE1` — the exclusion condition (E1);
* `ℓ` — the coordinates of the point `θ` (no arithmetic hypothesis is needed). -/
structure ZEDataG (N r : ℕ) where
  hNr : N ≤ r
  δ : Fin (N + 1) → ℝ
  hδnn : ∀ i, 0 ≤ δ i
  hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊
  Sq : ℕ → ℕ
  Tq : ℕ → ℕ
  hSa : ∀ m, m < N → Sq (m + 1) ≤ Sq m
  hTa : ∀ m, m < N → Tq (m + 1) ≤ Tq m
  hE1 : ∀ m, m < r → ∀ e : Fin (N + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ)
  ℓ : Fin N → ℂ

end Work.BW

end

/- SOURCE: Submission.Work.BW.ze_cancel_true_gen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- **Cancellation of the zero estimate's inequality (`ε = true`, reduced package).** Reading
the zero estimate's inequality at `L = j` and step `m`, and comparing with a step `i ≥ m`, one
dominates `(Sq i + 1) · C(Tq i + j, j) · |Δ_J|` by `(N+1).descFactorial ρ · ∏_{i∈J} ⌊δ_{i+1}⌋₊`. -/
lemma ze_cancel_true_gen {N r : ℕ} (D : ZEDataG N r) (ρ i j : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hL : L = j) (hmi : m ≤ i) (hiN : i ≤ N) (hρN : ρ ≤ N)
    (hcard : D.Sq m + 1 ≤ cardMod true M D.ℓ (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod true M D.ℓ (D.Sq m) : ℝ) *
        ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ))
    (J : Finset (Fin N)) (hJ : J.card = ρ) (hΔ : minorJ M J hJ ≠ 0) :
    (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)| ≤
      ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
  classical
  have hCr : ((D.Tq i + j).choose j : ℝ) ≤ ((D.Tq m + L).choose L : ℝ) := by
    have h1 : D.Tq i ≤ D.Tq m := anti_of_step D.hTa hmi hiN
    have h2 : (D.Tq i + j).choose j ≤ (D.Tq m + L).choose L := by
      rw [hL]
      exact Nat.choose_le_choose j (Nat.add_le_add_right h1 j)
    exact_mod_cast h2
  have hS : (D.Sq i : ℝ) + 1 ≤ (D.Sq m : ℝ) + 1 := by
    have h1 : D.Sq i ≤ D.Sq m := anti_of_step D.hSa hmi hiN
    exact_mod_cast Nat.succ_le_succ h1
  have hze := hineq J hJ hΔ
  try simp only [mul_one, one_mul] at hze
  have hPCpos : (0 : ℝ) < ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have h : 1 ≤ ⌊D.δ i.succ⌋₊ := D.hδ1 i.succ
    exact_mod_cast (by omega : (0 : ℕ) < ⌊D.δ i.succ⌋₊)
  have hprod : ∏ i : Fin (N + 1), ((⌊D.δ i⌋₊ : ℕ) : ℝ) =
      ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
        (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_succ, prod_split (fun i : Fin N => ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) J]
    ring
  have hfact : ((N + 1).factorial : ℝ) =
      ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) := by
    have h := factorial_eq_factorial_mul_descFactorial (n := N + 1) (k := ρ) (by omega)
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  have hstep : (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
      (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
        (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
      ≤ ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) *
        (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
    calc (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
          (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
            (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
        ≤ (((D.Sq m : ℝ) + 1) * ((D.Tq m + L).choose L : ℝ)) *
            (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_rightℝ (mul_le_mulℝ hS hCr (by positivity) (by positivity))
          positivity
      _ ≤ (cardMod true M D.ℓ (D.Sq m) : ℝ) *
            ((((D.Tq m + L).choose L : ℝ) * ((N + 1 - ρ).factorial : ℝ) *
              |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))) := by
          have h1 : (D.Sq m : ℝ) + 1 ≤
              (cardMod true M D.ℓ (D.Sq m) : ℝ) := by
            exact_mod_cast hcard
          calc (((D.Sq m : ℝ) + 1) * ((D.Tq m + L).choose L : ℝ)) *
                (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                  (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
              = ((D.Sq m : ℝ) + 1) * (((D.Tq m + L).choose L : ℝ) *
                  ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                  (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
            _ ≤ (cardMod true M D.ℓ (D.Sq m) : ℝ) *
                  ((((D.Tq m + L).choose L : ℝ) * ((N + 1 - ρ).factorial : ℝ) *
                    |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
                    (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_rightℝ h1 (by positivity)
      _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := by
          calc _ = (((D.Tq m + L).choose L : ℕ) : ℝ) *
                (cardMod true M D.ℓ (D.Sq m) : ℝ) *
                ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by ring
            _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ) := hze
      _ = ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) *
            (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
              (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by
          rw [hfact, hprod] <;> try ring
  have hdivpos : (0 : ℝ) < ((N + 1 - ρ).factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
      (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) := by
    refine mul_pos (mul_pos ?_ ?_) hPCpos
    · exact_mod_cast Nat.factorial_pos _
    · exact_mod_cast (by have h := D.hδ1 0; omega : (0 : ℕ) < ⌊D.δ 0⌋₊)
  refine le_of_mul_le_mul_right ?_ hdivpos
  calc ((((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)|) *
        (((N + 1 - ρ).factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)))
      = (((D.Sq i : ℝ) + 1) * ((D.Tq i + j).choose j : ℝ)) *
        (((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
    _ ≤ ((N + 1 - ρ).factorial : ℝ) * ((N + 1).descFactorial ρ : ℝ) *
        (((⌊D.δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := hstep
    _ = (((N + 1).descFactorial ρ : ℝ) * (∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) *
        (((N + 1 - ρ).factorial : ℝ) * ((⌊D.δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ))) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.transversal_true_gen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The transversal exclusion in the `ε = true`, `ρ ≥ 2` case, for a general cyclic point

`Work.BW.ze_bad_true` proves the transversal exclusion for the full `ZEData` package, whose
cyclic point is `exp ∘ ℓ`. Downstream (`Work.BW.transversal_exclusion_spec` and the paper's
assembly) one needs the same exclusion with the cyclic point an *arbitrary* family
`θ : Fin N → ℂ`, and under only the hypotheses the proof consumes.

We restate the exclusion for the reduced package `ZEDataG` (`Work.BW.transversal_gen_defs`),
whose `ℓ` field plays the role of `θ`, and then specialise it to `transversal_true_gen`.

The proof is the proof of `ze_bad_true`: cancel all the positive factors in the zero estimate's
inequality (`Work.BW.ze_cancel_true_gen`) to obtain
`(Sq (ρ-1) + 1) · C(Tq (ρ-1) + ρ, ρ) · |Δ_J| ≤ (N+1).descFactorial ρ · ∏_{i∈J} ⌊δ_{i+1}⌋₊`,
then use `|Δ_J| ≥ 1` and `⌊δ_{i+1}⌋₊ ≤ δ_{i+1}`, `(N+1).descFactorial ρ ≤ (r+1).descFactorial ρ`,
and finally contradict (E1) at `m = ρ - 1` with `e` the indicator of `J`.
-/

namespace Work.BW

open scoped BigOperators

/-- **Transversal exclusion (`ε = true`, `ρ ≥ 2`), reduced hypotheses.** If the zero estimate
returns `L = ρ ≥ 2` for a primitive system `M` at a step `m` with `m + 1 ≤ ρ`, and if the
degree bounds `δ`, the step sequences `Sq`, `Tq` and the exclusion condition (E1) hold, then the
resulting inequality is contradictory. The cyclic point is an arbitrary `ℓ : Fin N → ℂ`. -/
lemma ze_bad_true_gen {N r : ℕ} (D : ZEDataG N r) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hρN : ρ ≤ N) (hM : PrimSys M) (hm : m + 1 ≤ ρ) (hρ2 : 2 ≤ ρ) (hL : L = ρ)
    (hcard : D.Sq m + 1 ≤ cardMod true M D.ℓ (D.Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((D.Tq m + L).choose L : ℕ) : ℝ) *
          (cardMod true M D.ℓ (D.Sq m) : ℝ) *
        ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊D.δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊D.δ i⌋₊ : ℕ) : ℝ)) : False := by
  classical
  have hNr' : N ≤ r := D.hNr
  have hρ1 : 1 ≤ ρ := by omega
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  have hred := ze_cancel_true_gen D ρ (ρ - 1) ρ M m L hL (by omega) (by omega) hρN hcard hineq
    J hJ hΔ
  have hΔ1 := one_le_abs_minorJ hΔ
  have hA : (0 : ℝ) ≤ ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) := by
    positivity
  have hle : ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) ≤
      ((N + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := by
    calc ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ)
        = (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ)) * 1 := by ring
      _ ≤ (((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ)) *
            |(minorJ M J hJ : ℝ)| := mul_le_mul_of_nonneg_leftℝ hΔ1 hA
      _ ≤ ((N + 1).descFactorial ρ : ℝ) *
            ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hred
  have hdesc : ((N + 1).descFactorial ρ : ℝ) ≤ ((r + 1).descFactorial ρ : ℝ) :=
    by exact_mod_cast Nat.descFactorial_le ρ (by omega : N + 1 ≤ r + 1)
  have hprodle : ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) ≤ ∏ i ∈ J, D.δ i.succ :=
    Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le (D.hδnn i.succ))
  have hE1 : ((r + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, D.δ i.succ <
      ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) := by
    have h := D.hE1 (ρ - 1) (by omega) (indT J) (indT_le_one J) (by rw [sum_indT]; omega)
    have hT : (D.Tq (ρ - 1) + (ρ - 1) + 1) = (D.Tq (ρ - 1) + ρ) := by omega
    have hρ1' : ρ - 1 + 1 = ρ := by omega
    rw [prod_delta_indT, hT, hρ1'] at h
    exact h
  have hlt : ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) <
      ((D.Sq (ρ - 1) : ℝ) + 1) * ((D.Tq (ρ - 1) + ρ).choose ρ : ℝ) :=
    calc _ ≤ ((N + 1).descFactorial ρ : ℝ) *
          ∏ i ∈ J, ((⌊D.δ i.succ⌋₊ : ℕ) : ℝ) := hle
      _ ≤ ((r + 1).descFactorial ρ : ℝ) * ∏ i ∈ J, D.δ i.succ :=
          le_trans (mul_le_mul_of_nonneg_rightℝ hdesc
              (Finset.prod_nonneg fun i _ => by positivity))
            (mul_le_mul_of_nonneg_leftℝ hprodle (by positivity))
      _ < _ := hE1
  exact absurd hlt (lt_irrefl _)

lemma transversal_true_gen {N r : ℕ} (hNr : N < r)
    (δ : Fin (N + 1) → ℝ) (hδnn : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊)
    (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < N → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < N → Tq (m + 1) ≤ Tq m)
    (hE1 : ∀ m, m < r → ∀ e : Fin (N + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (θ : Fin N → ℂ) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m : ℕ)
    (hρN : ρ ≤ N) (hM : PrimSys M) (hρ2 : 2 ≤ ρ) (hm : m + 1 ≤ ρ)
    (hcard : Sq m + 1 ≤ cardMod true M θ (Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((Tq m + ρ).choose ρ : ℕ) : ℝ) * (cardMod true M θ (Sq m) : ℝ) *
        ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ)) :
    False := by
  let D : ZEDataG N r :=
    { hNr := le_of_lt hNr, δ := δ, hδnn := hδnn, hδ1 := hδ1,
      Sq := Sq, Tq := Tq, hSa := hSa, hTa := hTa, hE1 := hE1, ℓ := θ }
  exact ze_bad_true_gen D ρ M m ρ hρN hM hm hρ2 rfl hcard hineq

end Work.BW

end

/- SOURCE: Submission.Work.BW.transversal_true_one_gen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- **Transversal exclusion, `ε = true`, `ρ = 1`**: here the classes may collide, so only
`cardMod ≥ 1` is available; (E0) gives the contradiction. -/
lemma transversal_true_one_gen {N r : ℕ} (hNr : N < r)
    (δ : Fin (N + 1) → ℝ) (hδnn : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊)
    (Sq Tq : ℕ → ℕ)
    (hE0 : ∀ j : Fin N, ((r : ℝ) + 1) * δ j.succ < (Tq 0 : ℝ) + 1)
    (θ : Fin N → ℂ) (M : Fin 1 → Fin N → ℤ) (m : ℕ)
    (hM : PrimSys M) (hm : m + 1 ≤ 1)
    (hcard : 1 ≤ cardMod true M θ (Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = 1), minorJ M J hJ ≠ 0 →
      (((Tq m + 1).choose 1 : ℕ) : ℝ) * (cardMod true M θ (Sq m) : ℝ) *
        ((N + 1 - 1).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        ((⌊δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ)) :
    False := by
  classical
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ
  have hm0 : m = 0 := by omega
  subst hm0
  have hze := hineq {j} rfl hΔ
  rw [show N + 1 - 1 = N from by omega] at hze
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hze
  have hΔ1 := one_le_abs_minorJ hΔ
  have hcard1 : (1 : ℝ) ≤ (cardMod true M θ (Sq 0) : ℝ) := by
    have h := one_le_cardMod true M θ (Sq 0)
    exact_mod_cast h
  have hNpos : (0 : ℝ) < ((N).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hD0pos : (0 : ℝ) < ((⌊δ 0⌋₊ : ℕ) : ℝ) := by
    have h : 1 ≤ ⌊δ 0⌋₊ := hδ1 0
    exact_mod_cast (by omega : (0 : ℕ) < ⌊δ 0⌋₊)
  have hPCpos : (0 : ℝ) < ∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have h : 1 ≤ ⌊δ i.succ⌋₊ := hδ1 i.succ
    exact_mod_cast (by omega : (0 : ℕ) < ⌊δ i.succ⌋₊)
  have hprod : ∏ i : Fin (N + 1), ((⌊δ i⌋₊ : ℕ) : ℝ) =
      ((⌊δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ ({j} : Finset (Fin N)), ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) *
        (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_succ, prod_split (fun i : Fin N => ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) {j}]
    ring
  have hfact : ((N + 1).factorial : ℝ) = ((N).factorial : ℝ) * ((N : ℝ) + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hprod1 : (∏ i ∈ ({j} : Finset (Fin N)), ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) =
      ((⌊δ j.succ⌋₊ : ℕ) : ℝ) :=
      Finset.prod_singleton (fun i : Fin N => ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) j
  rw [hprod, hprod1, hfact] at hze
  -- hze : (Tq 0 + 1) * cardMod * N! * |Δ| * Dd0 * PC ≤ (N! * (N+1)) * (Dd0 * Dd_{j+1} * PC)
  have hdiv : (0 : ℝ) < (N.factorial : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
      (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) := by
    refine mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos N) ?_) hPCpos
    exact_mod_cast (by have h := hδ1 0; omega : (0 : ℕ) < ⌊δ 0⌋₊)
  have hmul : (Tq 0 : ℝ) + 1 ≤ ((Tq 0 : ℝ) + 1) *
      (cardMod true M θ (Sq 0) : ℝ) * |(minorJ M {j} rfl : ℝ)| := by
    have hCM1 : (1 : ℝ) ≤ (cardMod true M θ (Sq 0) : ℝ) := hcard1
    have hmul1 : (Tq 0 : ℝ) + 1 ≤ ((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) := by
      have h := mul_le_mul_of_nonneg_leftℝ hCM1
        (show (0 : ℝ) ≤ (Tq 0 : ℝ) + 1 by positivity)
      simpa using h
    have hmul2 : ((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) ≤
        ((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) * |(minorJ M {j} rfl : ℝ)| := by
      have h := mul_le_mul_of_nonneg_leftℝ hΔ1
        (show (0 : ℝ) ≤ ((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) by positivity)
      simpa [mul_assoc] using h
    exact le_trans hmul1 hmul2
  have hbig : ((Tq 0 : ℝ) + 1) * ((N.factorial : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
        (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) ≤
      (((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) *
        |(minorJ M {j} rfl : ℝ)|) * ((N.factorial : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
        (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_rightℝ hmul (le_of_lt hdiv)
  have h1 : (Tq 0 : ℝ) + 1 ≤ ((N : ℝ) + 1) * ((⌊δ j.succ⌋₊ : ℕ) : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hdiv
    refine le_trans hbig ?_
    calc ((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) *
          |(minorJ M {j} rfl : ℝ)| * ((N.factorial : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))
        = ((Tq 0 : ℝ) + 1) * (cardMod true M θ (Sq 0) : ℝ) *
            (N.factorial : ℝ) * |(minorJ M {j} rfl : ℝ)| * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
            (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) := by ring
      _ ≤ (N.factorial : ℝ) * ((N : ℝ) + 1) *
            (((⌊δ 0⌋₊ : ℕ) : ℝ) * ((⌊δ j.succ⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by
          simpa only [mul_assoc] using hze
      _ = (((N : ℝ) + 1) * ((⌊δ j.succ⌋₊ : ℕ) : ℝ)) *
            ((N.factorial : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
              (∏ i ∈ ({j} : Finset (Fin N))ᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
  have h2 : ((N : ℝ) + 1) * ((⌊δ j.succ⌋₊ : ℕ) : ℝ) ≤
      ((r : ℝ) + 1) * ((⌊δ j.succ⌋₊ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_rightℝ (by exact_mod_cast (by omega : N + 1 ≤ r + 1)) (by positivity)
  have h3 : ((r : ℝ) + 1) * ((⌊δ j.succ⌋₊ : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * δ j.succ :=
    mul_le_mul_of_nonneg_leftℝ (Nat.floor_le (hδnn j.succ)) (by positivity)
  linarith [h1, h2, h3, hE0 j]

end Work.BW

end

/- SOURCE: Submission.Work.BW.ze_cancel_false_gen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Cancellation of the zero estimate's inequality, `ε = false`, general `δ`, `Sq`, `Tq`, `θ`.**
This is `ze_cancel_false` with the `ZEData` fields unpacked into explicit hypotheses, so that it
can be instantiated with data (`N`, `δ`, `Sq`, `Tq`, `θ = exp ∘ ℓ`) that is not bundled in a
`ZEData`. If the zero estimate's inequality is read at `L = j` and step `m ≥ i`, then it dominates

`(Sq i + 1) · C(Tq i + j, j) · |Δ_J| ≤ (N+1).descFactorial (ρ+1) · ⌊δ 0⌋ · ∏_{i∈J} ⌊δ_{i+1}⌋`.

for every `J` with non-vanishing minor. -/
lemma ze_cancel_false_gen {N : ℕ}
    (δ : Fin (N + 1) → ℝ) (hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊)
    (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < N → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < N → Tq (m + 1) ≤ Tq m)
    (θ : Fin N → ℂ) (ρ i j : ℕ) (M : Fin ρ → Fin N → ℤ) (m L : ℕ)
    (hL : L = j) (hmi : m ≤ i) (hiN : i ≤ N) (hρN : ρ ≤ N)
    (hcard : Sq m + 1 ≤ cardMod false M θ (Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((Tq m + L).choose L : ℕ) : ℝ) * (cardMod false M θ (Sq m) : ℝ) *
        ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * 1 *
        ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ))
    (J : Finset (Fin N)) (hJ : J.card = ρ) (hΔ : minorJ M J hJ ≠ 0) :
    (((Sq i : ℝ) + 1) * ((Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)| ≤
      ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
        ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := by
  classical
  have hCr : ((Tq i + j).choose j : ℝ) ≤ ((Tq m + L).choose L : ℝ) := by
    have h1 : Tq i ≤ Tq m := anti_of_step hTa hmi hiN
    have h2 : (Tq i + j).choose j ≤ (Tq m + L).choose L := by
      rw [hL]
      exact Nat.choose_le_choose j (Nat.add_le_add_right h1 j)
    exact_mod_cast h2
  have hS : (Sq i : ℝ) + 1 ≤ (Sq m : ℝ) + 1 := by
    have h1 : Sq i ≤ Sq m := anti_of_step hSa hmi hiN
    exact_mod_cast Nat.succ_le_succ h1
  have hze := hineq J hJ hΔ
  try simp only [mul_one, one_mul] at hze
  have hPCpos : (0 : ℝ) < ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro i _
    have h : 1 ≤ ⌊δ i.succ⌋₊ := hδ1 i.succ
    exact_mod_cast (by omega : (0 : ℕ) < ⌊δ i.succ⌋₊)
  have hprod : ∏ i : Fin (N + 1), ((⌊δ i⌋₊ : ℕ) : ℝ) =
      ((⌊δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) *
        (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) := by
    rw [Fin.prod_univ_succ, prod_split (fun i : Fin N => ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) J]
    ring
  have hfact : ((N + 1).factorial : ℝ) =
      ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) := by
    have h := factorial_eq_factorial_mul_descFactorial (n := N + 1) (k := ρ + 1) (by omega)
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  have hstep : (((Sq i : ℝ) + 1) * ((Tq i + j).choose j : ℝ)) *
      (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))
      ≤ ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) *
        (((⌊δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by
    calc (((Sq i : ℝ) + 1) * ((Tq i + j).choose j : ℝ)) *
          (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
            (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))
        ≤ (((Sq m : ℝ) + 1) * ((Tq m + L).choose L : ℝ)) *
            (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
              (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_rightℝ (mul_le_mulℝ hS hCr (by positivity) (by positivity))
          positivity
      _ ≤ (cardMod false M θ (Sq m) : ℝ) *
            ((((Tq m + L).choose L : ℝ) * ((N + 1 - (ρ + 1)).factorial : ℝ) *
              |(minorJ M J hJ : ℝ)| *
              (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))) := by
          have h1 : (Sq m : ℝ) + 1 ≤
              (cardMod false M θ (Sq m) : ℝ) := by
            exact_mod_cast hcard
          calc (((Sq m : ℝ) + 1) * ((Tq m + L).choose L : ℝ)) *
                (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                  (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))
              = ((Sq m : ℝ) + 1) * (((Tq m + L).choose L : ℝ) *
                  ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                  (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
            _ ≤ (cardMod false M θ (Sq m) : ℝ) *
                  ((((Tq m + L).choose L : ℝ) * ((N + 1 - (ρ + 1)).factorial : ℝ) *
                    |(minorJ M J hJ : ℝ)| *
                    (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_rightℝ h1 (by positivity)
      _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := by
          calc _ = (((Tq m + L).choose L : ℕ) : ℝ) *
                (cardMod false M θ (Sq m) : ℝ) *
                ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
                ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := by ring
            _ ≤ ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := hze
      _ = ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) *
            (((⌊δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) *
              (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by
          rw [hfact, hprod] <;> try ring
  have hdivpos : (0 : ℝ) < ((N + 1 - (ρ + 1)).factorial : ℝ) *
      (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) hPCpos
  refine le_of_mul_le_mul_right ?_ hdivpos
  calc ((((Sq i : ℝ) + 1) * ((Tq i + j).choose j : ℝ)) * |(minorJ M J hJ : ℝ)|) *
        (((N + 1 - (ρ + 1)).factorial : ℝ) * (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)))
      = (((Sq i : ℝ) + 1) * ((Tq i + j).choose j : ℝ)) *
        (((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
          (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by ring
    _ ≤ ((N + 1 - (ρ + 1)).factorial : ℝ) * ((N + 1).descFactorial (ρ + 1) : ℝ) *
        (((⌊δ 0⌋₊ : ℕ) : ℝ) * (∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)) *
          (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := hstep
    _ = (((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
          (∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) *
        (((N + 1 - (ρ + 1)).factorial : ℝ) *
          (∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ))) := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.descFactorial_floor_mul_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

lemma descFactorial_floor_mul_le {N r : ℕ} (hNr : N < r) (ρ : ℕ)
    (δ : Fin (N + 1) → ℝ) (hδnn : ∀ i, 0 ≤ δ i) (J : Finset (Fin N)) :
    ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
        ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
      ((r + 1).descFactorial (ρ + 1) : ℝ) * δ 0 * ∏ i ∈ J, δ i.succ := by
  have hmono : ((N + 1).descFactorial (ρ + 1) : ℝ) ≤ ((r + 1).descFactorial (ρ + 1) : ℝ) := by
    exact Nat.cast_le.mpr (Nat.descFactorial_le (ρ + 1) (by omega : N + 1 ≤ r + 1))
  have h0 : ((⌊δ 0⌋₊ : ℕ) : ℝ) ≤ δ 0 := Nat.floor_le (hδnn 0)
  have hp : ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤ ∏ i ∈ J, δ i.succ := by
    apply Finset.prod_le_prod
    · intro i _; exact Nat.cast_nonneg _
    · intro i _; exact Nat.floor_le (hδnn i.succ)
  have hp0 : 0 ≤ ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) :=
    Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
  have hB : 0 ≤ δ 0 := hδnn 0
  have hpd : 0 ≤ ∏ i ∈ J, δ i.succ := Finset.prod_nonneg (fun i _ => hδnn i.succ)
  have hh : ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) ≤
            ((N + 1).descFactorial (ρ + 1) : ℝ) * δ 0 :=
    mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  calc ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ)
        * ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ)
      ≤ ((N + 1).descFactorial (ρ + 1) : ℝ) * δ 0 * ∏ i ∈ J, δ i.succ :=
        mul_le_mul hh hp hp0 (mul_nonneg (Nat.cast_nonneg _) hB)
    _ ≤ ((r + 1).descFactorial (ρ + 1) : ℝ) * δ 0 * ∏ i ∈ J, δ i.succ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hB) hpd

end Work.BW

end

/- SOURCE: Submission.Work.BW.transversal_false_gen -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-! # The transversal exclusion in the partially degenerate case (`N < r`, `ε = false`)

This is the `ε = false` transversal exclusion of the multiplicity engine, stated without the
`ZEData` bundle and for an arbitrary point sequence `θ` (the engine only ever uses the *number*
`cardMod false M θ (Sq m)`):

the zero-estimate inequality (`hineq`) at the transversal value `L = 1 + ρ` transfers to
`(Sq ρ + 1) * C(Tq ρ + 1 + ρ, 1 + ρ) * |Δ_J| ≤ (N+1).descFactorial (ρ+1) * ⌊δ 0⌋ * ∏_{J} ⌊δ i.succ⌋`,
which contradicts the interpolation inequality (E1) at step `ρ` with `e = indT0 J`. -/

lemma transversal_false_gen {N r : ℕ} (hNr : N < r)
    (δ : Fin (N + 1) → ℝ) (hδnn : ∀ i, 0 ≤ δ i) (hδ0 : 1 ≤ δ 0) (hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊)
    (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < N → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < N → Tq (m + 1) ≤ Tq m)
    (hE1 : ∀ m, m < r → ∀ e : Fin (N + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (θ : Fin N → ℂ) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m : ℕ)
    (hρN : ρ ≤ N) (hM : PrimSys M) (hm : m + 1 ≤ 1 + ρ)
    (hcard : Sq m + 1 ≤ cardMod false M θ (Sq m))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((Tq m + (1 + ρ)).choose (1 + ρ) : ℕ) : ℝ) * (cardMod false M θ (Sq m) : ℝ) *
        ((N + 1 - (1 + ρ)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * 1 *
        ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ)) :
    False := by
  classical
  have hρr : ρ < r := lt_of_le_of_lt hρN hNr
  have hmρ : m ≤ ρ := by omega
  obtain ⟨J, hJ, hΔ⟩ := exists_minorJ_ne_zero M hM.1
  -- put `hineq` in the form consumed by the transfer (`ρ + 1` instead of `1 + ρ`)
  have hineq' : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((Tq m + (ρ + 1)).choose (ρ + 1) : ℕ) : ℝ) * (cardMod false M θ (Sq m) : ℝ) *
        ((N + 1 - (ρ + 1)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * 1 *
        ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := by
    intro J hJ hΔ
    have h := hineq J hJ hΔ
    simpa only [Nat.add_comm 1 ρ] using h
  -- the transfer: cancel `cardMod`, the complement product and the factorial
  have hred := ze_cancel_false_gen (N := N) (δ := δ) (hδ1 := hδ1) (Sq := Sq) (Tq := Tq)
    (hSa := hSa) (hTa := hTa) (θ := θ) (ρ := ρ) (i := ρ) (j := ρ + 1) (M := M)
    (m := m) (L := ρ + 1) (hL := rfl) (hmi := hmρ) (hiN := hρN) (hρN := hρN)
    (hcard := hcard) (hineq := hineq') (J := J) (hJ := hJ) (hΔ := hΔ)
  have hΔ1 : (1 : ℝ) ≤ |(minorJ M J hJ : ℝ)| := one_le_abs_minorJ hΔ
  have hCnn : (0 : ℝ) ≤ ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) := by
    positivity
  have hle1 : ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) ≤
      ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
        ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := by
    calc ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)
        = (((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)) * 1 := by ring
      _ ≤ (((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)) *
            |(minorJ M J hJ : ℝ)| := mul_le_mul_of_nonneg_leftℝ hΔ1 hCnn
      _ ≤ ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
            ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := hred
  -- replace floors by reals and `N + 1` by the ambient dimension `r + 1`
  have hle2 := descFactorial_floor_mul_le (N := N) (r := r) hNr ρ δ hδnn J
  -- (E1) at step `ρ` with `e = indT0 J`
  have hE1ρ := hE1 ρ hρr (indT0 J) (indT0_le_one J) (by rw [sum_indT0]; omega)
  rw [prod_delta_indT0] at hE1ρ
  have hlt : ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) <
      ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) := by
    calc ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ)
        ≤ ((N + 1).descFactorial (ρ + 1) : ℝ) * ((⌊δ 0⌋₊ : ℕ) : ℝ) *
            ∏ i ∈ J, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) := hle1
      _ ≤ ((r + 1).descFactorial (ρ + 1) : ℝ) * δ 0 * ∏ i ∈ J, δ i.succ := hle2
      _ < ((Sq ρ : ℝ) + 1) * ((Tq ρ + (ρ + 1)).choose (ρ + 1) : ℝ) := by
            have h := hE1ρ
            rw [show ((r + 1).descFactorial (ρ + 1) : ℝ) * (δ 0 * ∏ i ∈ J, δ i.succ)
                = ((r + 1).descFactorial (ρ + 1) : ℝ) * δ 0 * ∏ i ∈ J, δ i.succ
                from by ring] at h
            exact h
  exact absurd hlt (lt_irrefl _)

end Work.BW

end

/- SOURCE: Submission.Work.BW.transversal_exclusion_spec -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem transversal_exclusion_spec {N r : ℕ} (hr : 2 ≤ r) (hNr : N < r)
    (δ : Fin (N + 1) → ℝ) (hδnn : ∀ i, 0 ≤ δ i) (hδ0 : 1 ≤ δ 0) (hδ1 : ∀ i, 1 ≤ ⌊δ i⌋₊)
    (Sq Tq : ℕ → ℕ) (hSa : ∀ m, m < N → Sq (m + 1) ≤ Sq m)
    (hTa : ∀ m, m < N → Tq (m + 1) ≤ Tq m)
    (hE0 : ∀ j : Fin N, ((r : ℝ) + 1) * δ j.succ < (Tq 0 : ℝ) + 1)
    (hE1 : ∀ m, m < r → ∀ e : Fin (N + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (θ : Fin N → ℂ)
    (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ) (m : ℕ)
    (hρN : ρ ≤ N) (hM : PrimSys M) (hε : ¬ (ε = true ∧ ρ = 0))
    (hm : m + 1 ≤ (if ε then 0 else 1) + ρ)
    (hcard : (ε = false → Sq m + 1 ≤ cardMod false M θ (Sq m)) ∧
             (2 ≤ ρ → Sq m + 1 ≤ cardMod true M θ (Sq m)) ∧
             (1 ≤ cardMod true M θ (Sq m)))
    (hineq : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
      (((Tq m + ((if ε then 0 else 1) + ρ)).choose ((if ε then 0 else 1) + ρ) : ℕ) : ℝ) *
          (cardMod ε M θ (Sq m) : ℝ) *
        ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
        (if ε then ((⌊δ 0⌋₊ : ℕ) : ℝ) else 1) *
          ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ)) :
    False := by
  cases ε with
  | false =>
    have hc : Sq m + 1 ≤ cardMod false M θ (Sq m) := hcard.1 rfl
    have hm' : m + 1 ≤ 1 + ρ := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hm
    have hineq' : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
        (((Tq m + (1 + ρ)).choose (1 + ρ) : ℕ) : ℝ) * (cardMod false M θ (Sq m) : ℝ) *
          ((N + 1 - (1 + ρ)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| * 1 *
          ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
          ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := by
      intro J hJ hΔ
      simpa only [Bool.false_eq_true, ↓reduceIte] using hineq J hJ hΔ
    exact transversal_false_gen hNr δ hδnn hδ0 hδ1 Sq Tq hSa hTa hE1 θ ρ M m hρN hM hm' hc hineq'
  | true =>
    have hρ1 : 1 ≤ ρ := by
      by_contra h
      exact hε ⟨rfl, by omega⟩
    have hmρ : m + 1 ≤ ρ := by
      have h := hm
      simp only [↓reduceIte, Nat.zero_add] at h
      exact h
    by_cases hρ2 : 2 ≤ ρ
    · have hc : Sq m + 1 ≤ cardMod true M θ (Sq m) := hcard.2.1 hρ2
      have hineq' : ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
          (((Tq m + ρ).choose ρ : ℕ) : ℝ) * (cardMod true M θ (Sq m) : ℝ) *
            ((N + 1 - ρ).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
            ((⌊δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
            ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := by
        intro J hJ hΔ
        simpa only [↓reduceIte, Nat.zero_add] using hineq J hJ hΔ
      exact transversal_true_gen hNr δ hδnn hδ1 Sq Tq hSa hTa hE1 θ ρ M m hρN hM hρ2 hmρ hc hineq'
    · have hρe : ρ = 1 := by omega
      subst hρe
      have hm1 : m + 1 ≤ 1 := hmρ
      have hc : 1 ≤ cardMod true M θ (Sq m) := hcard.2.2
      have hineq' : ∀ (J : Finset (Fin N)) (hJ : J.card = 1), minorJ M J hJ ≠ 0 →
          (((Tq m + 1).choose 1 : ℕ) : ℝ) * (cardMod true M θ (Sq m) : ℝ) *
            ((N + 1 - 1).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
            ((⌊δ 0⌋₊ : ℕ) : ℝ) * ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
            ((N + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := by
        intro J hJ hΔ
        simpa only [↓reduceIte, Nat.zero_add] using hineq J hJ hΔ
      exact transversal_true_one_gen hNr δ hδnn hδ1 Sq Tq hE0 θ M m hM hm1 hc hineq'

end Work.BW

end

/- SOURCE: Submission.Work.BW.B_eq_zero_of_deg_lt_one -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem B_eq_zero_of_deg_lt_one {r : ℕ} (hr : 2 ≤ r) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : P ≠ 0) (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j)
    (h𝒟0 : 1 ≤ 𝒟 0) (𝒮 𝒯 : ℝ) (Sq Tq : ℕ → ℕ)
    (hSa : ∀ m, m < r → Sq (m + 1) ≤ Sq m) (hTa : ∀ m, m < r → Tq (m + 1) ≤ Tq m)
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
    (i : Fin r) (hi : 𝒟 i.succ < 1) :
    B i = 0 := by
  classical
  by_contra hBi
  -- linear algebra: the kernel of `c` is spanned by `B`
  have hker := ker_c_eq_span_B c hc B hB hcB
  -- reduce to the quotient polytope
  obtain ⟨N', σ, P', δ, w, hN'lt, hσinj, hi_range, hP'ne, hδnn, hδ0, hδ1, hdeg',
      hspan, hδeq, hw1, hw0, hvan'⟩ :=
    quotient_reduction P hP 𝒟 hdeg h𝒟0 Sq Tq 𝒮 𝒯 hSsum hTsum c B hB hker ℓ hvan i hi hBi
  have hSa' : ∀ m, m < N' → Sq (m + 1) ≤ Sq m := fun m hm => hSa m (by omega)
  have hTa' : ∀ m, m < N' → Tq (m + 1) ≤ Tq m := fun m hm => hTa m (by omega)
  -- the exclusions (E0), (E1) in the quotient
  have hE0δ : ∀ j : Fin N', ((r : ℝ) + 1) * δ j.succ < (Tq 0 : ℝ) + 1 := by
    intro j
    rw [hδeq j.succ, zeroDeg_liftIdx_succ]
    exact hE0 (σ j)
  have hE1δ : ∀ m, m < r → ∀ e : Fin (N' + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, δ i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ) := by
    intro m hm e he hsum
    have hInj : Function.Injective (liftIdx σ) := zeroDeg_liftIdx_injective hσinj
    let e' : Fin (r + 1) → ℕ := Function.extend (liftIdx σ) e (fun _ => 0)
    have happ : ∀ j : Fin (N' + 1), e' (liftIdx σ j) = e j :=
      fun j => Function.Injective.extend_apply hInj e (fun _ => 0) j
    have hzero : ∀ i : Fin (r + 1), i ∉ Set.range (liftIdx σ) → e' i = 0 :=
      fun i hi => Function.extend_apply' e (fun _ => 0) i hi
    have he'1 : ∀ i, e' i ≤ 1 := by
      intro i
      by_cases h : ∃ j, liftIdx σ j = i
      · obtain ⟨j, rfl⟩ := h; rw [happ j]; exact he j
      · rw [hzero i (by rintro ⟨j, hj⟩; exact h ⟨j, hj⟩)]; omega
    have he'sum : ∑ i, e' i = m + 1 := by
      rw [show (∑ i : Fin (r + 1), e' i) = ∑ j : Fin (N' + 1), e' (liftIdx σ j) from
        zeroDeg_sum_range_eq (liftIdx σ) hInj e' hzero]
      rw [Finset.sum_congr rfl (fun j _ => happ j), hsum]
    have hprod : ∏ i : Fin (r + 1), 𝒟 i ^ e' i = ∏ i : Fin (N' + 1), δ i ^ e i := by
      have h1 : ∏ i : Fin (r + 1), 𝒟 i ^ e' i =
          ∏ i ∈ (Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range (liftIdx σ))),
            𝒟 i ^ e' i :=
        (Finset.prod_subset (Finset.filter_subset _ _) (fun i _ hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hzero i hi, pow_zero])).symm
      have h2 : (Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range (liftIdx σ))) =
          (Finset.univ : Finset (Fin (N' + 1))).map ⟨liftIdx σ, hInj⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Set.mem_range]
      rw [h1, h2, Finset.prod_map]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Function.Embedding.coeFn_mk, happ j, hδeq j]
    rw [← hprod]
    exact hE1 m hm e' he'1 he'sum
  -- the operator family does not depend on the reduced coordinates' multipliers
  obtain ⟨ε, ρ, M', hρN, hM'prim, hε, m, hm, hineq0⟩ :=
    zero_estimate_stepwise (N := N') (q := r - 1 + 1) P' hP'ne (fun j => ⌊δ j⌋₊) hδ1 hdeg'
      w (fun j => Complex.exp (ℓ (σ j))) (fun j => Complex.exp_ne_zero _) Sq Tq hvan'
  -- the transversality: `ellW = k`
  have hLk : ellW w ε M' = (if ε then 0 else 1) + ρ := by
    have h1 : (Submodule.span ℂ (Set.range w) : Submodule ℂ (Fin (N' + 1) → ℂ)) = ⊤ := hspan
    rw [ellW, h1, top_inf_eq, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      finrank_lieSub hρN M' hM'prim.1 ε]
    rcases ε <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hineq : ∀ (J : Finset (Fin N')) (hJ : J.card = ρ), minorJ M' J hJ ≠ 0 →
      (((Tq m + ((if ε then 0 else 1) + ρ)).choose ((if ε then 0 else 1) + ρ) : ℕ) : ℝ) *
          (cardMod ε M' (fun j => Complex.exp (ℓ (σ j))) (Sq m) : ℝ) *
        ((N' + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℝ) * |(minorJ M' J hJ : ℝ)| *
        (if ε then ((⌊δ 0⌋₊ : ℕ) : ℝ) else 1) *
          ∏ i ∈ Jᶜ, ((⌊δ i.succ⌋₊ : ℕ) : ℝ) ≤
        ((N' + 1).factorial : ℝ) * ∏ i, ((⌊δ i⌋₊ : ℕ) : ℝ) := by
    intro J hJ hΔ
    have h := hineq0 J hJ hΔ
    rwa [hLk] at h
  -- the cardinality bounds on `cardMod`
  have hℓσ : LinearIndependent ℚ (fun j : Fin N' => ℓ (σ j)) := hℓ.comp σ hσinj
  have hcard : (ε = false → Sq m + 1 ≤ cardMod false M' (fun j => Complex.exp (ℓ (σ j))) (Sq m)) ∧
      (2 ≤ ρ → Sq m + 1 ≤ cardMod true M' (fun j => Complex.exp (ℓ (σ j))) (Sq m)) ∧
      (1 ≤ cardMod true M' (fun j => Complex.exp (ℓ (σ j))) (Sq m)) := by
    refine ⟨fun _ => ?_, fun hρ2 => ?_, ?_⟩
    · rw [cardMod_false]
    · rw [cardMod_true_of_linearIndependent hρ2 M' hM'prim.1 (fun j => ℓ (σ j)) hℓσ]
    · exact one_le_cardMod true M' (fun j => Complex.exp (ℓ (σ j))) (Sq m)
  exact (transversal_exclusion_spec hr hN'lt δ hδnn hδ0 hδ1 Sq Tq hSa' hTa' hE0δ hE1δ
    (fun j => Complex.exp (ℓ (σ j))) ε ρ M' m hρN hM'prim hε hm hcard hineq).elim

end Work.BW

end

/- SOURCE: Submission.Work.BW.hE1_extend -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `liftIdx σ` is injective whenever `σ` is. -/
lemma liftIdx_injective {N r : ℕ} {σ : Fin N → Fin r} (hσ : Function.Injective σ) :
    Function.Injective (liftIdx σ) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hab.symm (Fin.succ_ne_zero _)
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.succ_ne_zero _)
    | succ j =>
      simp only [liftIdx, Fin.cases_succ, Fin.succ_inj] at hab
      rw [hσ hab]

theorem hE1_extend {r N : ℕ} (σ : Fin N → Fin r) (hσ : StrictMono σ) (𝒟 : Fin (r + 1) → ℝ)
    (Sq Tq : ℕ → ℕ) (m : ℕ) (hm : m < r)
    (hE1 : ∀ m, m < r → ∀ e : Fin (r + 1) → ℕ, (∀ i, e i ≤ 1) → ∑ i, e i = m + 1 →
      ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, 𝒟 i ^ e i <
        ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ))
    (e : Fin (N + 1) → ℕ) (he : ∀ i, e i ≤ 1) (hsum : ∑ i, e i = m + 1) :
    ((r + 1).descFactorial (m + 1) : ℝ) * ∏ i, (𝒟 (liftIdx σ i)) ^ e i <
      ((Sq m : ℝ) + 1) * ((Tq m + m + 1).choose (m + 1) : ℝ) := by
  have hlinj : Function.Injective (liftIdx σ) := liftIdx_injective hσ.injective
  -- the support of `e`, and its image under `liftIdx σ`
  set s : Finset (Fin (N + 1)) := Finset.univ.filter (fun i => e i = 1) with hs
  set S : Finset (Fin (r + 1)) := s.image (liftIdx σ) with hS
  -- the pushed-forward exponent vector
  set e' : Fin (r + 1) → ℕ := (fun j => if j ∈ S then 1 else 0) with he'
  have hfilter : Finset.univ.filter (fun j : Fin (r + 1) => j ∈ S) = S := by
    ext j; simp
  have he'1 : ∀ j, e' j ≤ 1 := by
    intro j
    by_cases h : j ∈ S <;> simp [he', h]
  have hsum' : ∑ j, e' j = m + 1 := by
    rw [he']
    rw [← Finset.card_filter (fun j : Fin (r + 1) => j ∈ S) Finset.univ]
    rw [hfilter, hS, Finset.card_image_of_injective s hlinj, hs, Finset.card_filter]
    rw [show (∑ i ∈ Finset.univ, (if e i = 1 then (1:ℕ) else 0)) = ∑ i, e i from
        Finset.sum_congr rfl (fun i _ => by have hi := he i; split <;> omega)]
    exact hsum
  have hprod : ∏ j, 𝒟 j ^ e' j = ∏ i, (𝒟 (liftIdx σ i)) ^ e i := by
    have step1 : ∏ j, 𝒟 j ^ e' j = ∏ j ∈ S, 𝒟 j := by
      rw [he']
      rw [show (∏ j : Fin (r+1), 𝒟 j ^ (if j ∈ S then 1 else 0))
            = ∏ j ∈ Finset.univ, (if j ∈ S then 𝒟 j else 1) from
          Finset.prod_congr rfl (fun j _ => by by_cases h : j ∈ S <;> simp [h])]
      rw [← Finset.prod_filter (fun j : Fin (r+1) => j ∈ S) 𝒟]
      rw [hfilter]
    have step2 : ∏ j ∈ S, 𝒟 j = ∏ i ∈ s, 𝒟 (liftIdx σ i) := by
      rw [hS]
      exact Finset.prod_image (fun a _ b _ h => hlinj h)
    have step3 : ∏ i ∈ s, 𝒟 (liftIdx σ i) = ∏ i, (𝒟 (liftIdx σ i)) ^ e i := by
      rw [show (∏ i ∈ s, 𝒟 (liftIdx σ i)) = ∏ i ∈ s, (𝒟 (liftIdx σ i)) ^ e i from
          Finset.prod_congr rfl (fun i hi => by
            have hi1 : e i = 1 := by
              have hmem := hi
              rw [hs] at hmem
              exact (Finset.mem_filter.mp hmem).2
            rw [hi1, pow_one])]
      exact Finset.prod_subset (Finset.subset_univ s) (fun x _ hx => by
        have hx1 : e x ≠ 1 := by
          intro hx1
          exact hx (by rw [hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩)
        have hx0 : e x = 0 := by have hi := he x; omega
        rw [hx0, pow_zero])
    rw [step1, step2, step3]
  have key := hE1 m hm e' he'1 hsum'
  rwa [hprod] at key

end Work.BW

end

/- SOURCE: Submission.Work.BW.quotient_reduction_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The partial-degeneracy reduction without any hypothesis on `B`: drop the torus coordinates
`k` with `𝒟 k.succ < 1` (on which `P` has degree `0`), rename `P` onto the remaining coordinates
`range σ` (`σ` strictly increasing), and transport the vanishing of `applyDer c` at `ptS ℓ s` to
the vanishing of `applyW w` at `ptTheta (exp ∘ ℓ ∘ σ) s`, `w = (e₀, (0, c m ∘ σ))`.
This is `quotient_reduction` with `B`, `hB`, `hker`, `hBi` and the `span = ⊤` conjunct removed, and
with `StrictMono σ` and "every dropped coordinate is degenerate" added to the output. -/
theorem quotient_reduction_core {r : ℕ} (P : MvPolynomial (Fin (r + 1)) ℂ) (hP : P ≠ 0)
    (𝒟 : Fin (r + 1) → ℝ) (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ 𝒟 j) (h𝒟0 : 1 ≤ 𝒟 0)
    (Sq Tq : ℕ → ℕ) (𝒮 𝒯 : ℝ)
    (hSsum : ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) ≤ 𝒮)
    (hTsum : ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) ≤ 𝒯)
    (c : Fin (r - 1) → Fin r → ℚ) (ℓ : Fin r → ℂ)
    (hvan : ∀ s : ℕ, (s : ℝ) ≤ 𝒮 → ∀ (t0 : ℕ) (t : Fin (r - 1) → ℕ),
      ((t0 + ∑ m, t m : ℕ) : ℝ) ≤ 𝒯 →
      MvPolynomial.eval (ptS ℓ s) (applyDer c t0 t P) = 0)
    (i : Fin r) (hi : 𝒟 i.succ < 1) :
    ∃ (N' : ℕ) (σ : Fin N' → Fin r) (P' : MvPolynomial (Fin (N' + 1)) ℂ) (δ : Fin (N' + 1) → ℝ)
      (w : Fin (r - 1 + 1) → Fin (N' + 1) → ℂ),
      N' < r ∧ StrictMono σ ∧ (∀ k : Fin r, k ∉ Set.range σ → 𝒟 k.succ < 1) ∧ P' ≠ 0 ∧
      (∀ j, 0 ≤ δ j) ∧ 1 ≤ δ 0 ∧ (∀ j, 1 ≤ ⌊δ j⌋₊) ∧
      (∀ j, P'.degreeOf j ≤ ⌊δ j⌋₊) ∧
      (∀ j, δ j = 𝒟 (liftIdx σ j)) ∧
      (∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ))) ∧
      w 0 = Pi.single (0 : Fin (N' + 1)) (1 : ℂ) ∧
      (∀ s, s ≤ ∑ m ∈ Finset.range (N' + 1), Sq m → ∀ t : Fin (r - 1 + 1) → ℕ,
        ∑ k, t k ≤ ∑ m ∈ Finset.range (N' + 1), Tq m →
        MvPolynomial.eval (ptTheta (fun j => Complex.exp (ℓ (σ j))) s) (applyW w t P') = 0) := by
  classical
  -- `Z` is the set of coordinates where `𝒟 ≥ 1`; `σ` enumerates `Z` increasingly.
  set Z : Finset (Fin r) := Finset.univ.filter (fun k => 1 ≤ 𝒟 k.succ) with hZdef
  set σ : Fin Z.card → Fin r := ⇑(Z.orderEmbOfFin rfl) with hσdef
  have hσmono : StrictMono σ := (Z.orderEmbOfFin rfl).strictMono
  have hσinj : Function.Injective σ := hσmono.injective
  have hσrange : Set.range σ = ↑Z := Finset.range_orderEmbOfFin Z rfl
  have hσge : ∀ j, 1 ≤ 𝒟 (σ j).succ := by
    intro j
    have := Finset.orderEmbOfFin_mem Z rfl j
    simpa only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hσlt : ∀ k, k ∉ Set.range σ → 𝒟 k.succ < 1 := by
    intro k hk
    have hks : k ∉ Z := fun h => hk (by rw [hσrange]; exact h)
    simp only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and] at hks
    exact not_le.mp hks
  have hN'lt : Z.card < r := by
    have hssub : Z ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ Z, fun h => by
        have : i ∈ Z := by rw [h]; exact Finset.mem_univ i
        simp only [hZdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd this (not_le.mpr hi)⟩
    simpa using Finset.card_lt_card hssub
  have hZdeg : ∀ k, k ∉ Set.range σ → P.degreeOf k.succ = 0 := by
    intro k hk
    have hlt : (P.degreeOf k.succ : ℝ) < 1 := lt_of_le_of_lt (hdeg k.succ) (hσlt k hk)
    have : P.degreeOf k.succ < 1 := by exact_mod_cast hlt
    omega
  obtain ⟨P', hP'ren, hP'deg, hP'transfer⟩ :=
    zeroDeg_reduce (q := r - 1 + 1) σ hσmono P hZdeg
  -- the invariant-derivation family `W` on the big torus and the transported family `w`
  let W : Fin (r - 1 + 1) → Fin (r + 1) → ℂ :=
    Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun ii : Fin r => ((c m ii : ℚ) : ℂ)))
  let w : Fin (r - 1 + 1) → Fin (Z.card + 1) → ℂ :=
    Fin.cons (Pi.single (0 : Fin (Z.card + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun j : Fin Z.card => ((c m (σ j) : ℚ) : ℂ)))
  have hWdef : W = Fin.cons (Pi.single (0 : Fin (r + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun ii : Fin r => ((c m ii : ℚ) : ℂ))) := rfl
  have hwdef : w = Fin.cons (Pi.single (0 : Fin (Z.card + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => Fin.cons 0 (fun j : Fin Z.card => ((c m (σ j) : ℚ) : ℂ))) := rfl
  have hWw : (fun k => W k ∘ liftIdx σ) = w := by
    rw [hWdef, hwdef]
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · rw [Fin.cons_zero, Fin.cons_zero]; exact qr_pi_single σ
    · rw [Fin.cons_succ, Fin.cons_succ]; exact qr_cons σ (c m)
  have hw0 : w 0 = Pi.single (0 : Fin (Z.card + 1)) (1 : ℂ) := by
    rw [hwdef]; exact Fin.cons_zero _ _
  have hw1 : ∀ m : Fin (r - 1),
      w m.succ = Fin.cons 0 (fun j : Fin Z.card => ((c m (σ j) : ℚ) : ℂ)) := by
    intro m; rw [hwdef]; exact Fin.cons_succ _ _ _
  have hδnn : ∀ j : Fin (Z.card + 1), (0:ℝ) ≤ (fun j => 𝒟 (liftIdx σ j)) j := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [zeroDeg_liftIdx_zero]; linarith [h𝒟0]
    · simp only [zeroDeg_liftIdx_succ]; linarith [hσge k]
  have hδ0 : (1:ℝ) ≤ (fun j => 𝒟 (liftIdx σ j)) 0 := by
    simp only [zeroDeg_liftIdx_zero]; exact h𝒟0
  have hδ1 : ∀ j : Fin (Z.card + 1), (1:ℕ) ≤ ⌊(fun j => 𝒟 (liftIdx σ j)) j⌋₊ := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [zeroDeg_liftIdx_zero]; exact (Nat.one_le_floor_iff _).mpr h𝒟0
    · simp only [zeroDeg_liftIdx_succ]; exact (Nat.one_le_floor_iff _).mpr (hσge k)
  have hdeg' : ∀ j : Fin (Z.card + 1), P'.degreeOf j ≤ ⌊(fun j => 𝒟 (liftIdx σ j)) j⌋₊ := by
    intro j
    rw [hP'deg j]
    exact Nat.le_floor (by simpa using hdeg (liftIdx σ j))
  refine ⟨Z.card, σ, P', (fun j => 𝒟 (liftIdx σ j)), w,
    hN'lt, hσmono, hσlt, ?_, hδnn, hδ0, hδ1, hdeg', ?_, hw1, hw0, ?_⟩
  · intro h0; exact hP (by rw [← hP'ren, h0, map_zero])
  · intro j; rfl
  · intro s hs t ht
    have hsub : Finset.range (Z.card + 1) ⊆ Finset.range (r + 1) := Finset.range_mono (by omega)
    have hSbound : (s : ℝ) ≤ 𝒮 := by
      have hle : (∑ m ∈ Finset.range (Z.card + 1), Sq m) ≤ (∑ m ∈ Finset.range (r + 1), Sq m) :=
        Finset.sum_le_sum_of_subset hsub
      have h1 : (s : ℝ) ≤ ((∑ m ∈ Finset.range (Z.card + 1), Sq m : ℕ) : ℝ) := by
        exact_mod_cast hs
      have h2 : ((∑ m ∈ Finset.range (Z.card + 1), Sq m : ℕ) : ℝ) ≤
          ((∑ m ∈ Finset.range (r + 1), Sq m : ℕ) : ℝ) := by exact_mod_cast hle
      linarith [h1, h2, hSsum]
    have hTbound : ((t 0 + ∑ m : Fin (r - 1), t m.succ : ℕ) : ℝ) ≤ 𝒯 := by
      have hle : (∑ m ∈ Finset.range (Z.card + 1), Tq m) ≤ (∑ m ∈ Finset.range (r + 1), Tq m) :=
        Finset.sum_le_sum_of_subset hsub
      have ht' : (t 0 + ∑ m : Fin (r - 1), t m.succ) ≤ ∑ m ∈ Finset.range (Z.card + 1), Tq m := by
        simpa only [Fin.sum_univ_succ] using ht
      have h1 : ((t 0 + ∑ m : Fin (r - 1), t m.succ : ℕ) : ℝ) ≤
          ((∑ m ∈ Finset.range (r + 1), Tq m : ℕ) : ℝ) := by
        exact_mod_cast le_trans ht' hle
      linarith [h1, hTsum]
    have hT := hP'transfer W t (fun j => Complex.exp (ℓ j)) s
    have hθσ : (fun j => Complex.exp (ℓ j)) ∘ σ = (fun j => Complex.exp (ℓ (σ j))) := by
      funext j; rfl
    rw [hWdef, hWw, hθσ, qr_ptS, applyW_cons_eq_applyDer] at hT
    exact hT.symm.trans (hvan s hSbound (t 0) (fun m => t m.succ) hTbound)

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_ker_dot -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The hyperplane `{u : Fin n → ℚ | ∑ i, f i * u i = 0}` cut out by a nonzero functional `f`
has `ℚ`-dimension `n - 1`. -/
lemma finrank_ker_dot {n : ℕ} (f : Fin n → ℚ) (hf : f ≠ 0) :
    Module.finrank ℚ ↥(LinearMap.ker
      ((∑ i : Fin n, f i • LinearMap.proj i) : (Fin n → ℚ) →ₗ[ℚ] ℚ)) = n - 1 := by
  -- The functional `φ = ∑ i, f i • proj i` is nonzero as soon as `f` is: evaluating at the
  -- `j`-th standard basis vector recovers `f j`.
  have hφ : (∑ i : Fin n, f i • LinearMap.proj i : (Fin n → ℚ) →ₗ[ℚ] ℚ) ≠ 0 := by
    intro h
    apply hf
    funext j
    have key : (∑ i : Fin n, f i • LinearMap.proj i :
        (Fin n → ℚ) →ₗ[ℚ] ℚ) (Pi.single j 1) = f j := by
      rw [LinearMap.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h2 := congrArg (fun g : (Fin n → ℚ) →ₗ[ℚ] ℚ => g (Pi.single j 1)) h
    rw [key, LinearMap.zero_apply] at h2
    exact h2
  -- Rank–nullity for a nonzero functional into a field: the kernel has codimension `1`.
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  rw [Module.finrank_pi ℚ, Fintype.card_fin] at h1
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.span_cast_rat_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The coefficientwise cast `(Fin n → ℚ) → (Fin n → ℂ)` as a `ℚ`-linear map. -/
noncomputable def castH (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℂ) :=
  LinearMap.pi (fun j : Fin n => (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj j))

/-- If two families of rational vectors span the same `ℚ`-subspace, then the corresponding
families of complex vectors (entrywise cast) span the same `ℂ`-subspace. -/
lemma span_cast_rat_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (u : ι → Fin n → ℚ) (v : κ → Fin n → ℚ)
    (h : Submodule.span ℚ (Set.range u) = Submodule.span ℚ (Set.range v)) :
    Submodule.span ℂ (Set.range (fun m : ι => fun j : Fin n => ((u m j : ℚ) : ℂ)))
      = Submodule.span ℂ (Set.range (fun m : κ => fun j : Fin n => ((v m j : ℚ) : ℂ))) := by
  have hU : Set.range (fun m : ι => fun j : Fin n => ((u m j : ℚ) : ℂ)) = castH n '' Set.range u :=
    Set.range_comp (castH n) u
  have hV : Set.range (fun m : κ => fun j : Fin n => ((v m j : ℚ) : ℂ)) = castH n '' Set.range v :=
    Set.range_comp (castH n) v
  rw [hU, hV,
    ← Submodule.span_span_of_tower ℚ ℂ (castH n '' Set.range u),
    ← Submodule.span_span_of_tower ℚ ℂ (castH n '' Set.range v),
    ← Submodule.map_span (castH n) (Set.range u),
    ← Submodule.map_span (castH n) (Set.range v)]
  rw [h]

end Work.BW

end

/- SOURCE: Submission.Work.BW.span_comp_eq_ker -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- If `c : Fin (r-1) → Fin r → ℚ` is a `ℚ`-independent family of vectors orthogonal to a
nonzero integral vector `B`, and `σ` enumerates the coordinates where `B` may be nonzero (`B`
vanishes off `range σ`), then the family `c m ∘ σ` spans exactly the orthogonal complement of
`B ∘ σ` inside `ℚ^{N'}`. -/
lemma span_comp_eq_ker {r N' : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (B : Fin r → ℤ) (hB : B ≠ 0) (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0)
    (hBZ : ∀ k : Fin r, k ∉ Set.range σ → B k = 0) :
    Submodule.span ℚ (Set.range (fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)))
      = LinearMap.ker
          ((∑ j : Fin N', (B (σ j) : ℚ) • LinearMap.proj j) : (Fin N' → ℚ) →ₗ[ℚ] ℚ) := by
  classical
  let F : (Fin r → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin r, (B i : ℚ) • LinearMap.proj i
  let Fσ : (Fin N' → ℚ) →ₗ[ℚ] ℚ := ∑ j : Fin N', (B (σ j) : ℚ) • LinearMap.proj j
  let ρ : (Fin r → ℚ) →ₗ[ℚ] (Fin N' → ℚ) :=
    { toFun := fun u => fun j => u (σ j)
      map_add' := by intro u w; rfl
      map_smul' := by intro a u; rfl }
  have hF_apply : ∀ u : Fin r → ℚ, F u = ∑ i, (B i : ℚ) * u i := by
    intro u
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hFσ_apply : ∀ v : Fin N' → ℚ, Fσ v = ∑ j, (B (σ j) : ℚ) * v j := by
    intro v
    simp only [Fσ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  -- The sum identity rewriting the `Fin r` sum as a sum over `σ`.
  have hsum_id : ∀ u : Fin r → ℚ,
      (∑ j : Fin N', (B (σ j) : ℚ) * u (σ j)) = ∑ i : Fin r, (B i : ℚ) * u i := by
    intro u
    rw [← Finset.sum_image (f := fun i : Fin r => (B i : ℚ) * u i) (g := σ) (s := Finset.univ)
          (hσ.injOn)]
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ)) (fun x _ hx => by
          have hx' : x ∉ Set.range σ := by
            intro hr
            obtain ⟨a, ha⟩ := hr
            exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          simp [hBZ x hx'])]
  -- Key: `Fσ ∘ ρ = F`.
  have hcomp : Fσ.comp ρ = F := by
    apply LinearMap.ext
    intro u
    show Fσ (ρ u) = F u
    rw [hFσ_apply, hF_apply]
    exact hsum_id u
  -- The kernel of `F` is the span of `c`.
  have hker : LinearMap.ker F = Submodule.span ℚ (Set.range c) := by
    apply le_antisymm
    · intro u hu
      by_contra huc
      obtain ⟨w, hw, huw⟩ := ker_orth c u huc
      obtain ⟨t, ht⟩ := ker_c_eq_span_B c hc B hB hcB w hw
      apply huw
      rw [ht]
      have hu0 : F u = 0 := LinearMap.mem_ker.mp hu
      have hu_sum : (∑ i : Fin r, u i * (B i : ℚ)) = 0 := by
        rw [show (∑ i : Fin r, u i * (B i : ℚ)) = F u from by
              rw [hF_apply]; exact Finset.sum_congr rfl (fun i _ => by ring)]
        exact hu0
      calc (∑ i : Fin r, u i * (t * (B i : ℚ)))
          = t * (∑ i : Fin r, u i * (B i : ℚ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 0 := by rw [hu_sum, mul_zero]
    · rw [Submodule.span_le]
      rintro u ⟨m, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [hF_apply]
      rw [show (∑ i : Fin r, (B i : ℚ) * c m i) = ∑ i : Fin r, c m i * (B i : ℚ) from
            Finset.sum_congr rfl (fun i _ => by ring)]
      exact hcB m
  -- The goal's LHS is the image of `span (range c)` under `ρ`.
  have hmap : Submodule.span ℚ (Set.range (fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)))
      = Submodule.map ρ (Submodule.span ℚ (Set.range c)) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨c m, ⟨m, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, rfl⟩
  change Submodule.span ℚ (Set.range (fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)))
      = LinearMap.ker Fσ
  rw [hmap, ← hker]
  apply le_antisymm
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := hw
    apply LinearMap.mem_ker.mpr
    rw [show Fσ (ρ u) = F u from congrArg (fun g : (Fin r → ℚ) →ₗ[ℚ] ℚ => g u) hcomp]
    exact LinearMap.mem_ker.mp hu
  · intro v hv
    have hρu : ρ (Function.extend σ v 0) = v := by
      funext j
      exact hσ.extend_apply v 0 j
    refine ⟨Function.extend σ v 0, ?_, hρu⟩
    apply LinearMap.mem_ker.mpr
    rw [show F (Function.extend σ v 0) = Fσ (ρ (Function.extend σ v 0)) from
          (congrArg (fun g : (Fin r → ℚ) →ₗ[ℚ] ℚ => g (Function.extend σ v 0)) hcomp).symm]
    rw [hρu]
    exact LinearMap.mem_ker.mp hv

end Work.BW

end

/- SOURCE: Submission.Work.BW.reduced_span_eq -/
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

/-- The linear map `v ↦ Fin.cons 0 v` from `ℂ^{N'}` to `ℂ^{N'+1}` (insertion of a zero
in the coordinate `0`). -/
private def bwLocal868_consZeroLM (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun v := Fin.cons 0 v
  map_add' u v := by
    funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;> simp
  map_smul' a u := by
    funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;> simp

/-- When `B` vanishes off `range σ`, the restricted family `(e₀, (0, c m ∘ σ))` (which has `r - 1`
possibly dependent torus vectors) spans the same `ℂ`-space as `(e₀, (0, c' m))` for a
`ℚ`-independent family `c'` of `N' - 1` vectors orthogonal to `B ∘ σ`: both spans are
`ℂe₀ ⊕ ((B ∘ σ)^⊥ ⊗ ℂ)`. -/
theorem reduced_span_eq {r N' : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (B : Fin r → ℤ) (hB : B ≠ 0) (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0)
    (hBZ : ∀ k : Fin r, k ∉ Set.range σ → B k = 0)
    (w : Fin (r - 1 + 1) → Fin (N' + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ))) :
    ∃ c' : Fin (N' - 1) → Fin N' → ℚ, LinearIndependent ℚ c' ∧
      (∀ m, ∑ j, c' m j * (B (σ j) : ℚ) = 0) ∧
      Submodule.span ℂ (Set.range w) =
        Submodule.span ℂ (Set.range
          (Fin.cons (Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
            (fun m : Fin (N' - 1) => Fin.cons 0 (fun j : Fin N' => ((c' m j : ℚ) : ℂ))) :
            Fin (N' - 1 + 1) → Fin (N' + 1) → ℂ)) := by
  classical
  -- `B ∘ σ` does not vanish identically, because `B ≠ 0` and `B` vanishes off `range σ`.
  have hBj : ∃ j : Fin N', B (σ j) ≠ 0 := by
    by_contra h
    refine hB (funext fun k => ?_)
    by_cases hk : k ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hk
      by_contra hj
      exact h ⟨j, hj⟩
    · exact hBZ k hk
  -- The dot-product functional with `B ∘ σ` and its kernel `K = (B ∘ σ)^⊥`.
  let φ : (Fin N' → ℚ) →ₗ[ℚ] ℚ := ∑ j : Fin N', (B (σ j) : ℚ) • LinearMap.proj j
  have hφapp : ∀ u : Fin N' → ℚ, φ u = ∑ j, (B (σ j) : ℚ) * u j := by
    intro u; simp [φ, Finset.sum_apply]
  have hBσ : (fun j : Fin N' => ((B (σ j) : ℤ) : ℚ)) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hBj
    have h1 : ((B (σ j) : ℤ) : ℚ) = 0 := congr_fun h0 j
    exact hj (by exact_mod_cast h1)
  -- `K` is a hyperplane.
  have hfin : Module.finrank ℚ ↥(LinearMap.ker φ) = N' - 1 := by
    have h2 := finrank_ker_dot (fun j : Fin N' => ((B (σ j) : ℤ) : ℚ)) hBσ
    simpa [φ] using h2
  -- A `ℚ`-basis `c'` of `K`.
  let bK : Module.Basis (Fin (N' - 1)) ℚ ↥(LinearMap.ker φ) :=
    Module.finBasisOfFinrankEq ℚ ↥(LinearMap.ker φ) hfin
  let c' : Fin (N' - 1) → Fin N' → ℚ := fun m => (bK m : Fin N' → ℚ)
  have hc'LI : LinearIndependent ℚ c' := by
    have h1 : LinearIndependent ℚ ⇑bK := bK.linearIndependent
    have h2 := h1.map' (Submodule.subtype (LinearMap.ker φ)) (Submodule.ker_subtype _)
    simpa [c', Function.comp_def] using h2
  have hc'orth : ∀ m, ∑ j, c' m j * (B (σ j) : ℚ) = 0 := by
    intro m
    have hm : φ (c' m) = 0 := by
      have h3 := (bK m).2
      simpa [c'] using h3
    rw [hφapp] at hm
    exact Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _) hm
  refine ⟨c', hc'LI, hc'orth, ?_⟩
  -- The two rational spanning families both span `K`.
  have hspan₁ : Submodule.span ℚ (Set.range (fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)))
      = LinearMap.ker φ := by
    have h := span_comp_eq_ker σ hσ c hc B hB hcB hBZ
    simpa [φ] using h
  have hspan₂ : Submodule.span ℚ (Set.range c') = LinearMap.ker φ := by
    have hrange : Set.range c'
        = Set.range ((Submodule.subtype (LinearMap.ker φ)) ∘ ⇑bK) := rfl
    rw [hrange, Set.range_comp, ← Submodule.map_span, bK.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hcast := span_cast_rat_eq (fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)) c'
    (hspan₁.trans hspan₂.symm)
  -- Inserting a zero coordinate preserves the span comparison.
  have hcons : Submodule.span ℂ (Set.range (fun m : Fin (r - 1) =>
        bwLocal868_consZeroLM N' (fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ))))
      = Submodule.span ℂ (Set.range (fun m : Fin (N' - 1) =>
        bwLocal868_consZeroLM N' (fun j : Fin N' => ((c' m j : ℚ) : ℂ)))) := by
    change Submodule.span ℂ (Set.range (bwLocal868_consZeroLM N' ∘
        (fun m : Fin (r - 1) => fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ))))
      = Submodule.span ℂ (Set.range (bwLocal868_consZeroLM N' ∘
        (fun m : Fin (N' - 1) => fun j : Fin N' => ((c' m j : ℚ) : ℂ))))
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span, hcast]
  -- `w` and the `c'`-family are both `Fin.cons e₀ (fun m => consZero ...)`.
  have hw_eq : w = Fin.cons (Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
      (fun m : Fin (r - 1) => bwLocal868_consZeroLM N' (fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ))) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
    · rw [Fin.cons_zero]; exact hw0
    · rw [Fin.cons_succ, hw1 m]; rfl
  have hw'_eq : (Fin.cons (Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
      (fun m : Fin (N' - 1) => Fin.cons 0 (fun j : Fin N' => ((c' m j : ℚ) : ℂ))) :
        Fin (N' - 1 + 1) → Fin (N' + 1) → ℂ)
      = Fin.cons (Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
      (fun m : Fin (N' - 1) => bwLocal868_consZeroLM N' (fun j : Fin N' => ((c' m j : ℚ) : ℂ))) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
    · rw [Fin.cons_zero, Fin.cons_zero]
    · rw [Fin.cons_succ, Fin.cons_succ]
      simp [bwLocal868_consZeroLM]
  rw [hw_eq, hw'_eq, Fin.range_cons, Fin.range_cons, Submodule.span_insert,
    Submodule.span_insert, hcons]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mem_span_extM -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Casting `extM σ M' j` to `ℚ` is the same as extending the `ℚ`-vector `M' j` by zero. -/
lemma extM_cast_rat {r N ρ : ℕ} (σ : Fin N → Fin r)
    (M' : Fin ρ → Fin N → ℤ) (j : Fin ρ) :
    (fun i : Fin r => ((extM σ M' j i : ℤ) : ℚ)) =
      Function.extend σ (fun k : Fin N => ((M' j k : ℤ) : ℚ)) 0 := by
  funext i
  change ((Function.extend σ (M' j) 0 i : ℤ) : ℚ) =
      Function.extend σ (fun k : Fin N => ((M' j k : ℤ) : ℚ)) 0 i
  rw [Function.apply_extend (f := σ) (g := M' j) (fun z : ℤ => (z : ℚ)) (0 : Fin r → ℤ) i]
  rfl

/-- `Function.extend σ · 0` preserves the membership in the span of the extended rows. -/
theorem mem_span_extM {r N ρ : ℕ} (σ : Fin N → Fin r) (hσ : Function.Injective σ)
    (M' : Fin ρ → Fin N → ℤ) (B : Fin r → ℤ)
    (hBZ : ∀ i : Fin r, i ∉ Set.range σ → B i = 0)
    (hB' : (fun i : Fin N => (B (σ i) : ℚ)) ∈
      Submodule.span ℚ (Set.range fun (j : Fin ρ) (i : Fin N) => (M' j i : ℚ))) :
    (fun i : Fin r => (B i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun (j : Fin ρ) (i : Fin r) => (extM σ M' j i : ℚ)) := by
  classical
  -- The ℚ-linear "extension by zero along `σ`" map `Fin N → ℚ →ₗ[ℚ] Fin r → ℚ`.
  set L : (Fin N → ℚ) →ₗ[ℚ] (Fin r → ℚ) := Function.ExtendByZero.linearMap ℚ σ with hL
  set S : Set (Fin r → ℚ) :=
    Set.range fun (j : Fin ρ) (i : Fin r) => (extM σ M' j i : ℚ) with hS
  -- The rows of `M'` are mapped to the rows of `extM σ M'`.
  have hmap : ∀ x ∈ Set.range (fun (j : Fin ρ) (i : Fin N) => (M' j i : ℚ)),
      L x ∈ Submodule.span ℚ S := by
    rintro x ⟨j, rfl⟩
    refine Submodule.subset_span ⟨j, ?_⟩
    show (fun i : Fin r => (extM σ M' j i : ℚ)) = L (fun i : Fin N => (M' j i : ℚ))
    rw [hL]
    ext i
    rw [Function.ExtendByZero.linearMap_apply]
    exact congr_fun (extM_cast_rat σ M' j) i
  -- Therefore the image of the span of the rows of `M'` lies in the span of the rows of `extM`.
  have hle : Submodule.span ℚ (Set.range fun (j : Fin ρ) (i : Fin N) => (M' j i : ℚ))
      ≤ Submodule.comap L (Submodule.span ℚ S) := Submodule.span_le.mpr hmap
  -- `L` fixes `B` because `B` vanishes off `range σ`.
  have hLx : L (fun i : Fin N => (B (σ i) : ℚ)) = (fun i : Fin r => (B i : ℚ)) := by
    funext i
    rw [hL, Function.ExtendByZero.linearMap_apply]
    by_cases hi : i ∈ Set.range σ
    · obtain ⟨a, rfl⟩ := hi
      rw [Function.Injective.extend_apply hσ]
    · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi), hBZ i hi]
      simp
  rw [← hLx]
  exact hle hB'

end Work.BW

end

/- SOURCE: Submission.Work.BW.extM_sum_abs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `extM_sum_abs`: the weight sums of `extM σ M'` and of `M'` agree

`extM σ M'` extends the rows of an integer matrix `M' : Fin ρ → Fin N → ℤ` by zero off the
coordinate set `range σ`, `σ : Fin N → Fin r` being injective (`DefsMP`). Consequently, for any
weight function `a : Fin r → ℝ`, the sum `∑ i, a i * |(extM σ M' j i : ℝ)|` only sees the columns
`σ i`, where the entry is `M' j i`, and so collapses to `∑ i, a (σ i) * |(M' j i : ℝ)|`. Taking
the product over the rows `j : Fin ρ` gives the identity below.

This is the `cardMod`-style bookkeeping used in the partial-degeneracy reduction
(`zeroDeg_reduce`, `extM_primSys`, `extM_cardMod`, `extM_minorJ`).
-/

namespace Work.BW

theorem extM_sum_abs {r N ρ : ℕ} (σ : Fin N → Fin r) (hσ : Function.Injective σ)
    (M' : Fin ρ → Fin N → ℤ) (a : Fin r → ℝ) :
    (∏ j, ∑ i : Fin r, a i * |(extM σ M' j i : ℝ)|) =
      ∏ j, ∑ i : Fin N, a (σ i) * |(M' j i : ℝ)| := by
  refine Finset.prod_congr rfl (fun j _ => ?_)
  -- `extM` recovers `M'` on the columns in `range σ` and vanishes off it.
  have hmem : ∀ i : Fin N, extM σ M' j (σ i) = M' j i := by
    intro i; simp only [extM]; exact hσ.extend_apply (M' j) 0 i
  have hzero : ∀ i : Fin r, i ∉ Set.range σ → extM σ M' j i = 0 := by
    intro i hi; simp only [extM]; exact Function.extend_apply' _ _ _ hi
  -- the sum over all of `Fin r` is the sum over `range σ`
  have hsub : (∑ i ∈ Finset.univ.image σ, a i * |(extM σ M' j i : ℝ)|)
      = ∑ i : Fin r, a i * |(extM σ M' j i : ℝ)| := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    rw [hzero x (fun hcon => hx (Set.mem_range.mp hcon))]
    simp
  rw [← hsub]
  -- reindex the sum over `range σ` by the injective map `σ`
  rw [Finset.sum_image (s := Finset.univ) (g := σ)
        (f := fun i => a i * |(extM σ M' j i : ℝ)|) (fun x _ y _ h => hσ h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hmem i]

end Work.BW

end

/- SOURCE: Submission.Work.BW.reduced_orth_mem_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If `B` vanishes off `range σ` and `c` is a `ℚ`-basis of `B^⊥ ⊂ ℚ^r` (`c` independent,
orthogonal to `B`), then the `ℚ`-span of the restricted rows `c m ∘ σ` contains every vector
of `ℚ^N'` orthogonal to `B ∘ σ`. -/
theorem reduced_orth_mem_span {r N' : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (B : Fin r → ℤ) (hB : B ≠ 0) (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0)
    (hBZ : ∀ k : Fin r, k ∉ Set.range σ → B k = 0)
    (v : Fin N' → ℚ) (hv : ∑ j, (B (σ j) : ℚ) * v j = 0) :
    v ∈ Submodule.span ℚ (Set.range fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)) := by
  classical
  -- `B ≠ 0` gives a nonzero coordinate, hence `r ≠ 0`.
  obtain ⟨i0, hi0⟩ : ∃ i, B i ≠ 0 := by
    by_contra h
    apply hB
    funext i
    by_contra hne
    exact h ⟨i, hne⟩
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt
  -- The linear functional `u ↦ ∑ i, B i * u i` on `ℚ^r`.
  let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => ∑ i, (B i : ℚ) * u i
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a b => by
        show (∑ i, (B i : ℚ) * (a * b i)) = a * ∑ i, (B i : ℚ) * b i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  have φ_apply : ∀ u : Fin r → ℚ, φ u = ∑ i, (B i : ℚ) * u i := fun u => rfl
  -- `φ` evaluated on the standard basis vector `Pi.single k 1` is `B k`.
  have hφsingle : ∀ k : Fin r, φ (Pi.single k (1:ℚ)) = (B k : ℚ) := by
    intro k
    rw [φ_apply]
    have hk : (B k : ℚ) = (B k : ℚ) * (Pi.single k (1:ℚ) : Fin r → ℚ) k := by
      rw [Pi.single_eq_same, mul_one]
    rw [hk]
    exact Finset.sum_eq_single (f := fun i => (B i : ℚ) * (Pi.single k (1:ℚ) : Fin r → ℚ) i) k
      (fun b _ hb => by simp [hb])
      (fun hk' => absurd (Finset.mem_univ k) hk')
  have hf : φ ≠ 0 := by
    intro h
    have h0 : φ (Pi.single i0 (1:ℚ)) = 0 := by simp [h]
    rw [hφsingle i0] at h0
    exact (Int.cast_ne_zero.mpr hi0) h0
  -- `c` is contained in `ker φ`.
  have hspan_le : Submodule.span ℚ (Set.range c) ≤ φ.ker := by
    rw [Submodule.span_le]
    rintro w ⟨m, rfl⟩
    change c m ∈ φ.ker
    rw [LinearMap.mem_ker, φ_apply]
    rw [Finset.sum_congr rfl (fun i _ => mul_comm ((B i : ℚ)) (c m i)), hcB m]
  have hfin_span : Module.finrank ℚ ↥(Submodule.span ℚ (Set.range c)) = r - 1 := by
    rw [finrank_span_eq_card hc, Fintype.card_fin]
  have hfin_ker : Module.finrank ℚ ↥(φ.ker) = r - 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ) hf
    rw [Module.finrank_fintype_fun_eq_card ℚ, Fintype.card_fin] at h
    omega
  -- Hence `span c = ker φ` (both are `(r-1)`-dimensional subspaces of `ℚ^r`).
  have hspan_eq : Submodule.span ℚ (Set.range c) = φ.ker :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_span, hfin_ker])
  -- Spread `v` to a vector `u` on `Fin r`, supported on `range σ`.
  set u : Fin r → ℚ := ∑ j, v j • (Pi.single (σ j) (1 : ℚ) : Fin r → ℚ) with hu_def
  have hu_apply : ∀ j : Fin N', u (σ j) = v j := by
    intro j
    simp only [hu_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hfj : v j * (Pi.single (σ j) (1:ℚ) : Fin r → ℚ) (σ j) = v j := by
      rw [Pi.single_eq_same, mul_one]
    rw [← hfj]
    exact Finset.sum_eq_single (f := fun k => v k * (Pi.single (σ k) (1:ℚ) : Fin r → ℚ) (σ j)) j
      (fun k _ hk => by
        have hjk : σ j ≠ σ k := fun h => hk (hσ h).symm
        simp [hjk])
      (fun hj => absurd (Finset.mem_univ j) hj)
  have hφu : φ u = 0 := by
    simp only [hu_def, map_sum, LinearMap.map_smul, hφsingle]
    rw [show (∑ j, v j • (B (σ j) : ℚ)) = ∑ j, (B (σ j) : ℚ) * v j from
      Finset.sum_congr rfl (fun j _ => by rw [smul_eq_mul, mul_comm]), hv]
  have hu_ker : u ∈ φ.ker := LinearMap.mem_ker.mpr hφu
  have hu_span : u ∈ Submodule.span ℚ (Set.range c) := by
    rw [hspan_eq]; exact hu_ker
  -- Expand `u` in the basis `c`, then restrict to `range σ`.
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (v := c) ℚ).mp hu_span
  have key : ∀ j : Fin N', u (σ j) = ∑ m, a m * c m (σ j) := by
    intro j
    rw [← ha]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hveq : v = ∑ m, a m • (fun j : Fin N' => c m (σ j)) := by
    funext j
    rw [← hu_apply j, key j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (Submodule.mem_span_range_iff_exists_fun
      (v := fun m : Fin (r - 1) => fun j : Fin N' => c m (σ j)) ℚ).mpr ⟨a, hveq.symm⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.reduced_ellW_facts -/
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

/-- Casting a `ℚ`-linear combination to `ℂ`. -/
private lemma bwLocal872_rat_cast_mem_span {n : ℕ} {ι : Type*} (v : ι → Fin n → ℚ) (x : Fin n → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range v)) :
    (fun j : Fin n => ((x j : ℚ) : ℂ)) ∈
      Submodule.span ℂ (Set.range fun m : ι => fun j : Fin n => ((v m j : ℚ) : ℂ)) := by
  refine Submodule.span_induction (p := fun x _ =>
      (fun j : Fin n => ((x j : ℚ) : ℂ)) ∈
        Submodule.span ℂ (Set.range fun m : ι => fun j : Fin n => ((v m j : ℚ) : ℂ)))
    ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨m, rfl⟩ := hx
    exact Submodule.subset_span ⟨m, rfl⟩
  · have h0 : (fun j : Fin n => (((0 : Fin n → ℚ) j : ℚ) : ℂ)) = (0 : Fin n → ℂ) := by
      funext j; simp
    rw [h0]
    exact Submodule.zero_mem (Submodule.span ℂ
      (Set.range fun m : ι => fun j : Fin n => ((v m j : ℚ) : ℂ)))
  · intro x y hx hy ihx ihy
    have h : (fun j : Fin n => (((x + y) j : ℚ) : ℂ))
        = (fun j : Fin n => ((x j : ℚ) : ℂ)) + (fun j : Fin n => ((y j : ℚ) : ℂ)) := by
      funext j; simp only [Pi.add_apply, Rat.cast_add]
    rw [h]; exact Submodule.add_mem _ ihx ihy
  · intro a x hx ihx
    have h : (fun j : Fin n => (((a • x) j : ℚ) : ℂ))
        = (a : ℂ) • (fun j : Fin n => ((x j : ℚ) : ℂ)) := by
      funext j; simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
    rw [h]; exact Submodule.smul_mem _ _ ihx

/-- The inclusion `ℂ^{n} → ℂ^{n+1}`, `u ↦ (0, u)`. -/
private def bwLocal872_dConsL (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun u := Fin.cons 0 u
  map_add' x y := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' a x := by funext i; refine Fin.cases ?_ ?_ i <;> simp

/-- The three facts `ze_engine` needs about `L = ellW w ε M` for the restricted family
`w = (e₀, (0, c m ∘ σ))` at level `N'`, when `B` vanishes off `range σ`: the dichotomy
`L ∈ {k - 1, k}` (`k = (if ε then 0 else 1) + ρ`), `1 ≤ L` for `ε = false`, and
`L = k - 1 → B ∘ σ ∈ ℚ-span M`. -/
theorem reduced_ellW_facts {r N' ρ : ℕ} (σ : Fin N' → Fin r) (hσ : Function.Injective σ)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (B : Fin r → ℤ) (hB : B ≠ 0) (hcB : ∀ m, ∑ i, c m i * (B i : ℚ) = 0)
    (hBZ : ∀ k : Fin r, k ∉ Set.range σ → B k = 0)
    (w : Fin (r - 1 + 1) → Fin (N' + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun j : Fin N' => ((c m (σ j) : ℚ) : ℂ)))
    (hρN : ρ ≤ N') (M : Fin ρ → Fin N' → ℤ) (hM : PrimSys M) (ε : Bool)
    (hε : ¬ (ε = true ∧ ρ = 0)) :
    (ellW w ε M = (if ε then 0 else 1) + ρ - 1 ∨ ellW w ε M = (if ε then 0 else 1) + ρ) ∧
    (ε = false → 1 ≤ ellW w ε M) ∧
    (ellW w ε M = (if ε then 0 else 1) + ρ - 1 →
      (fun j => (B (σ j) : ℚ)) ∈ Submodule.span ℚ (Set.range fun k j => (M k j : ℚ))) := by
  classical
  have hB' : (fun j : Fin N' => B (σ j)) ≠ 0 := by
    intro h0
    apply hB
    funext k
    by_cases hk : k ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hk
      simpa using congr_fun h0 j
    · exact hBZ k hk
  have hq_ne : (fun j : Fin N' => (B (σ j) : ℚ)) ≠ 0 := by
    intro h0
    apply hB'
    funext j
    have h1 := congr_fun h0 j
    simp only [Pi.zero_apply] at h1
    exact_mod_cast h1
  have hN'pos : 1 ≤ N' := by
    rcases Nat.eq_zero_or_pos N' with h0 | hpos
    · exfalso
      apply hq_ne
      funext j
      exact Fin.elim0 (Fin.cast h0 j)
    · exact hpos
  have hcBσ : ∀ m : Fin (r - 1), ∑ j : Fin N', c m (σ j) * (B (σ j) : ℚ) = 0 := by
    intro m
    have hG : ∀ i : Fin r, i ∉ Set.range σ → c m i * (B i : ℚ) = 0 := by
      intro i hi; rw [hBZ i hi, Int.cast_zero, mul_zero]
    rw [← zeroDeg_sum_range_eq σ hσ (fun i => c m i * (B i : ℚ)) hG]
    exact hcB m
  have hM_indep : LinearIndependent ℚ (fun j i => (M j i : ℚ)) := hM.1
  by_cases h2 : 2 ≤ N'
  · -- ## general case, `N' ≥ 2`
    let β : Fin N' → ℚ := fun j => (B (σ j) : ℚ)
    have hβ_ne : β ≠ 0 := hq_ne
    let θ : (Fin N' → ℚ) →ₗ[ℚ] ℚ :=
      ∑ j, β j • LinearMap.proj (R := ℚ) (φ := fun _ : Fin N' => ℚ) j
    have hθ : ∀ v : Fin N' → ℚ, θ v = ∑ j, β j * v j := by
      intro v
      simp only [θ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    let K : Submodule ℚ (Fin N' → ℚ) := LinearMap.ker θ
    have hKmem : ∀ v : Fin N' → ℚ, v ∈ K ↔ ∑ j, β j * v j = 0 := by
      intro v
      change v ∈ LinearMap.ker θ ↔ ∑ j, β j * v j = 0
      rw [LinearMap.mem_ker, hθ v]
    have hθtop : LinearMap.range θ = ⊤ := by
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin N', β j ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ_ne (funext fun j => h j)
      rw [Submodule.eq_top_iff']
      intro c₀
      have hsingle : θ (Pi.single j₀ (1 : ℚ)) = β j₀ := by
        rw [hθ]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hmem : (c₀ / β j₀) • θ (Pi.single j₀ (1 : ℚ)) ∈ LinearMap.range θ :=
        Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
      rw [hsingle, smul_eq_mul] at hmem
      have hc₀ : (c₀ / β j₀) * β j₀ = c₀ := div_mul_cancel₀ c₀ hj₀
      rwa [hc₀] at hmem
    have hfinK : Module.finrank ℚ K = N' - 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker θ
      rw [hθtop] at h
      simp only [finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at h
      change Module.finrank ℚ (LinearMap.ker θ) = N' - 1
      omega
    let cb : Module.Basis (Fin (N' - 1)) ℚ K := Module.finBasisOfFinrankEq ℚ K hfinK
    let c' : Fin (N' - 1) → Fin N' → ℚ := fun m => (cb m : Fin N' → ℚ)
    have hc'_indep : LinearIndependent ℚ c' := by
      have h := cb.linearIndependent.map' (Submodule.subtype K) (Submodule.ker_subtype K)
      convert h using 1 <;> first | rfl | (ext m; rfl)
    have hspanK : Submodule.span ℚ (Set.range c') = K := by
      have h := congrArg (Submodule.map (Submodule.subtype K)) cb.span_eq
      rw [Submodule.map_span, Submodule.map_subtype_top] at h
      rw [← h]
      congr 1
      ext x
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨cb m, ⟨m, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
        exact ⟨m, rfl⟩
    have hc'B : ∀ m : Fin (N' - 1), ∑ j : Fin N', c' m j * β j = 0 := by
      intro m
      have hm : c' m ∈ K := (cb m).2
      have h0 : ∑ j, β j * c' m j = 0 := (hKmem (c' m)).mp hm
      rw [← h0]
      exact Finset.sum_congr rfl fun j _ => by ring
    let u : Fin (r - 1) → Fin N' → ℂ := fun m j => ((c m (σ j) : ℚ) : ℂ)
    let u' : Fin (N' - 1) → Fin N' → ℂ := fun m j => ((c' m j : ℚ) : ℂ)
    have hS : Submodule.span ℂ (Set.range u) = Submodule.span ℂ (Set.range u') := by
      refine le_antisymm ?_ ?_
      · apply Submodule.span_le.mpr
        rintro x ⟨m, rfl⟩
        have hm : (fun j : Fin N' => c m (σ j)) ∈ Submodule.span ℚ (Set.range c') := by
          rw [hspanK, hKmem]
          rw [← hcBσ m]
          exact Finset.sum_congr rfl fun j _ => by ring
        exact bwLocal872_rat_cast_mem_span c' (fun j : Fin N' => c m (σ j)) hm
      · apply Submodule.span_le.mpr
        rintro x ⟨m, rfl⟩
        have hm : c' m ∈ Submodule.span ℚ
            (Set.range fun m' : Fin (r - 1) => fun j : Fin N' => c m' (σ j)) :=
          reduced_orth_mem_span σ hσ c hc B hB hcB hBZ (c' m) (by
            rw [← hc'B m]
            exact Finset.sum_congr rfl fun j _ => by ring)
        exact bwLocal872_rat_cast_mem_span (fun m' : Fin (r - 1) => fun j : Fin N' => c m' (σ j)) (c' m) hm
    let w' : Fin (N' - 1 + 1) → Fin (N' + 1) → ℂ :=
      Fin.cons (Pi.single (0 : Fin (N' + 1)) (1 : ℂ))
        (fun m : Fin (N' - 1) => Fin.cons 0 (fun j : Fin N' => ((c' m j : ℚ) : ℂ)))
    have hw0' : w' 0 = Pi.single (0 : Fin (N' + 1)) (1 : ℂ) := Fin.cons_zero _ _
    have hw1' : ∀ m : Fin (N' - 1), w' m.succ =
        Fin.cons 0 (fun j : Fin N' => ((c' m j : ℚ) : ℂ)) := fun m => Fin.cons_succ _ _ _
    have hspan : Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range w') := by
      refine le_antisymm ?_ ?_
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
        · rw [hw0]
          exact Submodule.subset_span ⟨0, hw0'⟩
        · rw [hw1 m]
          change bwLocal872_dConsL N' (u m) ∈ Submodule.span ℂ (Set.range w')
          have hum : u m ∈ Submodule.span ℂ (Set.range u') := by
            rw [← hS]; exact Submodule.subset_span ⟨m, rfl⟩
          have hmem : bwLocal872_dConsL N' (u m) ∈
              Submodule.map (bwLocal872_dConsL N') (Submodule.span ℂ (Set.range u')) := ⟨u m, hum, rfl⟩
          rw [Submodule.map_span] at hmem
          refine Submodule.span_mono ?_ hmem
          rintro y ⟨z, ⟨m', rfl⟩, rfl⟩
          exact ⟨m'.succ, by rw [hw1' m']; rfl⟩
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
        · rw [hw0']
          exact Submodule.subset_span ⟨0, hw0⟩
        · rw [hw1' m]
          change bwLocal872_dConsL N' (u' m) ∈ Submodule.span ℂ (Set.range w)
          have hum : u' m ∈ Submodule.span ℂ (Set.range u) := by
            rw [hS]; exact Submodule.subset_span ⟨m, rfl⟩
          have hmem : bwLocal872_dConsL N' (u' m) ∈
              Submodule.map (bwLocal872_dConsL N') (Submodule.span ℂ (Set.range u)) := ⟨u' m, hum, rfl⟩
          rw [Submodule.map_span] at hmem
          refine Submodule.span_mono ?_ hmem
          rintro y ⟨z, ⟨m', rfl⟩, rfl⟩
          exact ⟨m'.succ, by rw [hw1 m']; rfl⟩
    have hellW : ellW w ε M = ellW w' ε M := by
      unfold ellW
      rw [hspan]
    have hdish : ellW w' ε M = (if ε then 0 else 1) + ρ - 1 ∨
        ellW w' ε M = (if ε then 0 else 1) + ρ := by
      have h := ellW_dichotomy (r := N') (ρ := ρ) h2 hρN c' hc'_indep M hM_indep ε w' hw0' hw1'
      rcases h with h | h
      · left; rw [h]
        rcases ε with _ | _ <;> simp only [Bool.false_eq_true, reduceIte] <;> omega
      · right; rw [h]
        rcases ε with _ | _ <;> simp only [Bool.false_eq_true, reduceIte] <;> omega
    have hdich : ellW w ε M = (if ε then 0 else 1) + ρ - 1 ∨
        ellW w ε M = (if ε then 0 else 1) + ρ := by
      rw [hellW]; exact hdish
    have hpos : ε = false → 1 ≤ ellW w ε M := by
      intro hεf
      rw [hεf]
      have he0W : (Pi.single (0 : Fin (N' + 1)) (1 : ℂ) : Fin (N' + 1) → ℂ) ∈
          Submodule.span ℂ (Set.range w) := Submodule.subset_span ⟨0, hw0⟩
      have he0L : (Pi.single (0 : Fin (N' + 1)) (1 : ℂ) : Fin (N' + 1) → ℂ) ∉
          lieSub N' ρ false M := by
        intro hmem
        have hle : lieSub N' ρ false M ≤
            LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N' + 1) => ℂ) 0) := by
          simp only [lieSub, Bool.false_eq_true, ite_false]
          exact inf_le_left
        have hker := hle hmem
        rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hker
        exact one_ne_zero hker
      unfold ellW
      have hle : (Submodule.span ℂ (Set.range w) ⊓ lieSub N' ρ false M :
            Submodule ℂ (Fin (N' + 1) → ℂ)) ≤ Submodule.span ℂ (Set.range w) := inf_le_left
      have hne : (Submodule.span ℂ (Set.range w) ⊓ lieSub N' ρ false M :
            Submodule ℂ (Fin (N' + 1) → ℂ)) ≠ Submodule.span ℂ (Set.range w) := by
        intro h
        have hmem : (Pi.single (0 : Fin (N' + 1)) (1 : ℂ) : Fin (N' + 1) → ℂ) ∈
            Submodule.span ℂ (Set.range w) ⊓ lieSub N' ρ false M := by rw [h]; exact he0W
        exact he0L (Submodule.mem_inf.mp hmem).2
      have hlt : Module.finrank ℂ (Submodule.span ℂ (Set.range w) ⊓ lieSub N' ρ false M :
            Submodule ℂ (Fin (N' + 1) → ℂ))
          < Module.finrank ℂ (Submodule.span ℂ (Set.range w)) := by
        by_contra h
        rw [not_lt] at h
        exact hne (Submodule.eq_of_le_of_finrank_le hle h)
      omega
    have hgood : ellW w ε M = (if ε then 0 else 1) + ρ - 1 →
        (fun j => (B (σ j) : ℚ)) ∈ Submodule.span ℚ (Set.range fun k j => (M k j : ℚ)) := by
      intro hL
      have hρ1 : 1 ≤ ρ := by
        cases ε with
        | true =>
          by_contra h
          push Not at h
          exact hε ⟨rfl, by omega⟩
        | false =>
          have hp := hpos rfl
          rw [hL] at hp
          simpa using hp
      have hℓ' : ellW w' ε M = (if ε then ρ else ρ + 1) - 1 := by
        rw [← hellW, hL]
        rcases ε with _ | _ <;> simp only [Bool.false_eq_true, reduceIte] <;> omega
      exact ellW_B_mem_span (r := N') (ρ := ρ) h2 hρ1 hρN c' hc'_indep M hM_indep
        (fun j => B (σ j)) hB' hc'B ε w' hw0' hw1' hℓ'
    exact ⟨hdich, hpos, hgood⟩
  · -- ## case `N' = 1`
    have hN'1 : N' = 1 := by omega
    subst hN'1
    have hBσ0 : B (σ 0) ≠ 0 := by
      intro h0
      apply hB
      funext k
      simp only [Pi.zero_apply]
      by_cases hk : k ∈ Set.range σ
      · obtain ⟨j, hj⟩ := hk
        have hj0 : j = 0 := Subsingleton.elim j 0
        rw [hj0] at hj
        rw [← hj, h0]
      · exact hBZ k hk
    have hc0 : ∀ m : Fin (r - 1), c m (σ 0) = 0 := by
      intro m
      have h := hcBσ m
      simp only [Fin.sum_univ_one] at h
      rcases mul_eq_zero.mp h with h1 | h2
      · exact h1
      · exact absurd h2 (by exact_mod_cast hBσ0)
    have hwzero : ∀ m : Fin (r - 1), w m.succ = 0 := by
      intro m
      rw [hw1 m]
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · simp only [Fin.cons_succ, Pi.zero_apply]
        rw [show j = 0 from Subsingleton.elim j 0]
        simp [hc0 m]
    have hspan_w : Submodule.span ℂ (Set.range w)
        = Submodule.span ℂ ({Pi.single (0 : Fin 2) (1 : ℂ)} : Set (Fin 2 → ℂ)) := by
      refine le_antisymm ?_ ?_
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
        · rw [hw0]
          exact Submodule.subset_span (by simp)
        · rw [hwzero m]
          exact Submodule.zero_mem _
      · apply Submodule.span_le.mpr
        rintro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact Submodule.subset_span ⟨0, hw0⟩
    have he0ne : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ≠ 0 := by
      intro h
      have h1 := congr_fun h 0
      simp only [Pi.zero_apply] at h1
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    have hfinW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = 1 := by
      rw [hspan_w, finrank_span_singleton he0ne]
    have he0_iInf : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ∈
        (⨅ j : Fin ρ, LinearMap.ker
          (∑ i : Fin 1, ((M j i : ℂ)) •
            LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i.succ)) := by
      rw [Submodule.mem_iInf]
      intro j
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
      rw [Fin.sum_univ_one]
      simp
    have he0_lieSub : ∀ δ : Bool, (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ∈
        lieSub 1 ρ δ M ↔ δ = true := by
      intro δ
      have hiff : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ∈ lieSub 1 ρ δ M ↔
          (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ∈ (if δ then ⊤ else
            LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) := by
        rw [lieSub]
        constructor
        · intro h; exact (Submodule.mem_inf.mp h).1
        · intro h; exact Submodule.mem_inf.mpr ⟨h, he0_iInf⟩
      rw [hiff]
      have he0ker : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ∉
          LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) := by
        intro h
        rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at h
        exact one_ne_zero h
      cases δ with
      | true => simp
      | false => simp [he0ker]
    have hinf_true : (Submodule.span ℂ (Set.range w) ⊓ lieSub 1 ρ true M :
        Submodule ℂ (Fin 2 → ℂ)) = Submodule.span ℂ (Set.range w) := by
      refine le_antisymm inf_le_left (le_inf le_rfl ?_)
      rw [hspan_w]
      apply Submodule.span_le.mpr
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (he0_lieSub true).mpr rfl
    have hinf_false : (Submodule.span ℂ (Set.range w) ⊓ lieSub 1 ρ false M :
        Submodule ℂ (Fin 2 → ℂ)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨hxW, hxL⟩ := Submodule.mem_inf.mp hx
      rw [hspan_w] at hxW
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxW
      by_cases ha0 : a = 0
      · rw [← ha, ha0, zero_smul]
      · exfalso
        have hmem : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ∈ lieSub 1 ρ false M := by
          have h := Submodule.smul_mem (lieSub 1 ρ false M) a⁻¹ hxL
          rw [← ha] at h
          rw [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h
          exact h
        exact Bool.false_ne_true ((he0_lieSub false).mp hmem)
    have hellW_true : ellW w true M = 0 := by
      unfold ellW
      rw [hinf_true, hfinW]
    have hellW_false : ellW w false M = 1 := by
      unfold ellW
      rw [hinf_false, hfinW]
      simp
    have hρ01 : ρ = 0 ∨ ρ = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rcases hρ01 with rfl | rfl
      · cases ε with
        | true => exact absurd ⟨rfl, rfl⟩ hε
        | false => right; simp [hellW_false]
      · cases ε with
        | true => left; simp [hellW_true]
        | false => left; simp [hellW_false]
    · intro hεf
      rw [hεf, hellW_false]
    · intro hL
      have hρ1 : ρ = 1 := by
        rcases hρ01 with h | h
        · subst h
          cases ε with
          | true => exact absurd ⟨rfl, rfl⟩ hε
          | false =>
            rw [hellW_false] at hL
            simp only [Bool.false_eq_true, reduceIte] at hL
            omega
        · exact h
      subst hρ1
      have hM0 : (M 0 0 : ℚ) ≠ 0 := by
        intro h0
        refine hM.1.ne_zero (0 : Fin 1) (funext fun i => ?_)
        simp only [Pi.zero_apply]
        rw [show i = 0 from Subsingleton.elim i 0]
        simpa using h0
      have htop : Submodule.span ℚ (Set.range fun k : Fin 1 => fun j : Fin 1 => (M k j : ℚ))
          = ⊤ := by
        have hrange : (Set.range fun k : Fin 1 => fun j : Fin 1 => (M k j : ℚ))
            = {(fun j : Fin 1 => (M 0 j : ℚ))} := by
          ext v
          constructor
          · rintro ⟨k, rfl⟩
            rw [show k = 0 from Subsingleton.elim k 0]
            exact Set.mem_singleton _
          · intro hv
            exact ⟨0, (Set.mem_singleton_iff.mp hv).symm⟩
        rw [hrange, Submodule.eq_top_iff']
        intro v
        rw [Submodule.mem_span_singleton]
        refine ⟨v 0 / ((M 0 0 : ℤ) : ℚ), ?_⟩
        funext j
        rw [show j = 0 from Subsingleton.elim j 0]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact div_mul_cancel₀ (v 0) hM0
      rw [htop]
      exact Submodule.mem_top

end Work.BW

end
