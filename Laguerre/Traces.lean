import Laguerre.Annulus
import Laguerre.Fibers
import Mathlib.Algebra.Polynomial.FieldDivision
import Laguerre.Weights
import Laguerre.TraceProjection
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The centered tridiagonal representation

For a fixed degree `n`, the polynomials of the leading principal submatrices
are `H k (s+n-k)`. Their consecutive evaluations give a direct proof of the
real-part strip without assumptions on the location of their imaginary parts.
-/

namespace Laguerre
open Finset Polynomial Complex
open scoped ComplexConjugate

section Algebra

variable {R : Type*} [CommRing R]

/-- The parameter-shift recurrence coming from `(s)_{k+1} = s(s+1)_k`. -/
theorem H_step_parameter (n : ℕ) (s : R) :
    H (n+1) s = X * H n s + C s * H n (s+1) := by
  ext j
  rw [coeff_add, coeff_C_mul]
  cases j with
  | zero => simp [rising_succ_left]
  | succ j =>
    rw [coeff_X_mul, coeff_H, coeff_H, coeff_H, Nat.succ_sub_succ_eq_sub,
      Nat.choose_succ_succ, Nat.cast_add]
    by_cases h : j < n
    · have hsub : n-j = n-(j+1)+1 := by omega
      rw [hsub, rising_succ_left]
      ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < j+1)]

/-- Incrementing the parameter adds the Appell derivative at that parameter. -/
theorem H_add_one_param (n : ℕ) (s : R) :
    H (n+1) (s+1) = H (n+1) s + C (n+1 : R) * H n (s+1) := by
  ext j
  rw [coeff_add, coeff_C_mul, coeff_H, coeff_H, coeff_H]
  by_cases h : j ≤ n
  · have hdiff : n+1-j = (n-j)+1 := by omega
    have hbin := congrArg (fun i : ℕ => (i : R)) (Nat.choose_mul_succ_eq n j)
    rw [hdiff] at hbin
    push_cast at hbin
    rw [hdiff, rising_succ, rising_succ_left]
    linear_combination -(rising (s+1) (n-j)) * hbin
  · rcases eq_or_lt_of_le (by omega : n+1 ≤ j) with rfl | hlt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- The recurrence for the leading principal minors of the tridiagonal matrix
in the proof of Proposition 2.2. -/
theorem principal_recurrence (k : ℕ) (t : R) :
    H (k+2) t = (X + C (t-(k+1))) * H (k+1) (t+1) +
      C ((k+1)*(t+1)) * H k (t+2) := by
  have h₁ := H_step_parameter (k+1) t
  have h₂ := H_add_one_param k t
  have h₃ := H_step_parameter k (t+1)
  rw [show t+1+1=t+2 by ring] at h₃
  simp only [map_sub, map_mul]
  linear_combination h₁ - X*h₂ + C (k+1 : R) * h₃

end Algebra

private noncomputable def p (A : ℝ) (x : ℂ) (k : ℕ) : ℂ :=
  (H k ((A-k : ℝ):ℂ)).eval x

@[simp] private theorem p_zero (A : ℝ) (x : ℂ) : p A x 0 = 1 := by simp [p]

private theorem p_one (A : ℝ) (x : ℂ) : p A x 1 = x + (A-1 : ℝ) := by simp [p]

private theorem p_recurrence (A : ℝ) (x : ℂ) (k : ℕ) :
    p A x (k+2) = (x + (A-1-2*(k+1) : ℝ)) * p A x (k+1) +
      (((k+1)*(A-(k+1)):ℝ):ℂ) * p A x k := by
  have h := congrArg (fun P : ℂ[X] => P.eval x)
    (principal_recurrence k (A-((k:ℂ)+2)))
  simp only [eval_add, eval_mul, eval_X, eval_C] at h
  unfold p
  push_cast
  ring_nf at h ⊢
  exact h

private noncomputable def flux (A : ℝ) (x : ℂ) (k : ℕ) : ℝ :=
  (p A x (k+1)*conj (p A x k)).re

private theorem flux_zero (A : ℝ) (x : ℂ) : flux A x 0 = x.re + A - 1 := by
  simp [flux, p_one]; ring

private theorem flux_recurrence (A : ℝ) (x : ℂ) (k : ℕ) :
    flux A x (k+1) = (x.re + A - 1 - 2*(k+1)) * normSq (p A x (k+1)) +
      (k+1)*(A-(k+1)) * flux A x k := by
  unfold flux
  rw [p_recurrence]
  simp only [add_mul, mul_assoc, mul_conj, add_re, mul_re, ofReal_re, ofReal_im, conj_re,
    conj_im, zero_mul, mul_zero, sub_zero]
  ring

/-- The `d=1` case of Proposition 2.2. The centered real part of each root
is strictly between `1-n` and `n-1`, uniformly in the positive parameter. -/
theorem centered_root_strip (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 0 < s) {x : ℂ}
    (h : (H n (s:ℂ)).IsRoot x) : |x.re+s| < n-1 := by
  let A : ℝ := s+n
  have hp : p A x n = 0 := by simpa [p, A] using h.eq_zero
  have ht : flux A x (n-1) = 0 := by
    simp [flux, show n-1+1=n by omega, hp]
  have hc (k : ℕ) (hk : k < n) : 0 < (k+1 : ℝ)*(A-(k+1)) := by
    have : (k:ℝ)+1 ≤ n := by exact_mod_cast (by omega : k+1 ≤ n)
    exact mul_pos (by positivity) (by dsimp [A]; linarith)
  rw [abs_lt]
  constructor
  · by_contra! hle
    have hbase : ∀ k < n, flux A x k ≤ 0 := by
      intro k
      induction k with
      | zero => intro _; rw [flux_zero]; dsimp [A]; linarith
      | succ k ih =>
        intro hk
        rw [flux_recurrence]
        apply add_nonpos
        · apply mul_nonpos_of_nonpos_of_nonneg _ (normSq_nonneg _)
          dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k]
        · exact mul_nonpos_of_nonneg_of_nonpos (hc k (by omega)).le (ih (by omega))
    have hflat (k : ℕ) (hk : k ≤ n-1) : flux A x k = 0 := by
      refine Nat.decreasingInduction (motive := fun j _ => flux A x j = 0) ?_ ht hk
      intro j hj hnext
      have hj₁ : x.re+A-1-2*(j+1) < 0 := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [flux_recurrence] at hnext
      have hfirst := mul_nonpos_of_nonpos_of_nonneg hj₁.le (normSq_nonneg (p A x (j+1)))
      have hl : 0 ≤ ((j:ℝ)+1)*(A-(j+1))*flux A x j := by linarith
      exact le_antisymm (hbase j (by omega)) ((mul_nonneg_iff_of_pos_left (hc j (by omega))).mp hl)
    have hzero (j : ℕ) (hj : j+1<n) : p A x (j+1) = 0 := by
      have hf := flux_recurrence A x j
      rw [hflat j (by omega), hflat (j+1) (by omega), mul_zero, add_zero] at hf
      have hj₁ : x.re+A-1-2*(j+1) < 0 := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) j]
      exact normSq_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hj₁.ne)
    have h₁ := hzero 0 (by omega)
    have h₂ : p A x 2 = 0 := by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact hp
      · exact hzero 1 hlt
    have hr := p_recurrence A x 0
    simp [h₁, h₂] at hr
    have ha : 1 < A := by
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      dsimp [A]
      linarith
    have hA : A - 1 = 0 := by exact_mod_cast hr.symm
    exact (sub_ne_zero.mpr ha.ne') hA
  · by_contra! hge
    have hpos : ∀ k < n, 0 < flux A x k := by
      intro k
      induction k with
      | zero =>
        intro _; rw [flux_zero]; dsimp [A]
        have : (2:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      | succ k ih =>
        intro hk
        rw [flux_recurrence]
        apply add_pos_of_nonneg_of_pos _ ((mul_pos (hc k (by omega)) (ih (by omega))))
        have hkn : (k:ℝ)+2 ≤ n := by exact_mod_cast (by omega : k+2 ≤ n)
        exact mul_nonneg (by dsimp [A]; linarith) (normSq_nonneg _)
    exact (hpos (n-1) (by omega)).ne' ht

/-- Combining the annulus with the one-root strip gives a squared radius bound. -/
theorem centered_radius_sq_lt (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 0 < s) {x : ℂ}
    (h : (H n (s:ℂ)).IsRoot x) : ‖x+s‖^2 < (n-1:ℝ)^2+4*s*(n-1) := by
  have hstrip := (abs_lt.mp (centered_root_strip n hn s hs h)).2
  have hr := (root_annulus n hn s hs h).2
  have hsq := mul_self_lt_mul_self (norm_nonneg x) hr
  rw [← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_ofReal,
    conj_ofReal, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  nlinarith [mul_lt_mul_of_pos_left hstrip hs]

/-- The centered root radius stated in Proposition 2.2. -/
theorem centered_radius_le (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 0 < s) {x : ℂ}
    (h : (H n (s:ℂ)).IsRoot x) : ‖x+s‖ ≤ n-1 + 2*Real.sqrt ((n-1)*(s+n-1)) := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ (n:ℝ)-1 := by linarith
  have hb : 0 ≤ s+(n:ℝ)-1 := by linarith
  have hc := Real.sq_sqrt (mul_nonneg ha hb)
  have hsq := centered_radius_sq_lt n hn s hs h
  have ha' := mul_nonneg ha (Real.sqrt_nonneg ((n-1)*(s+n-1)))
  nlinarith [sq_nonneg ((n:ℝ)-1), Real.sqrt_nonneg ((n-1)*(s+n-1)), norm_nonneg (x+(s:ℂ)),
    sq_nonneg (‖x+(s:ℂ)‖ - (n-1+2*Real.sqrt ((n-1)*(s+n-1))))]

private noncomputable def coupling (A : ℝ) (k : ℕ) : ℝ := Real.sqrt (k*(A-k))

private noncomputable def scale (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => scale A k * coupling A (k+1)

private theorem coupling_pos (A : ℝ) (k : ℕ) (hk : 0 < k) (hA : k < A) :
    0 < coupling A k := Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hk) (by linarith))

private theorem scale_pos (A : ℝ) (k : ℕ) (hA : k < A) : 0 < scale A k := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    apply mul_pos (ih (by push_cast at hA; linarith)) (coupling_pos A _ (by omega) hA)

/-- A coordinate of the eigenvector obtained from the leading principal minors. -/
private noncomputable def v (A : ℝ) (x : ℂ) (k : ℕ) : ℂ := p A x k / scale A k

@[simp] private theorem v_zero (A : ℝ) (x : ℂ) : v A x 0 = 1 := by simp [v, scale]

private theorem v_action (A : ℝ) (x : ℂ) (k : ℕ) (hA : (k:ℝ)+1 < A) :
    (x + (A-1-2*k : ℝ)) * v A x k =
      (coupling A (k+1):ℂ) * v A x (k+1) - (coupling A k:ℂ) * v A x (k-1) := by
  cases k with
  | zero =>
    have hc : coupling A 1 ≠ 0 := (coupling_pos A 1 (by decide) (by simpa using hA)).ne'
    have hcc := Complex.ofReal_ne_zero.mpr hc
    simp only [v, scale, p_zero, p_one, Nat.cast_zero, Nat.zero_add, Nat.zero_sub, one_mul,
      mul_zero, sub_zero, Complex.ofReal_one, div_one, mul_one]
    have hcz : coupling A 0 = 0 := by simp [coupling]
    rw [hcz]; simp only [Complex.ofReal_zero, sub_zero]
    field_simp [hcc]
  | succ k =>
    have hc₁ := (coupling_pos A (k+1) (by omega) (by push_cast at hA ⊢; linarith)).ne'
    have hc₂ := (coupling_pos A (k+2) (by omega) (by push_cast at hA ⊢; linarith)).ne'
    have hsc := (scale_pos A k (by push_cast at hA; linarith)).ne'
    have hc₁' := Complex.ofReal_ne_zero.mpr hc₁
    have hc₂' := Complex.ofReal_ne_zero.mpr hc₂
    have hsc' := Complex.ofReal_ne_zero.mpr hsc
    have hsq : (coupling A (k+1):ℂ)^2 = (((k+1)*(A-(k+1)):ℝ):ℂ) := by
      norm_cast
      unfold coupling
      rw [Real.sq_sqrt (by push_cast at hA ⊢; exact mul_nonneg (by positivity) (by linarith))]
    simp only [v, scale, Nat.succ_sub_one, Complex.ofReal_mul, p_recurrence]
    field_simp [hc₁', hc₂', hsc']
    push_cast at hsq ⊢
    linear_combination (p A x k) * hsq

/-- The upper off-diagonal of the centered matrix. -/
noncomputable def superdiagonal (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j.val = i.val+1 then (coupling (s+n) j.val : ℂ) else 0

/-- The centered tridiagonal matrix, written as a real diagonal and a skew-Hermitian part. -/
noncomputable def centeredMatrix (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => ((2*i.val+1-n:ℝ):ℂ)) +
    (superdiagonal n s - (superdiagonal n s).conjTranspose)

/-- The normalized eigenvector of a root. -/
noncomputable def rootVector (n : ℕ) (s : ℝ) (x : ℂ) (i : Fin n) : ℂ := v (s+n) x i.val

private theorem superdiagonal_action (n : ℕ) (s : ℝ) (x : ℂ)
    (h : (H n (s:ℂ)).IsRoot x) (i : Fin n) :
    (superdiagonal n s).mulVec (rootVector n s x) i =
      coupling (s+n) (i.val+1) * v (s+n) x (i.val+1) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val+1 < n
  · let j : Fin n := ⟨i.val+1, hi⟩
    rw [Finset.sum_eq_single j]
    · simp [superdiagonal, rootVector, j]
    · intro l _ hlj
      have hne : l.val ≠ i.val+1 := fun he => hlj (Fin.ext he)
      simp [superdiagonal, hne]
    · simp
  · have he : i.val+1 = n := by have := i.isLt; omega
    have hvn : v (s+n) x n = 0 := by simp [v, p, h.eq_zero]
    rw [he, hvn, mul_zero]
    apply Finset.sum_eq_zero
    intro l _
    have hne : l.val ≠ i.val+1 := by have := l.isLt; omega
    simp [superdiagonal, hne]

private theorem subdiagonal_action (n : ℕ) (s : ℝ) (x : ℂ) (i : Fin n) :
    (superdiagonal n s).conjTranspose.mulVec (rootVector n s x) i =
      coupling (s+n) i.val * v (s+n) x (i.val-1) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val = 0
  · simp [Matrix.conjTranspose_apply, superdiagonal, hi, coupling]
  · let j : Fin n := ⟨i.val-1, by have := i.isLt; omega⟩
    rw [Finset.sum_eq_single j]
    · have hji : i.val = j.val+1 := by dsimp [j]; omega
      rw [Matrix.conjTranspose_apply]
      simp only [superdiagonal, if_pos hji, Complex.star_def, Complex.conj_ofReal]
      rfl
    · intro l _ hlj
      have hne : i.val ≠ l.val+1 := fun he => hlj (Fin.ext (by dsimp [j]; omega))
      simp [Matrix.conjTranspose_apply, superdiagonal, hne]
    · simp

/-- The root gives an eigenvalue of the explicit tridiagonal matrix, shifted by `s`. -/
theorem centeredMatrix_mulVec (n : ℕ) (s : ℝ) (hs : 0 < s) {x : ℂ}
    (h : (H n (s:ℂ)).IsRoot x) :
    (centeredMatrix n s).mulVec (rootVector n s x) = (x+s) • rootVector n s x := by
  ext i
  simp only [centeredMatrix, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [superdiagonal_action n s x h, subdiagonal_action]
  have hin : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have hr := v_action (s+n) x i.val (by linarith)
  push_cast at hr ⊢
  dsimp [rootVector]
  linear_combination -hr

private theorem rootVector_last_ne_zero (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 0 < s) {x : ℂ}
    (h : (H n (s:ℂ)).IsRoot x) : rootVector n s x ⟨n-1, by omega⟩ ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change p (s+(k+1:ℕ)) x k / (scale (s+(k+1:ℕ)) k : ℂ) ≠ 0
  apply div_ne_zero
  · have hparam : s+(k+1:ℕ)-k = s+1 := by push_cast; ring
    rw [p, hparam, Complex.ofReal_add, Complex.ofReal_one]
    intro hzero
    have hx : x ≠ 0 := by
      intro h0
      have hr := (root_annulus _ hn s hs h).1
      rw [h0, norm_zero] at hr
      linarith
    have hprev := congrArg (fun P : ℂ[X] => P.eval x) (H_step_parameter k (s:ℂ))
    simp only [eval_add, eval_mul, eval_X, eval_C, hzero, mul_zero, add_zero, h.eq_zero] at hprev
    exact no_common_nonzero_root k _ hx ⟨(mul_eq_zero.mp hprev.symm).resolve_left hx,h⟩
  · apply Complex.ofReal_ne_zero.mpr
    exact (scale_pos _ k (by push_cast; linarith)).ne'

/-- Proposition 2.2. The real part of the centered sum of any `d` distinct
roots lies strictly between `-d(n-d)` and `d(n-d)`. -/
theorem centered_partial_trace {n d : ℕ} (hd : 0 < d) (hdn : d < n) (s : ℝ) (hs : 0 < s)
    (x : Fin d → ℂ) (hx : Function.Injective x) (hroots : ∀ j, (H n (s:ℂ)).IsRoot (x j)) :
    |(∑ j, (x j+s)).re| < (d:ℝ)*(n-d) := by
  let A := centeredMatrix n s
  let V : Matrix (Fin n) (Fin d) ℂ := fun i j => rootVector n s (x j) i
  let D (i : Fin n) := 2*(i.val:ℝ)+1-n
  let mu (j : Fin d) : ℂ := x j + s
  let i₀ : Fin n := ⟨0,by omega⟩
  let j₀ : Fin d := ⟨0,hd⟩
  have hvec (j : Fin d) : A.mulVec (V.col j) = mu j • V.col j :=
    centeredMatrix_mulVec n s hs (hroots j)
  have hfirst (j : Fin d) : V i₀ j = 1 := by simp [V, rootVector, i₀]
  have heigen (j : Fin d) : Module.End.HasEigenvector A.mulVecLin (mu j) (V.col j) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr (hvec j), ?_⟩
    intro hz
    have hi := congrFun hz i₀
    change V i₀ j = 0 at hi
    rw [hfirst j] at hi
    exact one_ne_zero hi
  have hmu : Function.Injective mu := fun _ _ eq => hx (add_right_cancel eq)
  have hinj : Function.Injective V.mulVec := Matrix.mulVec_injective_iff.mpr
    (Module.End.eigenvectors_linearIndependent' A.mulVecLin mu hmu V.col heigen)
  have hmat : A*V = V*Matrix.diagonal mu := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (A.mulVec (V.col j)) i = _
    rw [hvec]; simp [mul_comm]
  obtain ⟨w, hnonneg, hle, hsum, hpos, htrace⟩ :=
    projection_trace_weights V (superdiagonal n s) D mu hinj hmat
  change |(∑ j,mu j).re| < _
  rw [htrace]
  apply strict_trace_weight_bound hd hdn w hnonneg hle hsum
  · exact hpos i₀ ⟨j₀, by rw [hfirst j₀]; exact one_ne_zero⟩
  · exact hpos _ ⟨j₀, rootVector_last_ne_zero n (by omega) s hs (hroots j₀)⟩

/-- Positive-parameter members have no repeated complex roots. -/
theorem nodup_roots_H (n : ℕ) (s : ℝ) (hs : 0 < s) : (H n (s:ℂ)).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  rw [count_roots]
  by_contra! hm
  obtain ⟨hx,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot (monic_H n (s:ℂ)).ne_zero).mp hm
  have hz : x ≠ 0 := by
    rintro rfl
    have H₀ := hx.eq_zero
    rw [eval_zero_H] at H₀
    have hcast := map_rising Complex.ofRealHom s n
    change ((rising s n:ℝ):ℂ) = rising (s:ℂ) n at hcast
    exact (Complex.ofReal_ne_zero.mpr (rising_pos hs n).ne') (hcast.trans H₀)
  exact derivative_ne_zero_at_nonzero_root n _ hz hx hd.eq_zero

/-- Enumerate the roots of a monic factor without repetition, with their trace. -/
theorem factor_root_enumeration (n : ℕ) (s : ℝ) (hs : 0<s) {g : ℂ[X]} (hg : g.Monic)
    (hdiv : g ∣ H n (s:ℂ)) : ∃ x : Fin g.natDegree → ℂ, Function.Injective x ∧
      (∀ j, (H n (s:ℂ)).IsRoot (x j)) ∧ (∑ j, x j) = -g.nextCoeff := by
  classical
  have hle := roots.le_of_dvd (monic_H n (s:ℂ)).ne_zero hdiv
  let T : Finset ℂ := ⟨g.roots, Multiset.nodup_of_le hle (nodup_roots_H n s hs)⟩
  have hsplit := IsAlgClosed.splits g
  have hcard : T.card = g.natDegree := hsplit.natDegree_eq_card_roots.symm
  let e := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (e j).val, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro j
    have hm : (e j).val ∈ g.roots := (e j).prop
    exact (mem_roots (monic_H n (s:ℂ)).ne_zero).mp (Multiset.mem_of_le hle hm)
  · rw [e.sum_comp fun i => i.val]
    change (∑ i : T, id (i.val)) = _
    rw [sum_coe_sort T id, ← Finset.sum_val]
    change g.roots.sum = -g.nextCoeff
    rw [hsplit.nextCoeff_eq_neg_sum_roots_of_monic hg, neg_neg]

/-- The centered trace strip for a monic rational factor at a positive rational parameter. -/
theorem centered_factor_trace_rat (n : ℕ) (s : ℚ) (hs : 0 < s) {g : ℚ[X]} (hg : g.Monic)
    (hdiv : g ∣ H n s) (hd : 0 < g.natDegree) (hdn : g.natDegree < n) :
    |-g.nextCoeff + (g.natDegree:ℚ)*s| < (g.natDegree:ℚ)*(n-g.natDegree) := by
  let f := g.map (algebraMap ℚ ℂ)
  have hdeg : f.natDegree = g.natDegree := hg.natDegree_map _
  have hfdiv : f ∣ H n ((s:ℝ):ℂ) := by
    simpa [f, map_H] using map_dvd (algebraMap ℚ ℂ) hdiv
  obtain ⟨x,hx,hroot,hsum⟩ := factor_root_enumeration n (s:ℝ) (by exact_mod_cast hs) (hg.map _) hfdiv
  have hb := centered_partial_trace (hdeg ▸ hd) (hdeg ▸ hdn) (s:ℝ) (by exact_mod_cast hs) x hx hroot
  rw [Finset.sum_add_distrib,hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show f.nextCoeff = (g.nextCoeff : ℂ) from nextCoeff_map_of_monic _ hg,hdeg] at hb
  push_cast at hb
  exact_mod_cast hb

end Laguerre
