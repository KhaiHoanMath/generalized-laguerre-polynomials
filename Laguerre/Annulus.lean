import Laguerre.RealRoots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A strict annulus for the complex roots

We give a scalar version of the tridiagonal argument from Section 2.1. Write
`α = z²` and divide the `k`-th polynomial value by `z^k`. Taking the imaginary
part of the recurrence after multiplication by the conjugate of the preceding
term gives a telescoping identity. At a root it expresses `‖α‖` as a weighted
average of `s,s+1,…,s+n-1` with nonnegative weights.
-/

namespace Laguerre

open Complex Polynomial Finset
open scoped ComplexConjugate

private noncomputable def u (s : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  (H k (s:ℂ)).eval (z^2) / z^k

@[simp] private theorem u_zero (s : ℝ) (z : ℂ) : u s z 0 = 1 := by simp [u]

private theorem u_one (s : ℝ) {z : ℂ} (hz : z ≠ 0) : u s z 1 = z+s/z := by
  simp [u]
  field_simp

private theorem u_recurrence (s : ℝ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    u s z (k+2) = (z + ((s+(k+1:ℕ):ℝ):ℂ)/z) * u s z (k+1) -
      (k+1 : ℂ) * u s z k := by
  simp only [u, recurrence_H, eval_sub, eval_mul, eval_add, eval_C, eval_X]
  push_cast
  rw [pow_succ z (k+1), pow_succ z k]
  field_simp

private theorem imaginary_recurrence (a b z : ℂ) (v w : ℝ) (hz : z ≠ 0) :
    normSq z * (((z+(v:ℂ)/z)*b - (w:ℂ)*a) * conj b).im =
      z.im * (normSq z-v) * normSq b + w * normSq z * (b*conj a).im := by
  have hr := normSq_eq_zero.not.mpr hz
  simp only [sub_mul, mul_assoc, mul_conj, sub_im, mul_im, ofReal_im, ofReal_re,
    add_re, add_im, div_im, zero_mul, zero_div, mul_zero, add_zero, zero_add,
    conj_re, conj_im]
  field_simp
  ring

private theorem telescoping (s : ℝ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    normSq z * (u s z (k+1) * conj (u s z k)).im = z.im * k.factorial *
      ∑ j ∈ range (k+1), (normSq z - (s+j)) * normSq (u s z j) / j.factorial := by
  induction k with
  | zero =>
    have h := imaginary_recurrence 0 1 z s 0 hz
    simpa [u_one s hz] using h
  | succ k ih =>
    rw [u_recurrence s hz k]
    have hc : (k+1 : ℂ) = ((k+1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hc, imaginary_recurrence _ _ _ _ _ hz, mul_assoc (↑(k+1) : ℝ) (normSq z), ih, sum_range_succ _ (k+1)]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The exact weighted-average identity, at a root `z²` with `Im z ≠ 0`. -/
theorem weighted_annulus_identity (n : ℕ) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (h : (H n (s:ℂ)).IsRoot (z^2)) :
    ∑ j ∈ range n, (normSq z - (s+j)) *
      normSq ((H j (s:ℂ)).eval (z^2) / z^j) / j.factorial = 0 := by
  cases n with
  | zero => simp [IsRoot.def] at h
  | succ k =>
    have hz' : z ≠ 0 := fun he => hz (by simp [he])
    have he := telescoping s hz' k
    have hu : u s z (k+1) = 0 := by simp [u, h.eq_zero]
    rw [hu, zero_mul, zero_im, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hz (by positivity))

private theorem annulus_of_square_root (n : ℕ) (hn : 2 ≤ n) (s : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) (h : (H n (s:ℂ)).IsRoot (z^2)) :
    s < normSq z ∧ normSq z < s+n-1 := by
  let W (j : ℕ) : ℝ := (normSq z - (s+j)) * normSq (u s z j) / j.factorial
  have he : ∑ j ∈ range n, W j = 0 := weighted_annulus_identity n s hz h
  constructor
  · by_contra! hle
    have hw (j : ℕ) (_ : j ∈ range n) : W j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
          (normSq_nonneg _)) (by positivity)
    have hterm := (sum_eq_zero_iff_of_nonpos hw).mp he
    have hu (j : ℕ) (hj : 0 < j) (hjn : j < n) : u s z j = 0 := by
      have hv := hterm j (mem_range.mpr hjn)
      change (_ * normSq (u s z j)) / (j.factorial : ℝ) = 0 at hv
      have hj' : (0:ℝ) < j := by exact_mod_cast hj
      have hw' : normSq z - (s+j) ≠ 0 := by linarith
      exact normSq_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right
        (by positivity))).resolve_left hw')
    have h₁ := hu 1 (by omega) (by omega)
    have h₂ : u s z 2 = 0 := by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · simp [u, h.eq_zero]
      · exact hu 2 (by omega) hlt
    have hz' : z ≠ 0 := fun he => hz (by simp [he])
    have hr := u_recurrence s hz' 0
    simp [h₁, h₂] at hr
  · by_contra! hge
    apply ne_of_gt _ he
    apply sum_pos'
    · intro j hj
      have hjn := mem_range.mp hj
      have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast (by omega : j+1 ≤ n)
      exact div_nonneg (mul_nonneg (by linarith : 0 ≤ normSq z - (s+j)) (normSq_nonneg _))
        (by positivity)
    · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨0, mem_range.mpr (by omega), by simp [W]; linarith⟩

/-- The strict annular estimate also holds for an arbitrary real parameter when
`α` does not belong to the nonnegative real axis (Appendix A). -/
theorem annulus_off_nonnegative_axis (n : ℕ) (hn : 2 ≤ n) (s : ℝ) {α : ℂ}
    (hoff : ∀ t : ℝ, 0 ≤ t → α ≠ t) (h : (H n (s:ℂ)).IsRoot α) :
    s < ‖α‖ ∧ ‖α‖ < s+n-1 := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α (n := 2) (by decide)
  have hz : z.im ≠ 0 := by
    intro hi
    have hr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    apply hoff (z.re^2) (sq_nonneg _)
    rw [Complex.ofReal_pow, ← hr]
  rw [norm_pow, ← normSq_eq_norm_sq]
  exact annulus_of_square_root n hn s hz h

/-- Lemma 2.1. Every root has modulus strictly between `s` and `s+n-1`. -/
theorem root_annulus (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 0 < s) {α : ℂ}
    (h : (H n (s:ℂ)).IsRoot α) : s < ‖α‖ ∧ ‖α‖ < s+n-1 := by
  apply annulus_off_nonnegative_axis n hn s _ h
  rintro t ht rfl
  have hmap := Polynomial.eval_map_apply (p := H n s) Complex.ofRealHom t
  rw [map_H] at hmap
  change (H n (s:ℂ)).eval (t:ℂ) = Complex.ofReal ((H n s).eval t) at hmap
  exact (Complex.ofReal_ne_zero.mpr (eval_H_pos_of_nonneg n hs ht).ne')
    (hmap.symm.trans h.eq_zero)

end Laguerre
