import Laguerre.OneSlope

/-!
# Addition of the endpoints of a Newton polygon edge

At a fixed radius each extremal coefficient of a product has just one term
of maximal weighted absolute value. This proves the addition law for either
endpoint of a face, including a face consisting of a single vertex.
-/

namespace Laguerre.Newton

open Polynomial Finset

variable {R : Type*} [CommRing R] {v : AbsoluteValue R ℝ} {c : ℝ}

/-- The size of a coefficient on the circle of radius `c`. -/
noncomputable def weight (v : AbsoluteValue R ℝ) (c : ℝ) (f : R[X]) (i : ℕ) : ℝ :=
  v (f.coeff i) * c^i

/-- The left or right endpoint of the indices attaining the weighted Gauss
norm. Set `right = true` for the right endpoint. -/
structure Endpoint (v : AbsoluteValue R ℝ) (c : ℝ) (right : Bool) (f : R[X]) (i : ℕ) : Prop where
  attains : weight v c f i = f.gaussNorm v c
  strict : ∀ k, (if right then i < k else k < i) → weight v c f k < f.gaussNorm v c

theorem Endpoint.unique {f : R[X]} {right : Bool} {i j : ℕ}
    (hi : Endpoint v c right f i) (hj : Endpoint v c right f j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · cases right
    · have := hj.strict i (by simpa); linarith [hi.attains]
    · have := hi.strict j (by simpa); linarith [hj.attains]
  · exact h
  · cases right
    · have := hi.strict j (by simpa); linarith [hj.attains]
    · have := hj.strict i (by simpa); linarith [hi.attains]

private theorem gauss_pos {f : R[X]} (hc : 0 < c) (hf : f ≠ 0) : 0 < f.gaussNorm v c :=
  lt_of_le_of_ne (f.gaussNorm_nonneg v hc.le)
    (Ne.symm ((f.gaussNorm_eq_zero_iff v (fun _ h => v.eq_zero.mp h) hc).not.mpr hf))

theorem Endpoint.mem_support {f : R[X]} {right : Bool} {i : ℕ} (hc : 0 < c)
    (hf : f ≠ 0) (hi : Endpoint v c right f i) : i ∈ f.support := by
  apply mem_support_iff.mpr
  intro h
  have e := hi.attains
  simp [weight, h] at e
  linarith [gauss_pos (v := v) hc hf]

theorem Endpoint.le_natDegree {f : R[X]} {right : Bool} {i : ℕ} (hc : 0 < c)
    (hf : f ≠ 0) (hi : Endpoint v c right f i) : i ≤ f.natDegree :=
  le_natDegree_of_mem_supp _ (hi.mem_support hc hf)

/-- Both extremal indices exist for every nonzero polynomial. -/
theorem exists_endpoint (v : AbsoluteValue R ℝ) {c : ℝ} (hc : 0 < c)
    (right : Bool) (f : R[X]) (hf : f ≠ 0) : ∃ i, Endpoint v c right f i := by
  classical
  cases right with
  | false =>
    obtain ⟨i, hi, h⟩ := f.exists_min_eq_gaussNorm v hc.le
    exact ⟨i, hi.symm, h⟩
  | true =>
    let S := f.support.filter (fun i => weight v c f i = f.gaussNorm v c)
    have hmem (i) (hi : weight v c f i = f.gaussNorm v c) : i ∈ S := by
      refine mem_filter.mpr ⟨mem_support_iff.mpr ?_, hi⟩
      intro h
      simp [weight, h] at hi
      linarith [gauss_pos (v := v) hc hf]
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v c
    have hS : S.Nonempty := ⟨i, hmem i hi.symm⟩
    refine ⟨S.max' hS, (mem_filter.mp (S.max'_mem hS)).2, ?_⟩
    intro j hj
    apply lt_of_le_of_ne (f.le_gaussNorm v hc.le j)
    intro he
    exact (not_lt_of_ge (S.le_max' j (hmem j he))) hj

private theorem weight_product (f g : R[X]) {k i : ℕ} (hik : i ≤ k) :
    v (f.coeff i * g.coeff (k-i)) * c^k = weight v c f i * weight v c g (k-i) := by
  simp only [weight, map_mul]
  have h : c^k = c^i * c^(k-i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [h]
  ring

private theorem summand_strict (f g : R[X]) (hc : 0 < c) (hf : f ≠ 0) (hg : g ≠ 0)
    (i j : ℕ) (h : weight v c f i < f.gaussNorm v c ∨ weight v c g j < g.gaussNorm v c) :
    weight v c f i * weight v c g j < f.gaussNorm v c * g.gaussNorm v c := by
  rcases h with h | h
  · exact (mul_le_mul_of_nonneg_left (g.le_gaussNorm v hc.le _) (by
      exact mul_nonneg (v.nonneg _) (pow_nonneg hc.le _))).trans_lt
      (mul_lt_mul_of_pos_right h (gauss_pos hc hg))
  · exact (mul_le_mul_of_nonneg_right (f.le_gaussNorm v hc.le _) (by
      exact mul_nonneg (v.nonneg _) (pow_nonneg hc.le _))).trans_lt
      (mul_lt_mul_of_pos_left h (gauss_pos hc hf))

/-- Endpoints of the face corresponding to `c` add under multiplication. -/
theorem Endpoint.mul (hna : IsNonarchimedean v) (hc : 0 < c) {f g : R[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) {right : Bool} {i j : ℕ}
    (hi : Endpoint v c right f i) (hj : Endpoint v c right g j) :
    Endpoint v c right (f*g) (i+j) := by
  have term (a k : ℕ) (hak : a ≤ k)
      (hor : (if right then i < a else a < i) ∨ (if right then j < k-a else k-a < j)) :
      v (f.coeff a * g.coeff (k-a)) * c^k < f.gaussNorm v c * g.gaussNorm v c := by
    rw [weight_product f g hak]
    exact summand_strict f g hc hf hg a (k-a) (hor.imp (hi.strict _) (hj.strict _))
  constructor
  · rw [weight, gaussNorm_mul hna hc, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have predom : ∀ a ∈ range (i+j+1), a ≠ i →
        v (f.coeff a * g.coeff (i+j-a)) < v (f.coeff i * g.coeff (i+j-i)) := by
      intro a ha hne
      have hak : a ≤ i+j := by simpa [Nat.lt_succ_iff] using ha
      apply (mul_lt_mul_iff_of_pos_right (pow_pos hc (i+j))).mp
      rw [weight_product f g (show i ≤ i+j by omega), Nat.add_sub_cancel_left, hi.attains, hj.attains]
      apply term _ _ hak
      cases right <;> simp <;> omega
    rw [hna.apply_sum_eq_of_lt (by simp) (k := i) (by simp) predom,
      weight_product f g (by omega : i ≤ i+j), Nat.add_sub_cancel_left, hi.attains, hj.attains]
  · intro k hk
    rw [weight, gaussNorm_mul hna hc, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    obtain ⟨a, ha, h⟩ := hna.finset_image_add_of_nonempty
      (fun a => f.coeff a * g.coeff (k-a)) (nonempty_range_add_one (n := k))
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hc.le k)).trans_lt (term a k ?_ ?_)
    · simpa [Nat.lt_succ_iff] using ha
    · cases right <;> simp_all <;> omega

end Laguerre.Newton
