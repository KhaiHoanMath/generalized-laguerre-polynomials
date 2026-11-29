import Laguerre.NearbyLogCoordinates

/-!
# Bounded logarithmic relations retaining a prescribed coordinate

The bounded coordinate construction supplies residual rows
`D e_i - ∑ j, c_ij e_(a j)`. These rows generate all rational relations.
If any relation has a nonzero coefficient at a specified original base,
one residual row is nonzero there. Thus the new relation retains the
relevant large base while all its integer coefficients satisfy the
explicit determinant bound.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- A rational relation nonzero at one selected original coordinate has
an integral relation nonzero there, bounded by the coordinate determinant. -/
theorem bounded_relation_at_nonzero_coordinate
    {ι : Type*} [Fintype ι] {r : ℕ}
    (z : ι → ℝ) (a : Fin r → ι)
    (hind : LinearIndependent ℚ (z ∘ a))
    (D : ℤ) (hD : D ≠ 0) (c : ι → Fin r → ℤ)
    {K : ℝ} (hDb : |(D : ℝ)| ≤ K)
    (hcb : ∀ i j, |(c i j : ℝ)| ≤ K)
    (hrep : ∀ i, (D : ℝ)*z i = ∑ j, (c i j : ℝ)*z (a j))
    (q : ι → ℚ) (hq : (∑ i, q i • z i) = 0)
    (l : ι) (hql : q l ≠ 0) :
    ∃ v : ι → ℤ, v l ≠ 0 ∧
      (∀ i, |(v i : ℝ)| ≤ (r+1 : ℕ)*K) ∧
      (∑ i, (v i : ℝ)*z i) = 0 := by
  let t : ι → ι → ℤ := fun i => Pi.single i D - ∑ j, Pi.single (a j) (c i j)
  have hK : 0 ≤ K := (abs_nonneg _).trans hDb
  have ht (i) : (∑ k, (t i k : ℝ)*z k) = 0 := by
    simp only [t, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Pi.single_apply, apply_ite, Int.cast_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sub_eq_zero.mpr (hrep i)
  have htb (i k) : |(t i k : ℝ)| ≤ (r+1 : ℕ)*K := by
    have hs : |(((Pi.single i D : ι → ℤ) k : ℤ) : ℝ)| ≤ K := by
      by_cases h : k = i
      · subst k
        simpa using hDb
      · simpa [Pi.single_apply, h] using hK
    have hs' (j : Fin r) : |(((Pi.single (a j) (c i j) : ι → ℤ) k : ℤ) : ℝ)| ≤ K := by
      by_cases h : k = a j
      · subst k
        simpa using hcb i j
      · simpa [Pi.single_apply, h] using hK
    have hcast : (t i k : ℝ) = (((Pi.single i D : ι → ℤ) k : ℤ) : ℝ) -
        ∑ j, (((Pi.single (a j) (c i j) : ι → ℤ) k : ℤ) : ℝ) := by
      simp only [t, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum]
    rw [hcast]
    calc
      _ ≤ |(((Pi.single i D : ι → ℤ) k : ℤ) : ℝ)| +
          |∑ j, (((Pi.single (a j) (c i j) : ι → ℤ) k : ℤ) : ℝ)| := abs_sub _ _
      _ ≤ K + ∑ j, |(((Pi.single (a j) (c i j) : ι → ℤ) k : ℤ) : ℝ)| :=
        add_le_add hs (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ K + ∑ _j : Fin r, K := add_le_add le_rfl
        (Finset.sum_le_sum (fun j _ => hs' j))
      _ = _ := by simp; ring
  have hcoord (j : Fin r) : (∑ i, q i*(c i j : ℚ)) = 0 := by
    apply Fintype.linearIndependent_iff.mp hind (fun j => ∑ i, q i*(c i j : ℚ)) ?_ j
    simp only [Function.comp_apply, Rat.smul_def, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← hrep, ← mul_assoc]
    have hh : (∑ i, (q i : ℝ)*z i) = 0 := by simpa only [Rat.smul_def] using hq
    calc
      _ = (D : ℝ)*(∑ i, (q i : ℝ)*z i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hh]; ring
  have hex : ∃ i, t i l ≠ 0 := by
    by_contra! hzero
    have hsum : (∑ i, q i*(t i l : ℚ)) = 0 := by simp only [hzero, Int.cast_zero, mul_zero, sum_const_zero]
    simp only [t, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    simp only [Pi.single_apply, apply_ite, Int.cast_zero, mul_zero] at hsum
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, hcoord, ite_self, sum_const_zero, sub_zero] at hsum
    exact mul_ne_zero hql (by exact_mod_cast hD : (D : ℚ) ≠ 0) hsum
  obtain ⟨i, hi⟩ := hex
  exact ⟨t i, hi, htb i, ht i⟩

/-- Uniform coefficient control for any rational logarithmic dependence
whose specified coordinate is nonzero. The bounded relation retains that
coordinate, rather than choosing an arbitrary unrelated dependence. -/
theorem bounded_nat_log_relation_at_nonzero_coordinate
    {ι : Type*} [Fintype ι] (z : ι → ℕ) (hz : ∀ i, 0 < z i)
    {R : ℕ} (hcard : Fintype.card ι ≤ R) {V : ℝ} (hV : 1 ≤ V)
    (hval : ∀ i p, ((z i).factorization p : ℝ) ≤ V)
    (q : ι → ℚ) (hq : (∑ i, q i • Real.log (z i)) = 0)
    (l : ι) (hql : q l ≠ 0) :
    ∃ v : ι → ℤ, v l ≠ 0 ∧
      (∀ i, |(v i : ℝ)| ≤ (R+1 : ℕ)*(R.factorial : ℝ)*V^R) ∧
      (∑ i, (v i : ℝ)*Real.log (z i)) = 0 := by
  obtain ⟨r,a,ha,hr,hind,D,c,hD,hDb,hcb,hrep⟩ :=
    exists_bounded_nat_log_coordinates z hz hval
  obtain ⟨v,hvl,hvb,hrel⟩ := bounded_relation_at_nonzero_coordinate
    (fun i => Real.log (z i)) a hind D hD c hDb hcb hrep q hq l hql
  have hrR : r ≤ R := hr.trans hcard
  have hfac : (r.factorial : ℝ) ≤ R.factorial := by exact_mod_cast Nat.factorial_le hrR
  have hpow : V^r ≤ V^R := pow_le_pow_right₀ hV hrR
  have hr' : ((r+1 : ℕ) : ℝ) ≤ (R+1 : ℕ) := by exact_mod_cast Nat.add_le_add_right hrR 1
  have hb : ((r+1 : ℕ) : ℝ)*((r.factorial : ℝ)*V^r) ≤
      (R+1 : ℕ)*(R.factorial : ℝ)*V^R := by
    have hh := mul_le_mul hr' (mul_le_mul hfac hpow
      (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
    simpa only [mul_assoc] using hh
  exact ⟨v,hvl,fun i => (hvb i).trans hb,hrel⟩

end Laguerre
