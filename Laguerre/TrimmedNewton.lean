import Laguerre.TrimmedNodes
import Laguerre.LowSlopeFactorCriterion

/-!
# Newton faces and factor restrictions at trimmed exponential nodes

The exact coefficient valuations determine both weighted Gauss faces of
the actual integer polynomial. The existing endpoint multiplication
theorem then restricts the degree occupied by the positive-valuation
face inside every monic integral factor.
-/

namespace Laguerre.Trimmed
open Polynomial Laguerre.Newton

/-- Exact norms of the actual integer coefficients at a large-prime node. -/
theorem node_coefficient_norm (n u N p : ℕ) [hp : Fact p.Prime]
    (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N) (i : ℕ) (hi : i ≤ n) :
    integerPadic p ((polynomial n u).coeff i) =
      if i < N then ((p : ℝ)⁻¹)^(padicValNat p (u+N)) else 1 := by
  have hc : (polynomial n u).coeff i ≠ 0 := by
    rw [coeff_polynomial, if_pos hi]
    exact_mod_cast (coefficient_pos n u i).ne'
  rw [integerPadic_eq_inv_pow_of_ne_zero p hc,
    node_coefficient_valuation n u N p i hp.out hnp hN hnode hi]
  split_ifs <;> simp

/-- Both Newton faces are witnessed by their actual weighted Gauss
endpoints; the radius is the positive `N`th root of `p⁻ᵉ`. -/
theorem node_newton_endpoints (n u N p : ℕ) [hp : Fact p.Prime]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      r^N = ((p : ℝ)⁻¹)^(padicValNat p (u+N)) ∧
      Endpoint (integerPadic p) r false (polynomial n u) 0 ∧
      Endpoint (integerPadic p) r true (polynomial n u) N ∧
      Endpoint (integerPadic p) 1 false (polynomial n u) N ∧
      Endpoint (integerPadic p) 1 true (polynomial n u) n := by
  let V := integerPadic p
  let P := polynomial n u
  let e := padicValNat p (u+N)
  let m : ℝ := ((p : ℝ)⁻¹)^e
  let r : ℝ := m^(N : ℝ)⁻¹
  have he : 0 < e := (node_coefficient_data n u N p hp.out hnp hN0 hN hnode).1
  have hpp : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hinv : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hm : 0 < m := pow_pos hinv _
  have hm1 : m < 1 := pow_lt_one₀ hinv.le (inv_lt_one_of_one_lt₀ hpp) he.ne'
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  have hr1 : r < 1 := Real.rpow_lt_one hm.le hm1 (by positivity)
  have heqm : r^N = m := Real.rpow_inv_natCast_pow hm.le hN0.ne'
  have hn' : P.natDegree = n := natDegree_polynomial _ _
  have hcoeff (i : ℕ) (hi : i ≤ n) : V (P.coeff i) = if i < N then m else 1 :=
    node_coefficient_norm n u N p hnp hN hnode i hi
  have wtn (i : ℕ) (hi : i ≤ n) :
      weight V r P i = (if i < N then m else 1)*r^i := by
    rw [weight, hcoeff i hi]
  have wt0 : weight V r P 0 = m := by simp [wtn 0 (by omega), hN0]
  have wtN : weight V r P N = m := by
    rw [wtn N hN, if_neg (lt_irrefl _), one_mul, heqm]
  have above (i : ℕ) (hi : N < i) : weight V r P i < m := by
    by_cases h : i ≤ n
    · rw [wtn i h, if_neg (by omega), one_mul, ← heqm]
      exact pow_lt_pow_right_of_lt_one₀ hr hr1 hi
    · rw [weight, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        map_zero, zero_mul]
      exact hm
  have hgauss : P.gaussNorm V r = m := by
    refine le_antisymm ?_ (wt0.symm.le.trans (P.le_gaussNorm V hr.le 0))
    obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm V r
    change _ = weight V r P i at hi
    rw [hi]
    rcases lt_trichotomy i N with il | il | il
    · rw [wtn i (by omega), if_pos il]
      exact mul_le_of_le_one_right hm.le (pow_le_one₀ hr.le hr1.le)
    · simpa [il] using wtN.le
    · exact (above i il).le
  have left : Endpoint V r false P 0 := ⟨wt0.trans hgauss.symm, fun k hk => by
    change k < 0 at hk
    omega⟩
  have right : Endpoint V r true P N := ⟨wtN.trans hgauss.symm, fun k hk => by
    rw [hgauss]
    exact above k hk⟩
  have wt1 (i : ℕ) (hi : i ≤ n) : weight V 1 P i = if i < N then m else 1 := by
    simp only [weight, hcoeff i hi, one_pow, mul_one]
  have hgauss1 : P.gaussNorm V 1 = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm V 1
      change _ = weight V 1 P i at hi
      rw [hi]
      by_cases hin : i ≤ n
      · rw [wt1 i hin]
        split_ifs <;> linarith
      · simp only [weight, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
          map_zero, zero_mul]
        norm_num
    · have h := P.le_gaussNorm V (by norm_num : (0 : ℝ) ≤ 1) n
      change weight V 1 P n ≤ P.gaussNorm V 1 at h
      simpa only [wt1 n le_rfl, if_neg (show ¬n < N by omega)] using h
  have left1 : Endpoint V 1 false P N := by
    refine ⟨?_, ?_⟩
    · rw [wt1 N hN, if_neg (lt_irrefl _), hgauss1]
    · intro i hi
      change i < N at hi
      rw [wt1 i (by omega), if_pos hi, hgauss1]
      exact hm1
  have right1 : Endpoint V 1 true P n := by
    refine ⟨?_, ?_⟩
    · rw [wt1 n le_rfl, if_neg (by omega), hgauss1]
    · intro i hi
      change n < i at hi
      simp only [weight, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        map_zero, zero_mul, hgauss1]
      norm_num
  exact ⟨r, hr, hr1, heqm, left, right, left1, right1⟩

/-- Each monic factor occupies an integral degree in the node face;
its slope denominator divides that degree. -/
theorem node_factor_occupation (n u N p : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN0 : 0 < N)
    (hN : N ≤ n) (hnode : p ∣ u+N)
    {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) (hfg : f*g = polynomial n u) :
    ∃ k : ℕ, f.natDegree-(n-N) ≤ k ∧ k ≤ f.natDegree ∧
      N ∣ padicValNat p (u+N)*k := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr, _, hrN, hleft, hright, _, _⟩ :=
    node_newton_endpoints n u N p hnp hN0 hN hnode
  simpa only [natDegree_polynomial] using
    factor_occupation_of_merged_face p hf hg hfg hr hrN hleft hright

/-- A node with coprime width and height excludes every factor degree
strictly between the residual degree and the node width. -/
theorem node_factor_degree_gap (n u N p : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN0 : 0 < N)
    (hN : N ≤ n) (hnode : p ∣ u+N)
    (hc : N.Coprime (padicValNat p (u+N)))
    {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) (hfg : f*g = polynomial n u) :
    f.natDegree ≤ n-N ∨ N ≤ f.natDegree := by
  obtain ⟨k, hlow, hhigh, hdiv⟩ :=
    node_factor_occupation n u N p hp hnp hN0 hN hnode hf hg hfg
  have hkdiv : N ∣ k := hc.dvd_of_dvd_mul_left hdiv
  by_cases hk : k = 0
  · left
    omega
  · right
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hkdiv).trans hhigh

end Laguerre.Trimmed
