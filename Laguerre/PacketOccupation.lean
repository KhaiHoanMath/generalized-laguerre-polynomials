import Laguerre.EnergyPadicSeparation
import Laguerre.Groups
import Laguerre.RootPacketCount

/-!
# The large-prime packets of actual Laguerre factors

The two Newton faces are recovered from the coefficient valuations. Their
root counts identify the packet without a Hensel factorization or an inertia
assumption. Integrality of the constant coefficient of a rational factor
then supplies the occupation divisibility.
-/

noncomputable section
namespace Laguerre.Adelic
open Polynomial Finset Newton

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- A chosen extension of the prime norm has the usual factorization formula
on every nonzero natural number. -/
theorem PrimeNorms.norm_nat (v : PrimeNorms E) (p : Nat.Primes)
    {a : ℕ} (ha : a ≠ 0) :
    v.norm p (a:E) = (p.val:ℝ)^(-(a.factorization p.val:ℤ)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have he := v.on_rat p (a:ℚ)
  rw [map_natCast] at he
  rw [he,padicNorm.eq_zpow_of_nonzero (by exact_mod_cast ha),
    Rat.cast_zpow,Rat.cast_natCast,padicValRat.of_nat,
    Nat.factorization_def _ p.property]

/-- Exact coefficient norms at a node whose prime exceeds the degree. -/
theorem node_coefficient_norm (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (i : ℕ) (hi : i ≤ n) :
    v.norm p ((H n (s:E)).coeff i) =
      if i < n-j then (p.val:ℝ)^(-((s+j).factorization p.val:ℤ)) else 1 := by
  let a := (H n s).coeff i
  have hpos : 0 < a := by
    change 0 < (H n s).coeff i
    rw [coeff_H,Nat.cast_id]
    apply Nat.mul_pos (Nat.choose_pos hi)
    induction n-i with
    | zero => simp
    | succ k ih => rw [rising_succ,Nat.cast_id]; exact Nat.mul_pos ih (by omega)
  have hc : (H n (s:E)).coeff i = (a:E) := by
    have hh := congrArg (fun q => q.coeff i) (map_H (Nat.castRingHom E) n s)
    simp only [coeff_map] at hh
    exact hh.symm
  rw [hc,v.norm_nat p hpos.ne',show a.factorization p.val =
    if i<n-j then (s+j).factorization p.val else 0 from
      coeff_factorization_at_node p.property hnp hs hj hnode hi]
  split_ifs <;> simp

/-- The complete two-face Newton data at a prime greater than the degree.
Both finite-place norms and the original Laguerre polynomial are explicit. -/
theorem node_newton_endpoints (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      r^(n-j) = (p.val:ℝ)^(-((s+j).factorization p.val:ℤ)) ∧
      Endpoint (v.absoluteValue p) r false (H n (s:E)) 0 ∧
      Endpoint (v.absoluteValue p) r true (H n (s:E)) (n-j) ∧
      Endpoint (v.absoluteValue p) 1 false (H n (s:E)) (n-j) ∧
      Endpoint (v.absoluteValue p) 1 true (H n (s:E)) n := by
  let V := v.absoluteValue p
  let P := H n (s:E)
  let e := (s+j).factorization p.val
  let w := n-j
  let m : ℝ := (p.val:ℝ)^(-(e:ℤ))
  let r : ℝ := m^(w:ℝ)⁻¹
  have hw : 0 < w := Nat.sub_pos_of_lt hj
  have he : 0 < e := p.property.factorization_pos_of_dvd (by omega) hnode
  have hpp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hm : 0 < m := zpow_pos (by positivity) _
  have hm1 : m < 1 := zpow_lt_one_of_neg₀ hpp (by
    exact_mod_cast neg_lt_zero.mpr (by exact_mod_cast he : 0 < (e:ℤ)))
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  have hr1 : r < 1 := Real.rpow_lt_one hm.le hm1 (by positivity)
  have heqm : r^w = m := Real.rpow_inv_natCast_pow hm.le hw.ne'
  have hn' : P.natDegree = n := natDegree_H _ _
  have hcoeff (i : ℕ) (hi : i ≤ n) : V (P.coeff i) = if i<w then m else 1 :=
    node_coefficient_norm v p hnp hs hj hnode i hi
  have wtn (i : ℕ) (hi : i ≤ n) :
      weight V r P i = (if i<w then m else 1)*r^i := by
    rw [weight,hcoeff i hi]
  have wt0 : weight V r P 0 = m := by simp [wtn 0 (by omega),hw]
  have wtw : weight V r P w = m := by
    rw [wtn w (Nat.sub_le _ _),if_neg (lt_irrefl _),one_mul,heqm]
  have above (i) (hi : w < i) : weight V r P i < m := by
    by_cases h : i ≤ n
    · rw [wtn i h,if_neg (by omega),one_mul,← heqm]
      exact pow_lt_pow_right_of_lt_one₀ hr hr1 hi
    · rw [weight,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        map_zero,zero_mul]
      exact hm
  have hgauss : P.gaussNorm V r = m := by
    refine le_antisymm ?_ (wt0.symm.le.trans (P.le_gaussNorm V hr.le 0))
    obtain ⟨i,hi⟩ := P.exists_eq_gaussNorm V r
    change _ = weight V r P i at hi
    rw [hi]
    rcases lt_trichotomy i w with il | il | il
    · rw [wtn i (by dsimp [w] at il; omega),if_pos il]
      exact mul_le_of_le_one_right hm.le (pow_le_one₀ hr.le hr1.le)
    · simpa [il] using wtw.le
    · exact (above i il).le
  have left : Endpoint V r false P 0 := ⟨wt0.trans hgauss.symm,fun k hk => by
    change k < 0 at hk; omega⟩
  have right : Endpoint V r true P w := ⟨wtw.trans hgauss.symm,fun k hk => by
    rw [hgauss]; exact above k hk⟩
  have wt1 (i : ℕ) (hi : i ≤ n) : weight V 1 P i = if i<w then m else 1 := by
    simp only [weight,hcoeff i hi,one_pow,mul_one]
  have hgauss1 : P.gaussNorm V 1 = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i,hi⟩ := P.exists_eq_gaussNorm V 1
      change _ = weight V 1 P i at hi
      rw [hi]
      by_cases hin : i ≤ n
      · rw [wt1 i hin]
        split_ifs <;> linarith
      · simp only [weight,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
          map_zero,zero_mul]
        norm_num
    · have h := P.le_gaussNorm V (by norm_num : (0:ℝ) ≤ 1) n
      change weight V 1 P n ≤ P.gaussNorm V 1 at h
      simpa only [wt1 n le_rfl,if_neg (show ¬n<w by dsimp [w]; omega)] using h
  have left1 : Endpoint V 1 false P w := by
    refine ⟨?_,?_⟩
    · rw [wt1 w (Nat.sub_le _ _),if_neg (lt_irrefl _),hgauss1]
    · intro i hi
      change i<w at hi
      rw [wt1 i (by dsimp [w] at hi; omega),if_pos hi,hgauss1]
      exact hm1
  have right1 : Endpoint V 1 true P n := by
    refine ⟨?_,?_⟩
    · rw [wt1 n le_rfl,if_neg (by dsimp [w]; omega),hgauss1]
    · intro i hi
      change n < i at hi
      simp only [weight,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        map_zero,zero_mul,hgauss1]
      norm_num
  exact ⟨r,hr,hr1,heqm,left,right,left1,right1⟩

end Laguerre.Adelic
