import Laguerre.Annulus
import Laguerre.ParameterCap

/-!
# Effective enumeration of reducible parameters in each degree

The coefficient bounds below put both monic integral factors into explicit
finite tables. The Boolean test uses only multiplication and comparison of
integers. Proposition 2.4 bounds the parameter, giving a terminating search
for the exact set of reducible positive integral specializations in each row.
The bounds are chosen for a simple proof of termination.
-/

namespace Laguerre

open Polynomial Finset

/-- A root-radius bound controls every coefficient of the corresponding
monic polynomial. The estimate also supports exact splitting-field certificates. -/
theorem coeff_bound_of_root_bound (r : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ z ∈ r, ‖z‖ ≤ R) (k : ℕ) :
    ‖((r.map (fun z => (X : ℂ[X])-C z)).prod).coeff k‖ ≤ (1+R)^r.card := by
  induction r using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one]
  | cons z r ih =>
    let p := (r.map (fun z => (X : ℂ[X])-C z)).prod
    have hz : ‖z‖ ≤ R := hr z (by simp)
    have h (i : ℕ) : ‖p.coeff i‖ ≤ (1+R)^r.card := ih (fun a ha => hr a (by simp [ha])) i
    have hm (i : ℕ) : ‖z * p.coeff i‖ ≤ R*(1+R)^r.card := by
      rw [norm_mul]; exact mul_le_mul hz (h i) (norm_nonneg _) hR
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ]
    change ‖((X-C z)*p).coeff k‖ ≤ _
    rw [sub_mul,coeff_sub,coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero,zero_sub,norm_neg]
      nlinarith [hm 0,pow_nonneg (show 0 ≤ 1+R by linarith) r.card]
    | succ k =>
      rw [coeff_X_mul]
      calc
        _ ≤ ‖p.coeff k‖ + ‖z * p.coeff (k+1)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith only [h k, hm (k+1)]

/-- A computable uniform bound on every coefficient of each monic integral
divisor of a positive integral specialization. -/
def factorCoefficientBound (n s : ℕ) := (1+s+n)^n

theorem coeff_natAbs_le_factorCoefficientBound {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    {p : ℤ[X]} (hp : p.Monic) (hdiv : p ∣ H n (s:ℤ)) (k : ℕ) :
    (p.coeff k).natAbs ≤ factorCoefficientBound n s := by
  let F := p.map (Int.castRingHom ℂ)
  have hm : F.Monic := hp.map _
  have hd : F ∣ H n (s:ℂ) := by simpa [F] using map_dvd (Int.castRingHom ℂ) hdiv
  have hdeg : F.natDegree ≤ n := by
    simpa only [natDegree_H] using natDegree_le_of_dvd hd (monic_H n (s:ℂ)).ne_zero
  have hr (z : ℂ) (hz : z ∈ F.roots) : ‖z‖ ≤ (s:ℝ)+n := by
    have hz' := eval_eq_zero_of_dvd_of_eval_eq_zero hd ((mem_roots hm.ne_zero).mp hz)
    have hzH : (H n ((s:ℝ):ℂ)).IsRoot z := by simpa using hz'
    linarith [(root_annulus n hn s (by exact_mod_cast hs) hzH).2]
  have hbound := coeff_bound_of_root_bound F.roots (by positivity : 0 ≤ (s:ℝ)+n) hr k
  have hf := IsAlgClosed.splits F
  rw [← hf.eq_prod_roots_of_monic hm, ← hf.natDegree_eq_card_roots] at hbound
  have hx := hbound.trans (pow_le_pow_right₀ (show 1 ≤ 1+((s:ℝ)+n) by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) n]) hdeg)
  exact_mod_cast (show (↑(p.coeff k).natAbs : ℝ) ≤ ↑(factorCoefficientBound n s) by
      simpa [F, factorCoefficientBound, Nat.cast_natAbs, Int.cast_abs, add_assoc] using hx)

/-- The entries of a coefficient table are translated from `0,…,2B` to
`-B,…,B`. Indices above the degree bound have coefficient zero. -/
private def tableCoeff {n B : ℕ} (v : Fin (n+1) → Fin (2*B+1)) (i : ℕ) : ℤ :=
  if hi : i < n+1 then ((v ⟨i,hi⟩).val : ℤ) - B else 0

private noncomputable def tablePolynomial {n B : ℕ} (v : Fin (n+1) → Fin (2*B+1)) : ℤ[X] :=
  ∑ i ∈ range (n+1), monomial i (tableCoeff v i)

private theorem tablePolynomial_coeff {n B : ℕ} (v : Fin (n+1) → Fin (2*B+1)) (i : ℕ) :
    (tablePolynomial v).coeff i = tableCoeff v i := by
  classical
  by_cases hi : i < n+1
  · simp [tablePolynomial, coeff_monomial, hi]
  · simp [tablePolynomial, coeff_monomial, hi, tableCoeff]

private theorem tablePolynomial_natDegree_le {n B : ℕ} (v : Fin (n+1) → Fin (2*B+1)) :
    (tablePolynomial v).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [tablePolynomial_coeff,tableCoeff,show ¬ k < n+1 by omega]

private theorem exists_table_of_coeff_bound {n B : ℕ} {p : ℤ[X]}
    (hd : p.natDegree ≤ n) (hB : ∀ i, (p.coeff i).natAbs ≤ B) :
    ∃ v : Fin (n+1) → Fin (2*B+1), tablePolynomial v = p := by
  let v (i : Fin (n+1)) : Fin (2*B+1) :=
    ⟨(p.coeff i + (B:ℤ)).toNat, by have := hB i; omega⟩
  refine ⟨v, ?_⟩
  ext i
  rw [tablePolynomial_coeff]
  by_cases hi : i < n+1
  · simp only [tableCoeff, dif_pos hi, v]
    have := hB i
    omega
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    simp [tableCoeff,hi]

private def tableNonconstant {n B : ℕ} (v : Fin (n+1) → Fin (2*B+1)) : Bool :=
  decide (∃ i : Fin (n+1), 0 < i.val ∧ tableCoeff v i.val ≠ 0)

private theorem tableNonconstant_eq_true {n B : ℕ} (v : Fin (n+1) → Fin (2*B+1)) :
    tableNonconstant v = true ↔ 0 < (tablePolynomial v).natDegree := by
  rw [tableNonconstant,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    apply hi.trans_le (le_natDegree_of_ne_zero ?_)
    rwa [tablePolynomial_coeff]
  · intro h
    let p := tablePolynomial v
    have hne : p ≠ 0 := by intro hz; change 0 < p.natDegree at h; simp [hz] at h
    refine ⟨⟨p.natDegree, by have := tablePolynomial_natDegree_le v; dsimp [p]; omega⟩, h, ?_⟩
    change tableCoeff v p.natDegree ≠ 0
    rw [← tablePolynomial_coeff]
    exact leadingCoeff_ne_zero.mpr hne

/-- Integer convolution gives an executable test for the proposed product. -/
private def tableProductTest (n s : ℕ) {B : ℕ} (v w : Fin (n+1) → Fin (2*B+1)) : Bool :=
  decide (∀ j : Fin (2*n+1),
    (∑ t ∈ Finset.antidiagonal j.val, tableCoeff v t.1 * tableCoeff w t.2) =
    (n.choose j.val : ℤ) * rising (s:ℤ) (n-j.val))

private theorem tableProductTest_eq_true (n s : ℕ) {B : ℕ} (v w : Fin (n+1) → Fin (2*B+1)) :
    tableProductTest n s v w = true ↔ tablePolynomial v * tablePolynomial w = H n (s : ℤ) := by
  rw [tableProductTest,decide_eq_true_eq]
  constructor
  · intro h
    ext j
    by_cases hj : j < 2*n+1
    · simpa only [coeff_mul,tablePolynomial_coeff,coeff_H] using h ⟨j,hj⟩
    · have hdeg := (natDegree_mul_le (p := tablePolynomial v) (q := tablePolynomial w)).trans
          (Nat.add_le_add (tablePolynomial_natDegree_le v) (tablePolynomial_natDegree_le w))
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by simp; omega)]
  · intro h j
    simpa only [coeff_mul,tablePolynomial_coeff,coeff_H] using congrArg (fun p : ℤ[X] => p.coeff j.val) h

/-- Finite search over signed integer coefficient tables for both factors.
The procedure uses no factorization oracle. -/
def hasProperFactor (n s : ℕ) : Bool :=
  let B := factorCoefficientBound n s
  decide (∃ v w : Fin (n+1) → Fin (2*B+1),
    tableNonconstant v = true ∧ tableNonconstant w = true ∧ tableProductTest n s v w = true)

theorem hasProperFactor_eq_true {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) :
    hasProperFactor n s = true ↔ ¬ Irreducible (H n (s:ℚ)) := by
  rw [hasProperFactor,decide_eq_true_eq]
  constructor
  · rintro ⟨v,w,hv,hw,h⟩ hi
    have hirr : Irreducible (H n (s:ℤ)) := by
      apply ((monic_H n (s:ℤ)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr
      simpa using hi
    have he := (tableProductTest_eq_true n s v w).mp h
    rcases hirr.isUnit_or_isUnit he.symm with hu | hu
    · have := (tableNonconstant_eq_true v).mp hv
      rw [natDegree_eq_zero_of_isUnit hu] at this
      omega
    · have := (tableNonconstant_eq_true w).mp hw
      rw [natDegree_eq_zero_of_isUnit hu] at this
      omega
  · intro h
    obtain ⟨d, hd, hhalf, f,hf,hfd,hvd⟩ := exists_smallFactor n s (by omega) h
    obtain ⟨p,hp,⟨q,hpq⟩,he⟩ := integral_lift_of_factor hf hvd
    have hq := hp.of_mul_monic_left (hpq ▸ monic_H _ _)
    have hpd : p.natDegree = d := by rw [← hp.natDegree_map (algebraMap ℤ ℚ),he,hfd]
    have hdegs := congrArg natDegree hpq
    rw [natDegree_H, hp.natDegree_mul hq,hpd] at hdegs
    obtain ⟨v,hv⟩ := exists_table_of_coeff_bound (by omega : p.natDegree ≤ n)
      (coeff_natAbs_le_factorCoefficientBound hn hs hp ⟨q,hpq⟩)
    obtain ⟨w,hw⟩ := exists_table_of_coeff_bound (by omega : q.natDegree ≤ n)
      (coeff_natAbs_le_factorCoefficientBound hn hs hq (hpq ▸ dvd_mul_left q p))
    refine ⟨v,w,(tableNonconstant_eq_true v).mpr ?_,(tableNonconstant_eq_true w).mpr ?_,
      (tableProductTest_eq_true n s v w).mpr ?_⟩
    · rw [hv,hpd]; exact hd
    · rw [hw]; omega
    · rw [hv,hw,hpq]

/-- An executable finite set containing exactly the reducible positive integral
specializations in degree `n ≥ 2`. -/
def reducibleParameterRow (n : ℕ) : Finset ℕ :=
  ((range ((n^2/4)^n)).erase 0).filter fun s => hasProperFactor n s = true

theorem mem_reducibleParameterRow {n s : ℕ} (hn : 2 ≤ n) :
    s ∈ reducibleParameterRow n ↔ 0 < s ∧ ¬ Irreducible (H n (s:ℚ)) := by
  simp only [reducibleParameterRow,mem_filter,mem_erase,mem_range]
  constructor
  · rintro ⟨⟨hs,_⟩,h⟩
    exact ⟨by omega, (hasProperFactor_eq_true hn (by omega)).mp h⟩
  · rintro ⟨hs,h⟩
    exact ⟨⟨by omega,(reducible_parameter_cap hn hs h).1⟩,(hasProperFactor_eq_true hn hs).mpr h⟩

end Laguerre
