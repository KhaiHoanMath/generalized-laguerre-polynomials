import Laguerre.ExactPolynomialCode
import Laguerre.ExceptionalPairsSearch
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Exact irreducibility of coded monic integer polynomials

Cauchy's root bound and the coefficient estimate for a monic polynomial
give a finite table containing every monic divisor. Exhausting that table
therefore decides irreducibility over `ℚ`. This general test is used for
primitive-element polynomials in splitting-field certificates.
-/

namespace Laguerre.ExactPolynomialCode
open Polynomial Finset
open scoped NNReal

/-- A computable coefficient height, with harmless zero coefficients above
the actual degree. -/
def height (p : ExactPolynomialCode ℤ) : ℕ :=
  ∑ k : Fin (p.degreeBound + 1), (p.coeff k).natAbs

theorem coeff_natAbs_le_height (p : ExactPolynomialCode ℤ) (k : ℕ) :
    (p.coeff k).natAbs ≤ p.height := by
  by_cases hk : k < p.degreeBound + 1
  · change (p.coeff k).natAbs ≤ ∑ i : Fin (p.degreeBound + 1), (p.coeff i).natAbs
    exact Finset.single_le_sum
      (fun (i : Fin (p.degreeBound + 1)) _ => Nat.zero_le (p.coeff i).natAbs)
      (Finset.mem_univ (⟨k, hk⟩ : Fin (p.degreeBound + 1)))
  · rw [← coeff_polynomial, coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt p.natDegree_le (by omega))]
    simp

/-- Every monic divisor fits in this explicit integer coefficient box. -/
def factorBound (p : ExactPolynomialCode ℤ) : ℕ :=
  (2 + p.height) ^ p.degreeBound

private theorem root_norm_le_height (p : ExactPolynomialCode ℤ)
    (hp : p.polynomial.Monic) {z : ℂ}
    (hz : (p.polynomial.map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ≤ (p.height : ℝ) + 1 := by
  let F := p.polynomial.map (Int.castRingHom ℂ)
  have hm : F.Monic := hp.map _
  have hsup : (Finset.range F.natDegree).sup (fun k => ‖F.coeff k‖₊) ≤
      (p.height : ℝ≥0) := by
    apply Finset.sup_le
    intro k _
    apply NNReal.coe_le_coe.mp
    have h := Nat.cast_le (α := ℝ).mpr (p.coeff_natAbs_le_height k)
    simpa [F, coeff_polynomial, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs] using h
  have hcb : F.cauchyBound ≤ (p.height : ℝ≥0) + 1 := by
    rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  exact_mod_cast (hz.norm_lt_cauchyBound hm.ne_zero).le.trans hcb

theorem divisor_coeff_natAbs_le_factorBound (p : ExactPolynomialCode ℤ)
    (hp : p.polynomial.Monic) {q : ℤ[X]} (hq : q.Monic)
    (hdiv : q ∣ p.polynomial) (k : ℕ) :
    (q.coeff k).natAbs ≤ p.factorBound := by
  let F := q.map (Int.castRingHom ℂ)
  have hm : F.Monic := hq.map _
  have hd : F ∣ p.polynomial.map (Int.castRingHom ℂ) :=
    Polynomial.map_dvd (Int.castRingHom ℂ) hdiv
  have hdeg : F.natDegree ≤ p.degreeBound := by
    have h := natDegree_le_of_dvd hd (hp.map (Int.castRingHom ℂ)).ne_zero
    rw [hp.natDegree_map] at h
    exact h.trans p.natDegree_le
  have hr (z : ℂ) (hz : z ∈ F.roots) : ‖z‖ ≤ (p.height : ℝ) + 1 :=
    p.root_norm_le_height hp (eval_eq_zero_of_dvd_of_eval_eq_zero hd
      ((mem_roots hm.ne_zero).mp hz))
  have h := Laguerre.coeff_bound_of_root_bound F.roots
    (by positivity : 0 ≤ (p.height : ℝ) + 1) hr k
  have hs := IsAlgClosed.splits F
  rw [← hs.eq_prod_roots_of_monic hm, ← hs.natDegree_eq_card_roots] at h
  have hb := h.trans (pow_le_pow_right₀
    (show 1 ≤ 1 + ((p.height : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) p.height]) hdeg)
  rw [show 1 + ((p.height : ℝ) + 1) = 2 + (p.height : ℝ) by ring] at hb
  exact_mod_cast (show (↑(q.coeff k).natAbs : ℝ) ≤ ↑p.factorBound by
    simpa [F, factorBound, Nat.cast_natAbs, Int.cast_abs] using hb)

/-- A signed finite coefficient table. -/
def signedTable {d B : ℕ} (v : Fin (d + 1) → Fin (2 * B + 1)) : ExactPolynomialCode ℤ :=
  ofList (List.ofFn fun i : Fin (d + 1) => ((v i).val : ℤ) - B)

theorem signedTable_coeff {d B : ℕ} (v : Fin (d + 1) → Fin (2 * B + 1)) (k : ℕ) :
    (signedTable v).coeff k =
      if hk : k < d + 1 then ((v ⟨k, hk⟩).val : ℤ) - B else 0 := by
  simp only [signedTable, coeff_ofList, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem signedTable_natDegree_le {d B : ℕ} (v : Fin (d + 1) → Fin (2 * B + 1)) :
    (signedTable v).polynomial.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [coeff_polynomial, signedTable_coeff, show ¬ k < d + 1 by omega]

theorem exists_signedTable {d B : ℕ} {q : ℤ[X]}
    (hd : q.natDegree ≤ d) (hB : ∀ k, (q.coeff k).natAbs ≤ B) :
    ∃ v : Fin (d + 1) → Fin (2 * B + 1), (signedTable v).polynomial = q := by
  let v (i : Fin (d + 1)) : Fin (2 * B + 1) :=
    ⟨(q.coeff i + (B : ℤ)).toNat, by have := hB i; omega⟩
  refine ⟨v, ?_⟩
  ext k
  rw [coeff_polynomial, signedTable_coeff]
  by_cases hk : k < d + 1
  · simp only [dif_pos hk, v]
    have := hB k
    omega
  · rw [dif_neg hk, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Exhaustive factor testing by exact finite polynomial identities. -/
def hasProperFactor (p : ExactPolynomialCode ℤ) : Bool :=
  let d := p.degreeBound
  let B := p.factorBound
  decide (∃ v w : Fin (d + 1) → Fin (2 * B + 1),
    0 < (signedTable v).natDegree ∧ 0 < (signedTable w).natDegree ∧
      (mul (signedTable v) (signedTable w)).equal p = true)

theorem hasProperFactor_eq_true (p : ExactPolynomialCode ℤ)
    (hp : p.polynomial.Monic) (hpos : 0 < p.polynomial.natDegree) :
    p.hasProperFactor = true ↔
      ¬ Irreducible (p.polynomial.map (algebraMap ℤ ℚ)) := by
  rw [hasProperFactor, decide_eq_true_eq]
  constructor
  · rintro ⟨v, w, hv, hw, he⟩ hi
    have hirr := hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ) |>.mpr hi
    have hmul : (signedTable v).polynomial * (signedTable w).polynomial = p.polynomial :=
      (equal_eq_true _ _).mp he
    rcases hirr.isUnit_or_isUnit hmul.symm with hu | hu
    · rw [natDegree_eq, natDegree_eq_zero_of_isUnit hu] at hv
      omega
    · rw [natDegree_eq, natDegree_eq_zero_of_isUnit hu] at hw
      omega
  · intro h
    have hne : p.polynomial ≠ 1 := by
      intro he
      simp [he] at hpos
    have hi : ¬Irreducible p.polynomial := fun hi => h
      ((hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi)
    rw [hp.irreducible_iff_lt_natDegree_lt hne] at hi
    push Not at hi
    obtain ⟨q, hq, hqd, hdiv⟩ := hi
    simp only [Finset.mem_Ioc] at hqd
    obtain ⟨r, hr⟩ := hdiv
    have hdivq : q ∣ p.polynomial := ⟨r, hr⟩
    have hdivr : r ∣ p.polynomial := hr ▸ dvd_mul_left r q
    have hmr : r.Monic := hq.of_mul_monic_left (hr ▸ hp)
    have hdegrees := congrArg Polynomial.natDegree hr
    rw [hq.natDegree_mul hmr] at hdegrees
    have hqdeg : q.natDegree ≤ p.degreeBound :=
      (natDegree_le_of_dvd hdivq hp.ne_zero).trans p.natDegree_le
    have hrdeg : r.natDegree ≤ p.degreeBound :=
      (natDegree_le_of_dvd hdivr hp.ne_zero).trans p.natDegree_le
    obtain ⟨v, hv⟩ := exists_signedTable hqdeg (p.divisor_coeff_natAbs_le_factorBound hp hq hdivq)
    obtain ⟨w, hw⟩ := exists_signedTable hrdeg (p.divisor_coeff_natAbs_le_factorBound hp hmr hdivr)
    refine ⟨v, w, ?_, ?_, (equal_eq_true _ _).mpr ?_⟩
    · rw [natDegree_eq, hv]; exact hqd.1
    · rw [natDegree_eq, hw]; omega
    · change (signedTable v).polynomial * (signedTable w).polynomial = _
      rw [hv, hw, ← hr]

/-- The executable test accepts exactly monic integer polynomials that
are irreducible over the rational field. -/
def irreducibleMonic (p : ExactPolynomialCode ℤ) : Bool :=
  p.monic && decide (0 < p.natDegree) && !p.hasProperFactor

theorem irreducibleMonic_eq_true (p : ExactPolynomialCode ℤ) :
    p.irreducibleMonic = true ↔
      p.polynomial.Monic ∧ Irreducible (p.polynomial.map (algebraMap ℤ ℚ)) := by
  simp only [irreducibleMonic, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    monic_eq_true, natDegree_eq]
  constructor
  · rintro ⟨⟨hm, hd⟩, hf⟩
    refine ⟨hm, ?_⟩
    by_contra h
    have := (hasProperFactor_eq_true p hm hd).mpr h
    simp [hf] at this
  · rintro ⟨hm, hi⟩
    have hd : 0 < p.polynomial.natDegree := by
      rw [← hm.natDegree_map (algebraMap ℤ ℚ)]
      exact hi.natDegree_pos
    refine ⟨⟨hm, hd⟩, ?_⟩
    cases hf : p.hasProperFactor with
    | false => rfl
    | true => exact ((hasProperFactor_eq_true p hm hd).mp hf hi).elim

end Laguerre.ExactPolynomialCode
