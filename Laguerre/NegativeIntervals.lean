import Laguerre.NegativeFibers
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Positive roots and coefficient signs between negative integers

The extreme negative parameter interval contains only positive simple
roots. In every interval between consecutive negative integers, the
coefficient signs alternate up to the crossing index and are constant
thereafter. Descartes' rule therefore bounds the number of positive roots.
-/

noncomputable section
namespace Laguerre

open Polynomial Complex

/-- The whole half-line `s < 1-n` consists of regular parameters. -/
theorem isRegularRootParameter_of_lt_one_sub_degree {n : ℕ} {s : ℝ}
    (hs : s < 1-(n : ℝ)) : IsRegularRootParameter n (s : ℂ) := by
  intro j hj he
  have hj' : (j : ℝ)+1 ≤ n := by exact_mod_cast hj
  have he' : s+(j : ℝ) = 0 := by simpa using congrArg Complex.re he
  linarith

/-- Every root is strictly positive real throughout `s < 1-n`. -/
theorem root_positive_of_parameter_lt_one_sub_degree {n : ℕ} {s : ℝ}
    (hs : s < 1-(n : ℝ)) {z : ℂ} (hz : (H n (s : ℂ)).IsRoot z) :
    z.im = 0 ∧ 0 < z.re := by
  have hreg := isRegularRootParameter_of_lt_one_sub_degree hs
  have hz0 := root_ne_zero_of_regular_parameter hreg hz
  by_cases hn : 2 ≤ n
  · have hex : ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) := by
      by_contra h
      push Not at h
      have hbound := (annulus_off_nonnegative_axis n hn s h hz).2
      linarith [norm_nonneg z]
    obtain ⟨t, ht, rfl⟩ := hex
    have ht0 : t ≠ 0 := by simpa using hz0
    exact ⟨by simp, by simpa using (lt_of_le_of_ne ht (Ne.symm ht0))⟩
  · have hcases : n=0 ∨ n=1 := by omega
    rcases hcases with rfl | rfl
    · simp [Polynomial.IsRoot.def] at hz
    · have he : z+(s : ℂ) = 0 := by simpa [Polynomial.IsRoot.def] using hz
      rw [eq_neg_of_add_eq_zero_left he]
      constructor
      · simp
      · simp only [neg_re, ofReal_re]
        norm_num at hs
        linarith

/-- There are exactly `n` distinct positive roots when `s < 1-n`. -/
theorem roots_positive_simple_of_parameter_lt_one_sub_degree (n : ℕ) {s : ℝ}
    (hs : s < 1-(n : ℝ)) :
    (H n (s : ℂ)).roots.Nodup ∧ (H n (s : ℂ)).roots.card=n ∧
      ∀ z ∈ (H n (s : ℂ)).roots, z.im=0 ∧ 0<z.re := by
  refine ⟨Polynomial.nodup_roots
    (separable_H_of_regular_parameter (isRegularRootParameter_of_lt_one_sub_degree hs)), ?_, ?_⟩
  · simpa using (IsAlgClosed.splits (H n (s : ℂ))).natDegree_eq_card_roots.symm
  · intro z hz
    exact root_positive_of_parameter_lt_one_sub_degree hs
      ((Polynomial.mem_roots (monic_H n (s : ℂ)).ne_zero).mp hz)

private def risingSigns (n : ℕ) (s : ℝ) : List SignType :=
  (List.range (n+1)).map (fun k => SignType.sign (rising s k))

private theorem risingSigns_succ (n : ℕ) (s : ℝ) :
    risingSigns (n+1) s = 1 :: (risingSigns n (s+1)).map
      (fun q => SignType.sign s*q) := by
  simp only [risingSigns, List.range_succ_eq_map, List.map_cons, rising_zero,
    sign_one, List.map_map, Function.comp_def, rising_succ_left, sign_mul]

private theorem coeff_signs_eq_risingSigns (n : ℕ) (s : ℝ) :
    (H n s).coeffList.map SignType.sign = risingSigns n s := by
  simp only [coeffList, withBotSucc_degree_eq_natDegree_add_one (monic_H n s).ne_zero,
    natDegree_H, risingSigns]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hin : i ≤ n := by simpa using (show i < n+1 by simpa using hi)
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
      Nat.add_sub_cancel, coeff_H_desc n i s hin, sign_mul]
    have hpos : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hin
    simp [hpos]

/-- Parameters strictly between consecutive nonpositive integers avoid
all integral crossing parameters, regardless of the degree. -/
theorem isRegularRootParameter_of_negative_interval (n m : ℕ) {s : ℝ}
    (hlo : -(m : ℝ) < s) (hhi : s < 1-(m : ℝ)) :
    IsRegularRootParameter n (s : ℂ) := by
  intro j _ he
  have he' : s+(j : ℝ) = 0 := by simpa using congrArg Complex.re he
  by_cases hj : j < m
  · have hcast : (j : ℝ)+1 ≤ m := by exact_mod_cast hj
    linarith
  · have hcast : (m : ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hj)
    linarith

private theorem rising_ne_zero_negative_interval (m k : ℕ) {s : ℝ}
    (hlo : -(m : ℝ) < s) (hhi : s < 1-(m : ℝ)) : rising s k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ]
    apply mul_ne_zero ih
    intro he
    have hr := isRegularRootParameter_of_negative_interval (k+1) m hlo hhi k (by omega)
    apply hr
    exact_mod_cast he

private theorem risingSigns_filter (n m : ℕ) {s : ℝ}
    (hlo : -(m : ℝ) < s) (hhi : s < 1-(m : ℝ)) :
    (risingSigns n s).filter (· ≠ 0) = risingSigns n s := by
  apply List.filter_eq_self.mpr
  intro q hq
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
  simp only [decide_eq_true_eq]
  exact sign_ne_zero.mpr (rising_ne_zero_negative_interval m k hlo hhi)

private theorem destutter_replicate_succ (q : SignType) (n : ℕ) :
    (List.replicate (n+1) q).destutter (· ≠ ·) = [q] := by
  have h (k : ℕ) : (List.replicate k q).destutter' (· ≠ ·) q = [q] := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [List.replicate_succ, List.destutter'_cons, ne_eq,
        not_true_eq_false, if_false] using ih
  simpa only [List.replicate_succ, List.destutter_cons'] using h n

private theorem destutter_length_one_cons_neg (l : List SignType)
    (hl : l.head? = some 1) :
    ((1 :: l.map (fun q => -q)).destutter (· ≠ ·)).length =
      (l.destutter (· ≠ ·)).length+1 := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    have ha : a = 1 := by simpa using hl
    subst a
    have hm := congrArg List.length
      (List.map_destutter_ne (1 :: l) (f := fun q : SignType => -q) neg_injective)
    simp only [List.length_map] at hm
    rw [List.map_cons, List.destutter_cons_cons,
      if_pos (by decide : (1 : SignType) ≠ -1), List.length_cons]
    rw [← List.destutter_cons']
    simpa only [List.map_cons, Nat.add_comm] using congrArg (fun k : ℕ => k+1) hm.symm

private theorem risingSigns_head (n : ℕ) (s : ℝ) :
    (risingSigns n s).head? = some 1 := by
  simp only [risingSigns, List.range_succ_eq_map, List.map_cons, rising_zero,
    sign_one, List.head?_cons]

private theorem risingSigns_destutter_length {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m : ℝ) < s) (hhi : s < 1-(m : ℝ)) :
    ((risingSigns n s).destutter (· ≠ ·)).length = m+1 := by
  induction m generalizing n s with
  | zero =>
    have hs : 0 < s := by simpa using hlo
    have he : risingSigns n s = List.replicate (n+1) 1 := by
      change (List.range (n+1)).map (fun k => SignType.sign (rising s k)) = _
      simpa only [List.length_range] using
        (List.map_eq_replicate_iff (l := List.range (n+1))).mpr
          (fun k _ => sign_pos (rising_pos hs k))
    rw [he, destutter_replicate_succ]
    rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hs : s < 0 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        push_cast at hhi
        linarith
      have hlo' : -(m : ℝ) < s+1 := by push_cast at hlo; linarith
      have hhi' : s+1 < 1-(m : ℝ) := by push_cast at hhi; linarith
      rw [risingSigns_succ]
      simp only [sign_neg hs, neg_one_mul]
      rw [destutter_length_one_cons_neg _ (risingSigns_head n (s+1)),
        ih (by omega) hlo' hhi']

/-- The coefficient sign variation is exactly the negative interval
index, up to the degree. -/
theorem signVariations_H_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m : ℝ) < s) (hhi : s < 1-(m : ℝ)) :
    (H n s).signVariations = m := by
  rw [Polynomial.signVariations, coeff_signs_eq_risingSigns,
    risingSigns_filter n m hlo hhi, risingSigns_destutter_length hm hlo hhi]
  omega

/-- Descartes' upper bound for the positive roots between consecutive
negative parameter fibers, counted with multiplicity. -/
theorem positive_root_count_le_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m : ℝ) < s) (hhi : s < 1-(m : ℝ)) :
    (H n s).roots.countP (0 < ·) ≤ m := by
  simpa only [signVariations_H_negative_interval hm hlo hhi] using
    (H n s).roots_countP_pos_le_signVariations

end Laguerre
