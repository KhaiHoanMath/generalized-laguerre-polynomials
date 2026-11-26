import Laguerre.RootRaySeparation
import Laguerre.NegativeIntervalExact

/-! The negative real ray: a strictly increasing real Laguerre current. -/
namespace Laguerre
open Polynomial Set Filter
open scoped Topology

/-- The real current for the Laguerre equation restricted to the negative ray. -/
noncomputable def laguerreNegativeCurrent (n : ℕ) (s r : ℝ) : ℝ :=
  rayWeight (s+n-1) (-1) r * (H n s).eval (-r) * (-(derivative (H n s)).eval (-r))

/-- The negative-ray ODE has a positive quadratic energy density. -/
theorem hasDerivAt_laguerreNegativeCurrent (n : ℕ) (s : ℝ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (laguerreNegativeCurrent n s)
      (rayWeight (s+n-1) (-1) r *
        (((derivative (H n s)).eval (-r))^2 +
          (n : ℝ)/r * ((H n s).eval (-r))^2)) r := by
  have hf : HasDerivAt (fun t : ℝ => (H n s).eval (-t))
      (-(derivative (H n s)).eval (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using!
      ((H n s).hasDerivAt (-r)).comp r (hasDerivAt_id r).neg
  have hg : HasDerivAt (fun t : ℝ => -(derivative (H n s)).eval (-t))
      ((derivative (derivative (H n s))).eval (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one, neg_neg] using!
      (((derivative (H n s)).hasDerivAt (-r)).comp r
      (hasDerivAt_id r).neg).neg
  have hode := congrArg (fun P : ℝ[X] => P.eval (-r)) (ode_H n s)
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at hode
  have hd := ((hasDerivAt_rayWeight (s+n-1) (-1) hr).mul hf).mul hg
  convert! hd using 1
  simp only [Complex.neg_re, Complex.one_re, Pi.mul_apply]
  field_simp
  linear_combination rayWeight (s + n - 1) (-1) r * (H n s).eval (-r) * hode

/-- For positive degree, the negative-ray current is strictly increasing. -/
theorem strictMonoOn_laguerreNegativeCurrent (n : ℕ) (hn : 0 < n) (s : ℝ) :
    StrictMonoOn (laguerreNegativeCurrent n s) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro r hr
    exact (hasDerivAt_laguerreNegativeCurrent n s hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(hasDerivAt_laguerreNegativeCurrent n s hr).deriv]
    apply mul_pos (rayWeight_pos _ _ hr)
    by_cases hz : (H n s).eval (-r) = 0
    · have hsimp := derivative_ne_zero_at_nonzero_root n s (neg_ne_zero.mpr hr.ne') hz
      simpa only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
        sq_pos_of_ne_zero hsimp
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (div_pos (by exact_mod_cast hn) hr) (sq_pos_of_ne_zero hz))

/-- Every real Laguerre polynomial has at most one negative real root. -/
theorem negative_roots_unique (n : ℕ) (s : ℝ) {x y : ℝ}
    (hx : x < 0) (hy : y < 0) (hxroot : (H n s).IsRoot x)
    (hyroot : (H n s).IsRoot y) : x = y := by
  by_cases hn : n = 0
  · simp [hn, IsRoot.def] at hxroot
  have hmono := strictMonoOn_laguerreNegativeCurrent n (Nat.pos_of_ne_zero hn) s
  have heq : laguerreNegativeCurrent n s (-x) = laguerreNegativeCurrent n s (-y) := by
    simp only [laguerreNegativeCurrent, neg_neg, hxroot.eq_zero, hyroot.eq_zero,
      mul_zero, zero_mul]
  have hxy := hmono.injOn (neg_pos.mpr hx) (neg_pos.mpr hy) heq
  linarith


/-- Conjugate pairing expresses the complex degree as the number of real roots
plus twice the number of upper-half-plane roots, with multiplicities. -/
theorem complex_roots_card_eq_real_add_twice (P : ℝ[X]) :
    (P.map Complex.ofRealHom).roots.card = P.roots.card +
      2 * (P.map Complex.ofRealHom).roots.countP (fun z => 0 < z.im) := by
  classical
  let C := (P.map Complex.ofRealHom).roots
  have hconjP : (P.map Complex.ofRealHom).map (starRingEnd ℂ) =
      P.map Complex.ofRealHom := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  have hconj : C.map (starRingEnd ℂ) = C := by
    dsimp [C]
    rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (starRingEnd ℂ).injective (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, hconjP]
  have hrange (z : ℂ) : z ∈ Complex.ofRealHom.range ↔ z.im = 0 := by
    constructor
    · rintro ⟨r,rfl⟩
      simp
    · intro hz
      refine ⟨z.re, ?_⟩
      apply Complex.ext <;> simp [hz]
  have hreal : C.countP (fun z => z.im = 0) = P.roots.card := by
    rw [Multiset.countP_eq_card_filter]
    have heq : C.filter (fun z => z.im = 0) = P.roots.map Complex.ofRealHom := by
      simpa only [C, ← hrange] using
        (Polynomial.filter_roots_map_range_eq_map_roots Complex.ofReal_injective P)
    rw [heq, Multiset.card_map]
  have hpair : C.countP (fun z => 0 < z.im) = C.countP (fun z => z.im < 0) := by
    calc
      _ = (C.map (starRingEnd ℂ)).countP (fun z => 0 < z.im) := by rw [hconj]
      _ = C.countP (fun z => z.im < 0) := by
        simp only [Multiset.countP_map, ← Multiset.countP_eq_card_filter,
          Complex.conj_im, neg_pos]
  have hsplit : C.card = C.countP (fun z => z.im = 0) +
      C.countP (fun z => 0 < z.im) + C.countP (fun z => z.im < 0) := by
    induction C using Multiset.induction_on with
    | empty => simp
    | cons z S ih =>
      simp only [Multiset.card_cons, Multiset.countP_cons]
      rcases lt_trichotomy z.im 0 with hz | hz | hz
      · simp only [hz, hz.ne, not_lt.mpr hz.le, if_false, if_true]
        omega
      · simp only [hz, lt_self_iff_false, if_false, if_true]
        omega
      · simp only [hz, hz.ne', not_lt.mpr hz.le, if_false, if_true]
        omega
  change C.card = P.roots.card + 2 * C.countP (fun z => 0 < z.im)
  omega

/-- A regular Laguerre fiber has at most one negative root, counted with
multiplicity. -/
theorem negative_root_count_le_one_of_separable (n : ℕ) (s : ℝ)
    (hsep : (H n s).Separable) : (H n s).roots.countP (· < 0) ≤ 1 := by
  classical
  rw [Multiset.countP_eq_card_filter]
  rw [← Multiset.toFinset_card_of_nodup ((Polynomial.nodup_roots hsep).filter _)]
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Multiset.mem_toFinset, Multiset.mem_filter] at hx hy
  exact negative_roots_unique n s hx.2 hy.2
    ((Polynomial.mem_roots (monic_H n s).ne_zero).mp hx.1)
    ((Polynomial.mem_roots (monic_H n s).ne_zero).mp hy.1)

/-- The exact negative-root count on every interval between consecutive
negative integral parameters. All roots are counted with multiplicity. -/
theorem negative_root_count_eq_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m:ℝ) < s) (hhi : s < 1-(m:ℝ)) :
    (H n s).roots.countP (· < 0) = (n-m) % 2 := by
  classical
  have hreg := isRegularRootParameter_of_negative_interval n m hlo hhi
  have hsep : (H n s).Separable := by
    apply (Polynomial.separable_map Complex.ofRealHom).mp
    simpa only [map_H, Complex.ofRealHom_eq_coe] using separable_H_of_regular_parameter hreg
  have hneg := negative_root_count_le_one_of_separable n s hsep
  have hpos := positive_root_count_eq_negative_interval hm hlo hhi
  have hzero : ∀ x ∈ (H n s).roots, x ≠ 0 := by
    intro x hx he
    subst x
    have hz : (H n (s:ℂ)).IsRoot 0 := by
      have h := ((Polynomial.mem_roots (monic_H n s).ne_zero).mp hx).map (f := Complex.ofRealHom)
      simpa using h
    exact root_ne_zero_of_regular_parameter hreg hz rfl
  have hsplit : (H n s).roots.card =
      (H n s).roots.countP (0 < ·) + (H n s).roots.countP (· < 0) := by
    rw [Multiset.card_eq_countP_add_countP (p := (0 < ·))]
    congr 1
    apply Multiset.countP_congr rfl
    intro x hx
    apply propext
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hzero x hx),
      fun h => not_lt.mpr h.le⟩
  have hcomplex := complex_roots_card_eq_real_add_twice (H n s)
  have hcard : (H n (s:ℂ)).roots.card = n := by
    simpa only [natDegree_H] using (IsAlgClosed.splits (H n (s:ℂ))).natDegree_eq_card_roots.symm
  simp only [map_H, Complex.ofRealHom_eq_coe, hcard] at hcomplex
  omega

end Laguerre
