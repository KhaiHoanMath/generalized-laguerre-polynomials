import Laguerre.Edges
import Laguerre.IntegralTraces
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The two-cluster congruence for integral subset traces

We compare the leftmost coefficients attaining a Gauss norm in a factorization.
The factors may have algebraic coefficients. This allows a selection of roots
with integral sum even when the selected multiset is not Galois invariant.
-/

namespace Laguerre.TwoCluster

open Polynomial Newton

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

private theorem abs_sub (h : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using h x (-y)

private theorem left_lt_degree {r : ℝ} (hr : 0 < r) {f : K[X]} (hf : f.Monic)
    (hnext : r ≤ v f.nextCoeff) {i : ℕ} (hi : Endpoint v r false f i) :
    i < f.natDegree := by
  have hpos : 0 < f.natDegree := by
    by_contra! h
    have hdeg : f.natDegree = 0 := by omega
    simp [nextCoeff, hdeg] at hnext
    linarith
  apply lt_of_le_of_ne (hi.le_natDegree hr hf.ne_zero)
  rintro rfl
  have hlt := hi.strict (f.natDegree-1) (by simp; omega)
  rw [← hi.attains, weight, weight, ← nextCoeff_of_natDegree_pos hpos,
    hf.coeff_natDegree, map_one, one_mul] at hlt
  have hpow : r ^ f.natDegree = r * r ^ (f.natDegree-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hnext (pow_nonneg hr.le _))) hlt

/-- Local norm inequality for two arbitrary monic factors of a polynomial
congruent to a power of `X` times a linear factor. -/
theorem norm_bound (hna : IsNonarchimedean v) {P F G : K[X]} (hF : F.Monic)
    (hG : G.Monic) (hprod : P = F * G) (hN : 2 ≤ P.natDegree) (A c : K)
    (hA : A ≠ 0) (hAc : A-c ≠ 0) (hA1 : v A ≤ 1) (hAc1 : v (A-c) ≤ 1)
    (m : ℝ) (hsmall : ∀ i < P.natDegree-1, v (P.coeff i) ≤ m)
    (hnear : v (P.nextCoeff+c) ≤ m) (htrace : v (F.nextCoeff+A) ≤ m) :
    max (v A) (v (A-c)) * min (v A) (v (A-c)) ^ (P.natDegree-1) ≤ m := by
  let r := min (v A) (v (A-c))
  let R := max (v A) (v (A-c))
  change R*r^(P.natDegree-1) ≤ m
  have hr : 0 < r := lt_min (v.pos hA) (v.pos hAc)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans hA1
  have hR1 : R ≤ 1 := max_le hA1 hAc1
  have hP : P.Monic := hprod ▸ hF.mul hG
  by_contra! hbad
  have hpow : r ^ (P.natDegree-1) ≤ r := by
    simpa using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ P.natDegree-1 by omega)
  have hmr : m < r := hbad.trans_le <| (mul_le_of_le_one_left (pow_nonneg hr.le _) hR1).trans hpow
  have force (x y : K) (hy : r ≤ v y) (hxy : v (x+y) ≤ m) : r ≤ v x := by
    have hh := abs_sub hna (x+y) x
    simp only [add_sub_cancel_left] at hh
    rcases le_max_iff.mp (hy.trans hh) with hl | hr'
    · linarith
    · exact hr'
  have hnextF := force F.nextCoeff A (min_le_left _ _) htrace
  have hnextsum : P.nextCoeff = F.nextCoeff + G.nextCoeff := by
    rw [hprod, hF.nextCoeff_mul hG]
  have hgerr : v (G.nextCoeff + -(A-c)) ≤ m := by
    rw [show G.nextCoeff + -(A-c) = (P.nextCoeff+c)-(F.nextCoeff+A) by rw [hnextsum]; ring]
    exact (abs_sub hna _ _).trans (max_le hnear htrace)
  have hnextG := force G.nextCoeff (-(A-c)) (by rw [map_neg_eq_map]; exact min_le_right _ _) hgerr
  obtain ⟨i, hi⟩ := exists_endpoint v hr false F hF.ne_zero
  obtain ⟨j, hj⟩ := exists_endpoint v hr false G hG.ne_zero
  have hij : i+j < P.natDegree-1 := by
    have hi' := left_lt_degree hr hF hnextF hi
    have hj' := left_lt_degree hr hG hnextG hj
    rw [hprod, natDegree_mul hF.ne_zero hG.ne_zero]
    omega
  have hep := (hi.mul hna hr hF.ne_zero hG.ne_zero hj).attains
  rw [← hprod] at hep
  have hGauss : P.gaussNorm v r ≤ m := by
    rw [← hep]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hr.le hr1)).trans (hsmall _ hij)
  have hunder : R ≤ max r (v c) := by
    rcases le_total (v A) (v (A-c)) with h | h
    · simpa [r, R, min_eq_left h, max_eq_right h] using abs_sub hna A c
    · have ht := hna (A-c) c
      simpa [r, R, min_eq_right h, max_eq_left h] using ht
  have hc := abs_sub hna (P.nextCoeff+c) P.nextCoeff
  simp only [add_sub_cancel_left] at hc
  have hR : R ≤ max r (v P.nextCoeff) := hunder.trans (max_le (le_max_left _ _) <|
    hc.trans (max_le (hnear.trans (hmr.le.trans (le_max_left _ _))) (le_max_right _ _)))
  have htop := P.le_gaussNorm v hr.le P.natDegree
  rw [hP.coeff_natDegree, map_one, one_mul] at htop
  have hprev := P.le_gaussNorm v hr.le (P.natDegree-1)
  rw [← P.nextCoeff_of_natDegree_pos (by omega)] at hprev
  have hh := mul_le_mul_of_nonneg_right hR (pow_nonneg hr.le (P.natDegree-1))
  have hmax := max_mul_of_nonneg r (v P.nextCoeff) (pow_nonneg hr.le (P.natDegree-1))
  have htop' : r * r^(P.natDegree-1) ≤ P.gaussNorm v r := by
    rw [← pow_succ', show P.natDegree-1+1 = P.natDegree by omega]
    exact htop
  exact (not_lt_of_ge ((hh.trans_eq hmax).trans ((max_le htop' hprev).trans hGauss))) hbad


private theorem subsetTrace_root {s : Multiset K} {z : K} (hz : (subsetTracePoly s).IsRoot z) :
    ∃ t ≤ s, t.sum = z := by
  simp only [IsRoot, subsetTracePoly, eval_multiset_prod, Multiset.map_map,
    Multiset.prod_eq_zero_iff, Multiset.mem_map, Function.comp_apply, eval_sub,
    eval_X, eval_C, sub_eq_zero, Multiset.mem_powerset] at hz
  obtain ⟨t, ht, e⟩ := hz
  exact ⟨t, ht, e.symm⟩

private theorem padic_bound {P : ℤ[X]} (hP : P.Monic) (hN : 2 ≤ P.natDegree)
    {M : ℕ} {A c τ : ℤ} (hA : A ≠ 0) (hAc : A-c ≠ 0)
    (hsmall : ∀ i < P.natDegree-1, (M : ℤ) ∣ P.coeff i)
    (hnext : (M : ℤ) ∣ P.nextCoeff+c) (hτ : (M : ℤ) ∣ A-τ)
    (htr : (integralSubsetTrace P.natDegree P).IsRoot τ) (p : ℕ) [Fact p.Prime] :
    max ‖(A : PadicAlgCl p)‖ ‖((A-c : ℤ) : PadicAlgCl p)‖ *
      min ‖(A : PadicAlgCl p)‖ ‖((A-c : ℤ) : PadicAlgCl p)‖ ^ (P.natDegree-1) ≤
      ‖(M : PadicAlgCl p)‖ := by
  classical
  let K := PadicAlgCl p
  let φ := Int.castRingHom K
  let Q := P.map φ
  let v := NormedField.toAbsoluteValue K
  have hna : IsNonarchimedean v := PadicAlgCl.isNonarchimedean p
  have hm : Q.Monic := hP.map φ
  have hdeg : Q.natDegree = P.natDegree := hP.natDegree_map _
  have hs : Q.Splits := IsAlgClosed.splits Q
  have hz := htr.map (f := φ)
  rw [map_integralSubsetTrace, ← hdeg, integralSubsetTrace_eq_roots Q hm hs] at hz
  obtain ⟨S, hS, hsum⟩ := subsetTrace_root hz
  let f (s : Multiset K) : K[X] := (s.map (fun z => X-C z)).prod
  have hmon (s : Multiset K) : (f s).Monic :=
    monic_multiset_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)
  have hprod : Q = f S * f (Q.roots-S) := by
    rw [hs.eq_prod_roots_of_monic hm]
    conv_lhs => rw [← Multiset.sub_add_cancel hS, add_comm, Multiset.map_add, Multiset.prod_add]
    change f S * f (Q.roots - S) = _
    rw [← hs.eq_prod_roots_of_monic hm]
  have hdiv (a : ℤ) (ha : (M:ℤ) ∣ a) : v (φ a) ≤ v (M:K) := by
    obtain ⟨k, rfl⟩ := ha
    simp only [map_mul, map_natCast]
    exact mul_le_of_le_one_right (v.nonneg _) (hna.apply_intCast_le_one (n := k))
  have hone (a : ℤ) : v (φ a) ≤ 1 := hna.apply_intCast_le_one (n := a)
  have hn : Q.nextCoeff = φ P.nextCoeff := nextCoeff_map_of_monic _ hP
  have ht := norm_bound (v := v) hna (hmon S) (hmon _) hprod (hdeg ▸ hN)
    (φ A) (φ c) (by change (A : K) ≠ 0; exact_mod_cast hA)
    (by rw [← map_sub]; change ((A-c : ℤ) : K) ≠ 0; exact_mod_cast hAc)
    (hone A)
    (by rw [← map_sub]; exact hone (A-c)) (v (M:K))
    (fun i hi => by simpa only [Q, coeff_map] using hdiv _ (hsmall i (hdeg ▸ hi)))
    (by rw [hn, ← map_add]; exact hdiv _ hnext)
    (by rw [show (f S).nextCoeff = -S.sum from multiset_prod_X_sub_C_nextCoeff _, hsum,
            neg_add_eq_sub, ← map_sub]; exact hdiv _ hτ)
  rw [← map_sub, hdeg] at ht
  exact ht

private theorem padic_nat_norm (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : a ≠ 0) :
    ‖(a : PadicAlgCl p)‖ = (p : ℝ) ^ (-(a.factorization p : ℤ)) := by
  have hc : (a : PadicAlgCl p) = ((a : ℚ_[p]) : PadicAlgCl p) := by
    simp
  rw [hc, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha),
      Padic.valuation_natCast, Nat.factorization_def _ hp.out]

private theorem dvd_of_padic_bounds {M a b k : ℕ} (hM : M ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime],
      max ‖(a : PadicAlgCl p)‖ ‖(b : PadicAlgCl p)‖ *
      min ‖(a : PadicAlgCl p)‖ ‖(b : PadicAlgCl p)‖ ^ k ≤ ‖(M : PadicAlgCl p)‖) :
    M ∣ a.gcd b * (a.lcm b)^k := by
  have hg := Nat.gcd_ne_zero_left (n := b) ha
  have hl := Nat.lcm_ne_zero ha hb
  have ht := mul_ne_zero hg (pow_ne_zero k hl)
  apply (Nat.factorization_prime_le_iff_dvd hM ht).mp
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let q (e : ℕ) : ℝ := (p:ℝ) ^ (-(e:ℤ))
  have hq : StrictAnti q := by
    intro x y hxy
    apply zpow_lt_zpow_right₀ (by exact_mod_cast hp.one_lt)
    exact neg_lt_neg (by exact_mod_cast hxy)
  have norm_eq (e : ℕ) (he : e ≠ 0) : ‖(e : PadicAlgCl p)‖ = q (e.factorization p) :=
    padic_nat_norm _ he
  have hn_g : ‖(a.gcd b : PadicAlgCl p)‖ = max ‖(a : PadicAlgCl p)‖ ‖(b : PadicAlgCl p)‖ := by
    rw [norm_eq _ hg, norm_eq _ ha, norm_eq _ hb, Nat.factorization_gcd ha hb, Finsupp.inf_apply]
    exact hq.antitone.map_min
  have hn_l : ‖(a.lcm b : PadicAlgCl p)‖ = min ‖(a : PadicAlgCl p)‖ ‖(b : PadicAlgCl p)‖ := by
    rw [norm_eq _ hl, norm_eq _ ha, norm_eq _ hb, Nat.factorization_lcm ha hb, Finsupp.sup_apply]
    exact hq.antitone.map_max
  apply hq.le_iff_ge.mp
  rw [← norm_eq _ ht, ← norm_eq _ hM, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hn_g, hn_l]
  exact h p


/-- The full two-cluster congruence (Lemma 2.3). The chosen root multiset
may have repetitions, and its sum is the only quantity required to be an
integer. The ambient field may be any characteristic-zero splitting field. -/
theorem subset_trace_dvd [CharZero K] {P : ℤ[X]} (hP : P.Monic)
    (hN : 2 ≤ P.natDegree) {M : ℕ} (hM : M ≠ 0) {A c τ : ℤ}
    (hmod : P.map (Int.castRingHom (ZMod M)) =
      X^(P.natDegree-1) * (X-C (c : ZMod M)))
    (hA : A ≠ 0) (hAc : A-c ≠ 0) (hτ : τ ≡ A [ZMOD (M : ℤ)])
    (hs : (P.map (Int.castRingHom K)).Splits)
    {S : Multiset K} (hS : S ≤ (P.map (Int.castRingHom K)).roots) (hsum : S.sum = (τ : K)) :
    M ∣ A.natAbs.gcd (A-c).natAbs * (A.natAbs.lcm (A-c).natAbs)^(P.natDegree-1) := by
  let φ := Int.castRingHom K
  have htr : (integralSubsetTrace P.natDegree P).IsRoot τ := by
    apply (isRoot_map_iff (f := φ) Int.cast_injective).mp
    rw [map_integralSubsetTrace, ← hP.natDegree_map φ,
        integralSubsetTrace_eq_roots _ (hP.map φ) hs]
    change (subsetTracePoly (P.map φ).roots).IsRoot (τ : K)
    rw [← hsum]
    exact isRoot_subsetTracePoly hS
  have below (i) (hi : i < P.natDegree-1) : (M : ℤ) ∣ P.coeff i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he := congrArg (fun Q => Q.coeff i) hmod
    simpa only [coeff_map, Int.coe_castRingHom, coeff_X_pow_mul', if_neg (not_le.mpr hi)] using he
  have top : (M : ℤ) ∣ P.nextCoeff+c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he := congrArg (fun Q => Q.coeff (P.natDegree-1)) hmod
    simp only [coeff_map, Int.coe_castRingHom, coeff_X_pow_mul', le_refl, if_true,
      Nat.sub_self, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at he
    rw [Int.cast_add, nextCoeff_of_natDegree_pos (by omega), he, neg_add_cancel]
  apply dvd_of_padic_bounds hM (Int.natAbs_ne_zero.mpr hA) (Int.natAbs_ne_zero.mpr hAc)
  intro p hp
  simp only [norm_natAbs]
  exact padic_bound hP hN hA hAc below top (Int.modEq_iff_dvd.mp hτ) htr p

end Laguerre.TwoCluster
