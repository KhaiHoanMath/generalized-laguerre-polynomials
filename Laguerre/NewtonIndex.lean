import Laguerre.Groups
import Laguerre.Edges
import Laguerre.Traces
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.GroupTheory.Coset.Card

/-!
# Base change and the Newton index

A base extension restricts the Galois group of a polynomial to a subgroup.
A nontrivial face of a split Newton polygon supplies a root of the
corresponding absolute value.
-/

namespace Laguerre.Newton

open Polynomial

/-- The Galois group after any base field extension embeds into the original
Galois group. In particular its order divides the original order. -/
theorem gal_card_map_dvd {F L : Type*} [Field F] [Field L] [Algebra F L] (P : F[X]) :
    Nat.card (P.map (algebraMap F L)).Gal ∣ Nat.card P.Gal := by
  classical
  let Q := P.map (algebraMap F L)
  let E := Q.SplittingField
  let : Fact ((P.map (algebraMap F E)).Splits) := ⟨by
    rw [IsScalarTower.algebraMap_eq F L E, ← Polynomial.map_map]
    exact SplittingField.splits Q⟩
  let ρ : Q.Gal →* P.Gal := (Gal.restrict P E).comp (AlgEquiv.restrictScalarsHom F)
  apply Subgroup.card_dvd_of_injective ρ
  rw [injective_iff_map_eq_one]
  intro σ hσ
  ext (x hx)
  have hx' : x ∈ P.rootSet E := by
    change _ ∈ (P.aroots E).toFinset
    rw [← P.aroots_map E L]
    exact hx
  have he := Gal.restrict_smul (σ.restrictScalars F) (⟨x,hx'⟩ : P.rootSet E)
  change ((ρ σ • (⟨x,hx'⟩ : P.rootSet E) : P.rootSet E) : E) = σ x at he
  rw [hσ, one_smul] at he
  exact he.symm

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {r : ℝ}

private theorem linear_unique {x : K} (hr : 0 < r) (hx : v x ≠ r) :
    ∃ k, Endpoint v r false (X-C x) k ∧ Endpoint v r true (X-C x) k := by
  let f : K[X] := X-C x
  have wt0 : weight v r f 0 = v x := by simp [weight, f]
  have wt1 : weight v r f 1 = r := by simp [weight, f]
  have other (k : ℕ) (hk : 1 < k) : weight v r f k = 0 := by
    simp [weight, coeff_eq_zero_of_natDegree_lt (p := f) (by simpa [f] using hk)]
  have norm_eq : f.gaussNorm v r = max (v x) r := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := f.exists_eq_gaussNorm v r
      change _ = weight v r f k at hk
      rw [hk]
      rcases k with _ | (_ | k)
      · rw [wt0]; exact le_max_left _ _
      · rw [wt1]; exact le_max_right _ _
      · rw [other _ (by omega)]; exact hr.le.trans (le_max_right _ _)
    · apply max_le
      · rw [← wt0]; exact f.le_gaussNorm v hr.le 0
      · exact wt1.symm.le.trans (f.le_gaussNorm v hr.le 1)
  rcases lt_or_gt_of_ne hx with h | h
  · have he : f.gaussNorm v r = r := norm_eq.trans (max_eq_right h.le)
    refine ⟨1, ⟨wt1.trans he.symm, ?_⟩, ⟨wt1.trans he.symm, ?_⟩⟩
    · intro k hk
      change k < 1 at hk
      rw [show k=0 by omega, ← show f=X-C x from rfl, wt0, he]
      exact h
    · intro k hk
      change 1 < k at hk
      rw [← show f=X-C x from rfl, other k hk, he]
      exact hr
  · have he : f.gaussNorm v r = v x := norm_eq.trans (max_eq_left h.le)
    refine ⟨0, ⟨wt0.trans he.symm, ?_⟩, ⟨wt0.trans he.symm, ?_⟩⟩
    · intro k hk; change k < 0 at hk; omega
    · intro k hk
      change 0 < k at hk
      rw [← show f=X-C x from rfl, he]
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h1 | h1
      · rw [← h1, wt1]; exact h
      · rw [other k (by omega)]; exact hr.trans h

/-- A nontrivial face of a split monic polynomial contains a root of exactly
the indicated absolute value. Roots are counted with multiplicity. -/
theorem root_of_face (hna : IsNonarchimedean v) (hr : 0 < r)
    {P : K[X]} (hm : P.Monic) (hs : P.Splits) {i j : ℕ} (hij : i ≠ j)
    (hi : Endpoint v r false P i) (hj : Endpoint v r true P j) :
    ∃ x ∈ P.roots, v x = r := by
  by_contra! h
  let f (S : Multiset K) := (S.map fun x => X-C x).prod
  have mon (S : Multiset K) : (f S).Monic :=
    monic_multiset_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
  have common (S : Multiset K) (hS : ∀ z ∈ S, v z ≠ r) :
      ∃ k, Endpoint v r false (f S) k ∧ Endpoint v r true (f S) k := by
    induction S using Multiset.induction with
    | empty =>
      obtain ⟨a, ha⟩ := exists_endpoint v hr false (f 0) (mon _).ne_zero
      obtain ⟨b, hb⟩ := exists_endpoint v hr true (f 0) (mon _).ne_zero
      have ha0 := ha.le_natDegree hr (mon _).ne_zero
      have hb0 := hb.le_natDegree hr (mon _).ne_zero
      simp [f] at ha0 hb0
      exact ⟨_, ha, (by simpa [ha0,hb0] using hb)⟩
    | cons x S ih =>
      obtain ⟨a,ha,ha'⟩ := linear_unique hr (hS x (by simp))
      obtain ⟨b,hb,hb'⟩ := ih (fun z hz => hS z (by simp [hz]))
      have hmap : f (x ::ₘ S) = (X-C x)*f S := by simp [f]
      rw [hmap]
      exact ⟨a+b, ha.mul hna hr (X_sub_C_ne_zero x) (mon _).ne_zero hb,
        ha'.mul hna hr (X_sub_C_ne_zero x) (mon _).ne_zero hb'⟩
  obtain ⟨k, hl, hR⟩ := common P.roots h
  have he : P = f P.roots := hs.eq_prod_roots_of_monic hm
  rw [← he] at hl hR
  exact hij ((hi.unique hl).trans (hR.unique hj))


private theorem degree_dvd_gal_of_factor {L : Type*} [Field L] {f Q : L[X]}
    (hf : Irreducible f) (hQ : Q.Separable) (hdvd : f ∣ Q) : f.natDegree ∣ Nat.card Q.Gal := by
  let φ := algebraMap L Q.SplittingField
  have hmap : f.map φ ∣ Q.map φ := map_dvd φ hdvd
  have hs := (SplittingField.splits Q).of_dvd (map_ne_zero hQ.ne_zero) hmap
  rw [Gal.card_of_separable hQ]
  exact hf.natDegree_dvd_finrank hs

/-- If a root has `p`-adic norm of valuation `e/w`, the denominator in
lowest terms divides the order of the global Galois group. -/
theorem padic_root_denominator {p : ℕ} [hp : Fact p.Prime] {P : ℚ[X]}
    (hP : P.Separable) {x : PadicAlgCl p}
    (hx : aeval x (P.map (algebraMap ℚ ℚ_[p])) = 0) {w e : ℕ} (hw : 0 < w)
    (habs : ‖x‖ ^ w = (p:ℝ)^(-(e:ℤ))) : w ∣ e * Nat.card P.Gal := by
  let Q := P.map (algebraMap ℚ ℚ_[p])
  let f := minpoly ℚ_[p] x
  let d := f.natDegree
  let b := f.coeff 0
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hw.ne'] at habs
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).ne' habs.symm
  have hb : b ≠ 0 := minpoly.coeff_zero_ne_zero hi hx0
  have hd : d ≠ 0 := (minpoly.natDegree_pos hi).ne'
  have eqnorm : ‖x‖ = ‖b‖ ^ (1/(d:ℝ)) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  have hpow : ‖x‖ ^ d = (p:ℝ)^(-b.valuation) := by
    rw [eqnorm, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hd,
      Padic.norm_eq_zpow_neg_valuation hb]
  have heq : ((p:ℝ)^(-(e:ℤ)))^d = ((p:ℝ)^(-b.valuation))^w := by
    rw [← habs, ← hpow, ← pow_mul, ← pow_mul, Nat.mul_comm w d]
  have exp_eq : (-(e:ℤ))*(d:ℤ) = -b.valuation*(w:ℤ) := by
    apply (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : 1 < (p:ℝ))).injective
    simpa only [zpow_mul, zpow_natCast] using heq
  have hden : w ∣ e*d :=
    Int.natCast_dvd_natCast.mp ⟨b.valuation, by push_cast; linear_combination -exp_eq⟩
  have hfd : f ∣ Q := minpoly.dvd ℚ_[p] x hx
  have hQS : Q.Separable := hP.map
  have hsize : d ∣ Nat.card Q.Gal := degree_dvd_gal_of_factor (minpoly.irreducible hi) hQS hfd
  exact hden.trans (Nat.mul_dvd_mul_left e (hsize.trans (gal_card_map_dvd (L := ℚ_[p]) P)))


private theorem local_nat_norm (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : a ≠ 0) :
    ‖(a : PadicAlgCl p)‖ = (p : ℝ) ^ (-(a.factorization p : ℤ)) := by
  have hc : (a : PadicAlgCl p) = ((a : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [hc, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha),
    Padic.valuation_natCast, Nat.factorization_def _ hp.out]

/-- If `p>n` divides `s+j` with exponent `e`, the Galois group of the actual
Laguerre polynomial has order divisible by the reduced denominator of
`e/(n-j)`. The conclusion does not require irreducibility. -/
theorem node_degree_dvd_galois_order {n s p j : ℕ} (hp : p.Prime) (hnp : n < p)
    (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j) :
    n-j ∣ (s+j).factorization p * Nat.card (H n (s:ℚ)).Gal := by
  let : Fact p.Prime := ⟨hp⟩
  let K := PadicAlgCl p
  let v := NormedField.toAbsoluteValue K
  let P := H n (s:K)
  let e := (s+j).factorization p
  let w := n-j
  let m : ℝ := (p:ℝ)^(-(e:ℤ))
  let r : ℝ := m^(w:ℝ)⁻¹
  have hw : 0 < w := Nat.sub_pos_of_lt hj
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) hnode
  have hpp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hm : 0 < m := zpow_pos (by positivity) _
  have hm1 : m < 1 := zpow_lt_one_of_neg₀ hpp (by exact_mod_cast neg_lt_zero.mpr (by exact_mod_cast he : 0 < (e:ℤ)))
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  have hr1 : r < 1 := Real.rpow_lt_one hm.le hm1 (by positivity)
  have heqm : r^w = m := Real.rpow_inv_natCast_pow hm.le hw.ne'
  have hn' : P.natDegree = n := natDegree_H _ _
  have wtn (i : ℕ) (hi : i ≤ n) :
      weight v r P i = (if i<w then m else 1)*r^i := by
    let a := (H n s).coeff i
    have hpos : 0 < a := by
      change 0 < (H n s).coeff i
      rw [coeff_H, Nat.cast_id]
      apply Nat.mul_pos (Nat.choose_pos hi)
      induction n-i with
      | zero => simp
      | succ k ih => rw [rising_succ, Nat.cast_id]; exact Nat.mul_pos ih (by omega)
    have hc : P.coeff i = (a:K) := by
      have hh := congrArg (fun q => q.coeff i) (map_H (Nat.castRingHom K) n s)
      simp only [coeff_map] at hh
      exact hh.symm
    rw [weight, hc]
    change ‖(a : K)‖ * r^i = _
    rw [local_nat_norm _ hpos.ne', show a.factorization p = if i<w then e else 0 from
      coeff_factorization_at_node hp hnp hs hj hnode hi]
    split_ifs <;> simp [m]
  have wt0 : weight v r P 0 = m := by simp [wtn 0 (by omega), hw]
  have wtw : weight v r P w = m := by
    rw [wtn w (Nat.sub_le _ _), if_neg (lt_irrefl _), one_mul, heqm]
  have above (i) (hi : w < i) : weight v r P i < m := by
    by_cases h : i ≤ n
    · rw [wtn i h, if_neg (by omega), one_mul, ← heqm]
      exact pow_lt_pow_right_of_lt_one₀ hr hr1 hi
    · rw [weight, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), map_zero, zero_mul]
      exact hm
  have hgauss : P.gaussNorm v r = m := by
    refine le_antisymm ?_ (wt0.symm.le.trans (P.le_gaussNorm v hr.le 0))
    obtain ⟨i,hi⟩ := P.exists_eq_gaussNorm v r
    change _ = weight v r P i at hi
    rw [hi]
    rcases lt_trichotomy i w with il | il | il
    · rw [wtn i (by dsimp [w] at il; omega), if_pos il]
      exact mul_le_of_le_one_right hm.le (pow_le_one₀ hr.le hr1.le)
    · simpa [il] using wtw.le
    · exact (above i il).le
  have left : Endpoint v r false P 0 := ⟨wt0.trans hgauss.symm, fun k hk => by
    change k < 0 at hk; omega⟩
  have right : Endpoint v r true P w := ⟨wtw.trans hgauss.symm, fun k hk => by
    rw [hgauss]; exact above k hk⟩
  obtain ⟨x,hx,hnorm⟩ := root_of_face (PadicAlgCl.isNonarchimedean p) hr
    (monic_H _ _) (IsAlgClosed.splits P) hw.ne left right
  have hP : (H n (s:ℚ)).Separable := by
    apply (nodup_aroots_iff_of_splits (K := ℂ) (monic_H _ _).ne_zero (IsAlgClosed.splits _)).mp
    simpa [aroots_def] using nodup_roots_H n (s:ℝ) (by exact_mod_cast hs)
  apply padic_root_denominator hP (x := x) _ hw
  · change v x ^ w = m
    rw [hnorm, heqm]
  · rw [← eval_map_algebraMap]
    simpa only [map_H, map_natCast] using ((mem_roots (monic_H _ _).ne_zero).mp hx).eq_zero

/-- A prime `q>n/2` dividing a Newton denominator produces a single
`q`-cycle in the global action on the Laguerre roots. -/
theorem node_prime_galois_cycle {n s p j q : ℕ} (hp : p.Prime) (hnp : n < p)
    (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j) (hq : q.Prime) (hqbig : n < 2*q)
    (hwidth : q ∣ n-j) (hval : ¬ q ∣ (s+j).factorization p) : HasGaloisCycle (H n (s:ℚ)) q := by
  apply hasGaloisCycle_of_dvd_card _ hq (by simpa using hqbig)
  exact (hq.dvd_mul.mp (hwidth.trans (node_degree_dvd_galois_order hp hnp hs hj hnode))).resolve_left hval

end Laguerre.Newton
