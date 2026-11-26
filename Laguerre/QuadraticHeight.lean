import Laguerre.Alternating
import Laguerre.ParameterCap

/-!
# The real quadratic block obstruction

At the totally degenerate fiber, dividing every centered root by an
`n`-th root of the parameter gives algebraic integers. This works for any
subset of the roots, even when its trace is only quadratic. A real centered
trace whose square is rational therefore gives a height bound.
-/

namespace Laguerre

open Polynomial Finset MulAction
open scoped Pointwise
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The normalized power of *any* centered subset trace is an algebraic
integer. The trace itself need not be rational. -/
theorem integral_centered_trace_power {ι : Type*} [Fintype ι] {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (x : ι → ℂ)
    (hx : ∀ i, (H n (s : ℂ)).IsRoot (x i)) :
    IsIntegral ℤ ((∑ i, (x i + (s : ℂ)))^n / (s : ℂ)) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) hn
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hu' : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hu
    exact hs' hu.symm
  have huI : IsIntegral ℤ u := IsIntegral.of_pow hn (by rw [hu]; exact isIntegral_natCast (R := ℤ) s)
  have hsu : IsIntegral ℤ ((s : ℂ)/u) := by
    have he : (s : ℂ)/u = u^(n-1) := (div_eq_iff hu').mpr (by
      rw [← hu, ← pow_succ, show n-1+1=n by omega])
    exact he ▸ huI.pow _
  have hnrm (i : ι) : IsIntegral ℤ (x i/u) := by
    apply integral_scaled_root hn (show (s:ℤ) ≠ 0 by exact_mod_cast hs.ne')
      (monic_H n (s:ℤ)) (parameter_dvd_H_sub_X_pow n (s:ℤ))
    · simpa using hu
    · simpa only [← Polynomial.eval_map_algebraMap, map_H, eq_intCast, Int.cast_natCast]
        using (hx i).eq_zero
  have h : IsIntegral ℤ ((∑ i, (x i + (s : ℂ)))/u) := by
    rw [Finset.sum_div]
    exact IsIntegral.sum _ fun i _ => by rw [add_div]; exact (hnrm i).add hsu
  simpa only [div_pow, hu] using h.pow n

private theorem nonnegative_rational_square_real {z : ℂ} {q : ℚ}
    (hq : 0 ≤ q) (hz : z^2 = (q : ℂ)) : z.im = 0 := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im] at hr hi
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  rcases mul_eq_zero.mp (show z.re*z.im = 0 by linarith only [hi, mul_comm z.im z.re]) with h | h
  · rw [h] at hr
    nlinarith [sq_nonneg z.im]
  · exact h

/-- If the centered trace of half the roots has a nonnegative rational
square, the parameter satisfies the bound of Lemma 4.20. -/
theorem half_trace_parameter_bound {b s : ℕ} (hb : 2 ≤ b) (hs : 0 < s)
    (x : Fin b → ℂ) (hinj : Function.Injective x)
    (hx : ∀ i, (H (2*b) (s : ℂ)).IsRoot (x i)) {q : ℚ} (hq : 0 ≤ q)
    (htrace : (∑ i, (x i + (s : ℂ)))^2 = (q : ℂ)) :
    Real.log s < 2*(2*b:ℕ)*Real.log (2*b:ℕ) := by
  classical
  let t := ∑ i, (x i + (s:ℂ))
  change t^2 = (q : ℂ) at htrace
  have hbpos : 0 < b := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlim : (s : ℝ) < ((2*b:ℕ):ℝ)^(2*(2*b)) := by
    by_cases ht : t = 0
    · let S := (univ : Finset (Fin b)).map ⟨x,hinj⟩
      have hS : S.val ≤ (H (2*b) (s : ℂ)).roots := by
        apply (Multiset.le_iff_subset S.nodup).mpr
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show z ∈ S from hz)
        exact (mem_roots (monic_H _ _).ne_zero).mpr (hx i)
      have hsum : S.val.sum + (b : ℂ)*s = 0 := by
        rw [Finset.sum_val]
        change (∑ z ∈ S, id z) + (b:ℂ)*s = 0
        simpa [S, t, Finset.sum_add_distrib, nsmul_eq_mul] using ht
      have hd := successor_dvd_of_zero_centered (n := 2*b) (by omega) hbpos
        (by omega) hS hsum
      have hd' : s+1 ∣ b^(2*b) := by
        simpa only [show 2*b-b=b by omega, Nat.gcd_self, Nat.lcm_self,
          ← pow_succ', show 2*b-1+1=2*b by omega] using hd
      have hslt : s < b^(2*b) := Nat.lt_of_succ_le (Nat.le_of_dvd (pow_pos hbpos _) hd')
      have hh : b ≤ (2*b)^2 := by nlinarith
      have he := hslt.trans_le (Nat.pow_le_pow_left hh (2*b))
      rw [←pow_mul] at he
      exact_mod_cast he
    · have hscaled := integral_centered_trace_power (n := 2*b) (by omega) hs x hx
      change IsIntegral ℤ (t^(2*b)/(s:ℂ)) at hscaled
      rw [pow_mul,htrace] at hscaled
      obtain ⟨k,hk⟩ := hscaled.exists_int_iff_exists_rat.mp
        ⟨q^b/(s:ℚ), by push_cast; rfl⟩
      have hquot : (q : ℝ)^b / s = (k : ℝ) := by exact_mod_cast hk
      have hnq : q ≠ 0 := by
        intro e
        simp [e, ht] at htrace
      have hqp : (0:ℝ) < q := by exact_mod_cast lt_of_le_of_ne hq (Ne.symm hnq)
      have hkpos : (0:ℝ) < k := hquot ▸ div_pos (pow_pos hqp _) hsR
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by exact_mod_cast (show (0:ℤ) < k by exact_mod_cast hkpos))
      have hsle : (s:ℝ) ≤ (q:ℝ)^b := by
        have h := (div_eq_iff hsR.ne').mp hquot
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hsR.le]
      have hbnd := centered_partial_trace (n := 2*b) hbpos (by omega) (s:ℝ) hsR x hinj
        (by simpa using hx)
      change |t.re| < (b:ℝ)*(((2*b:ℕ):ℝ)-b) at hbnd
      have hre := congrArg Complex.re htrace
      simp only [pow_two, Complex.mul_re, nonnegative_rational_square_real hq htrace,
        mul_zero, sub_zero, Complex.ratCast_re] at hre
      have hab : |t.re| < ((2*b:ℕ):ℝ)^2 := by
        push_cast at hbnd ⊢
        nlinarith [sq_pos_of_pos (show (0:ℝ)<b by exact_mod_cast hbpos)]
      have hqbd : (q:ℝ) < (((2*b:ℕ):ℝ)^2)^2 := by
        rw [←hre, ←sq, ←sq_abs]
        exact pow_lt_pow_left₀ hab (abs_nonneg _) (by decide)
      have hpow := pow_lt_pow_left₀ hqbd hqp.le hbpos.ne'
      rw [←pow_mul,←pow_mul] at hpow
      exact hsle.trans_lt (by convert hpow using 1)
  have hlog := Real.log_lt_log hsR hlim
  rw [Real.log_pow] at hlog
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlog

private theorem centered_rootSet_sum {n s : ℕ} (hn : 0 < n) (hf : Irreducible (H n (s:ℚ))) :
    ∑ z : (H n (s:ℚ)).rootSet ℂ, (z.val + (s:ℂ)) = 0 := by
  classical
  let f := H n (s:ℚ)
  have hcard : Fintype.card (f.rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  have hcoeff : (H n (s:ℂ)).nextCoeff = (n:ℂ)*s := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hn), natDegree_H,
      coeff_H_desc n 1 (s:ℂ) (by omega), Nat.choose_one_right, rising_one]
  have hroot : (∑ z : f.rootSet ℂ, z.val) = -((H n (s:ℂ)).nextCoeff) := by
    rw [← Finset.sum_subtype (p := fun z => z ∈ f.rootSet ℂ) ((f.aroots ℂ).toFinset)
      (by simp [rootSet_def]) (fun z : ℂ => z)]
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hf.separable.map)]
    change ((f.aroots ℂ).map id).sum = _
    simp only [Multiset.map_id, Polynomial.aroots, f, map_H, map_natCast]
    rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (monic_H _ _), neg_neg]
  change (∑ z : f.rootSet ℂ, (z.val + (s:ℂ))) = 0
  rw [Finset.sum_add_distrib, hroot, hcoeff, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, neg_add_cancel]

/-- In a real two-block field, the centered block trace has a nonnegative
rational square. The field and the set of roots are those of `RootBlock`. -/
theorem real_block_trace_square {n s : ℕ} (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) (hc : B.count = 2) (hr : B.HasRealEmbedding) :
    ∃ q : ℚ, 0 ≤ q ∧
      (∑ z ∈ B.carrier.toFinite.toFinset, (z.val + (s:ℂ)))^2 = (q:ℂ) := by
  classical
  let f := H n (s:ℚ)
  let A := B.carrier.toFinite.toFinset
  let L := f.SplittingField
  let _ : IsGalois ℚ L := @IsGalois.of_separable_splitting_field _ _ _ _ _ f (IsSplittingField.splittingField f) hf.separable
  let e := Gal.rootsEquivRoots f ℂ
  let φ := IsScalarTower.toAlgHom ℚ L ℂ
  let w (x : f.rootSet ℂ) : L := (e.symm x).val + (s:L)
  have hw (x : f.rootSet ℂ) : φ (w x) = x.val + (s:ℂ) := by
    have h : φ (e.symm x).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    exact (map_add φ _ _).trans (congrArg₂ (· + ·) h (map_natCast φ s))
  have hwg (g : f.Gal) (x : f.rootSet ℂ) : g (w x) = w (g • x) := by
    simp only [w, map_add, map_natCast, Gal.smul_def, e, Equiv.symm_apply_apply]
    rfl
  have hsize : A.card = B.size := B.carrier.ncard_eq_toFinset_card.symm
  have hn : B.size * 2 = n := by
    simpa only [hc, natDegree_H] using B.size_mul_count hf
  have htot : ∑ x, w x = 0 := by
    apply φ.injective
    calc
      φ (∑ x, w x) = ∑ x, φ (w x) := map_sum _ _ _
      _ = ∑ x : f.rootSet ℂ, (x.val + (s:ℂ)) := Finset.sum_congr rfl (fun i _ => hw i)
      _ = φ 0 := by rw [map_zero]; exact centered_rootSet_sum (by have := B.size_ge_two; omega) hf
  let t : L := ∑ i ∈ A, w i
  have hmove (g : f.Gal) :
      g t = ∑ i ∈ A.map (MulAction.toPerm g).toEmbedding, w i := by
    simp only [t,map_sum,Finset.sum_map,Equiv.toEmbedding_apply,MulAction.toPerm_apply,hwg]
  have hset (g : f.Gal) :
      ((A.map (MulAction.toPerm g).toEmbedding : Finset (f.rootSet ℂ)) : Set (f.rootSet ℂ)) =
        g • B.carrier := by
    rw [Finset.coe_map, show (A : Set (f.rootSet ℂ)) = B.carrier by simp [A]]
    rfl
  have heq (g : f.Gal) (hg : g • B.carrier = B.carrier) :
      A.map (MulAction.toPerm g).toEmbedding = A := by
    apply Finset.coe_injective
    rw [hset g,hg]
    simp [A]
  have hfixed : t ∈ B.blockField := by
    apply (IntermediateField.mem_fixedField_iff _ _).2
    intro g hg
    exact (hmove (g : f.Gal)).trans (by rw [heq g (MulAction.mem_stabilizer_iff.mp hg)])
  have hsq (g : f.Gal) : g (t^2) = t^2 := by
    rw [map_pow]
    obtain hg | hd := B.isBlock.smul_eq_or_disjoint g
    · rw [hmove, heq _ hg]
    · have hsub : A.map (MulAction.toPerm g).toEmbedding ⊆ Aᶜ := by
        intro x hx
        rw [Finset.mem_compl]
        intro hx'
        exact Set.disjoint_left.mp hd (by rw [← hset g]; exact hx) (by simpa [A] using hx')
      have hcard : Fintype.card (f.rootSet ℂ) = n := by
        rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
      have he : A.map (MulAction.toPerm g).toEmbedding = Aᶜ :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_compl, Finset.card_map, hcard, hsize]
          omega)
      have hg : g t = -t := by
        rw [hmove g,he]
        have h := Finset.sum_add_sum_compl A w
        rw [htot] at h
        change t + _ = 0 at h
        linear_combination h
      rw [hg,neg_sq]
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (t^2)).mpr hsq
  obtain ⟨σ⟩ := hr
  let y : B.blockField := ⟨t,hfixed⟩
  have he : (algebraMap ℚ B.blockField) q = y^2 := Subtype.ext hq
  have hrq := congrArg σ he
  simp only [map_pow, eq_ratCast, map_ratCast] at hrq
  have hqpos : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q by rw [hrq]; positivity)
  refine ⟨q,hqpos,?_⟩
  have hcomplex := congrArg φ hq
  simpa only [eq_ratCast, map_ratCast, map_pow, t, map_sum, hw, A] using hcomplex.symm

/-- Lemma 4.20 for the actual two-block Galois action. A real embedding of
the setwise stabilizer's fixed field suffices for the uniform parameter bound. -/
theorem real_quadratic_block_height {n s : ℕ} (hs : 0 < s)
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count = 2) (hr : B.HasRealEmbedding) :
    Real.log s < 2*(n:ℝ)*Real.log n := by
  classical
  let A := B.carrier.toFinite.toFinset
  have hcard : A.card = B.size := B.carrier.ncard_eq_toFinset_card.symm
  let e := (Finset.equivFinOfCardEq hcard).symm
  let x (i : Fin B.size) : ℂ := (e i).val.val
  have hxn : Function.Injective x := Subtype.val_injective.comp
    (Subtype.val_injective.comp e.injective)
  have hn : 2*B.size = n := by
    simpa only [hc, Nat.mul_comm, natDegree_H] using B.size_mul_count hf
  have hx (i : Fin B.size) : (H (2*B.size) (s:ℂ)).IsRoot (x i) := by
    have ha := (Polynomial.mem_rootSet.mp (e i).val.property).2
    simpa only [←Polynomial.eval_map_algebraMap, map_H, map_natCast, Polynomial.IsRoot, x, hn] using ha
  obtain ⟨q,hq,ht⟩ := real_block_trace_square hf B hc hr
  have ht' : (∑ i, (x i+(s:ℂ)))^2 = (q:ℂ) := by
    change (∑ i, ((e i).val.val+(s:ℂ)))^2 = _
    rw [e.sum_comp fun i => i.val.val + (s:ℂ)]
    rw [Finset.sum_coe_sort A (fun z => z.val+(s:ℂ))]
    exact ht
  have h := half_trace_parameter_bound B.size_ge_two hs x hxn hx hq ht'
  simpa only [hn] using h

end Laguerre
