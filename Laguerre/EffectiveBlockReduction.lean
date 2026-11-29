import Laguerre.EffectiveSubpowerBlocks
import Laguerre.EffectiveCubeProgressions
import Laguerre.FixedLogarithmImaginaryReduction

/-! Explicit many-block and pair-block reductions. The only analytic input
is the displayed numerical theta estimate; the eight-logarithm theorem
remains an explicit reusable parameter in the generic statements. -/

namespace Laguerre.EffectiveCutoff
open Real Polynomial Finset MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem no_pair_block_of_finite_progression {K n s : ℕ}
    (hK : ∀ k : ℕ,K≤k→∀ d∈Icc 1 6,∀ A : ℕ,
      (k : ℝ)^(5/2 : ℝ)≤A→A.Coprime d→
        ∃ j<k,∃ p : ℕ,p.Prime ∧ 13*k<p ∧ p∣A+d*j ∧
          ¬3∣(A+d*j).factorization p)
    (hn : max 144 (12*K)≤n)
    (hgrowth : 6*(n : ℝ)^(5/2 : ℝ)≤(n : ℝ)^3/(10*Real.log n))
    (hs : 0<s) (hslarge : (n : ℝ)^3/(10*Real.log n)<s)
    (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ)))
    (hB : B.size=2) : False := by
  have hn144 : 144≤n := (le_max_left _ _).trans hn
  have hnK : 12*K≤n := (le_max_right _ _).trans hn
  let k := n/12
  have hk : 1≤k := by dsimp [k]; omega
  have hkK : K≤k := by dsimp [k]; omega
  have h12k : 12*k≤n := Nat.mul_div_le n 12
  have hn13 : n≤13*k := by
    have hrem := Nat.mod_lt n (by decide : 0<12)
    have hsplit := Nat.mod_add_div n 12
    dsimp [k] at *
    omega
  let A := s+(n+3-6*k)
  have hA : 0<A := by dsimp [A]; omega
  have hsA : s<A := by dsimp [A]; omega
  let g := A.gcd 6
  let d := 6/g
  let A' := A/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right A (by decide)
  have hg6 : g≤6 := Nat.gcd_le_right A (by decide)
  have hgA : g∣A := Nat.gcd_dvd_left A 6
  have hgdiv6 : g∣6 := Nat.gcd_dvd_right A 6
  have hd : 0<d := Nat.div_pos hg6 hg
  have hd6 : d≤6 := Nat.div_le_self 6 g
  have hA' : 0<A' := Nat.div_pos (Nat.le_of_dvd hA hgA) hg
  have hAd : A'.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hgA' : g*A'=A := Nat.mul_div_cancel' hgA
  have hgd : g*d=6 := Nat.mul_div_cancel' hgdiv6
  have hAscale : (k:ℝ)^(5/2:ℝ)≤A' := by
    have h6A : s<6*A' := by
      have hm := Nat.mul_le_mul_right A' hg6
      rw [hgA'] at hm
      omega
    have h6A' : (s:ℝ)<6*(A':ℝ) := by exact_mod_cast h6A
    have hkN : (k:ℝ)≤n := by exact_mod_cast Nat.div_le_self n 12
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) k) hkN (by norm_num : (0:ℝ)≤5/2)
    linarith
  obtain ⟨j,hjk,p,hp,hp13,hpnode,hpbad⟩ := hK k hkK d
    (Finset.mem_Icc.mpr ⟨hd,hd6⟩) A' hAscale hAd
  have hnp : n<p := hn13.trans_lt hp13
  let t := k-1-j
  have ht : t<k := by dsimp [t]; omega
  have hwidth : 3*(1+2*t)≤n := by omega
  have hnodeeq : s+(n-3*(1+2*t))=g*(A'+d*j) := by
    calc
      _ = A+6*j := by dsimp [A,t]; omega
      _ = g*A'+(g*d)*j := by rw [hgA',hgd]
      _ = _ := by ring
  have hlocal : 3∣(s+(n-3*(1+2*t))).factorization p :=
    B.three_dvd_pair_progression_factorization hf hB hp hnp hs hwidth
      (by rw [hnodeeq]; exact dvd_mul_of_dvd_right hpnode g)
  have hval : (s+(n-3*(1+2*t))).factorization p=(A'+d*j).factorization p := by
    rw [hnodeeq,Nat.factorization_mul hg.ne' (by omega : A'+d*j≠0),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt (hg6.trans_lt (by omega : 6<p)),zero_add]
  exact hpbad (hval ▸ hlocal)


def pairBlockCutoff : ℕ :=
  max (max 144 (12*roughCubeCutoff 6 13)) (logPowerThreshold 60 1 2)

/-- The pair-block exclusion with a completely natural numerical cutoff. -/
theorem no_pair_block_explicit {n s : ℕ} (hn : pairBlockCutoff≤n)
    (hs : 0<s) (hslarge : (n : ℝ)^3/(10*Real.log n)<s)
    (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ))) :
    B.size≠2 := by
  have hfinite := (le_max_left _ _).trans hn
  have hslow := constant_log_pow_lt_rpow_of_threshold 60 1 2 n (by decide)
    ((le_max_right _ _).trans hn)
  norm_num only [pow_one,Nat.cast_ofNat] at hslow
  have hn144 : 144≤n := (le_max_left _ _).trans hfinite
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n from (by decide : 0<144).trans_le hn144)
  have hlog : 0<Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n from (by decide : 1<144).trans_le hn144))
  have hgrowth : 6*(n : ℝ)^(5/2 : ℝ)≤(n : ℝ)^3/(10*Real.log n) := by
    apply (le_div_iff₀ (by positivity : 0<10*Real.log n)).mpr
    calc
      6*(n : ℝ)^(5/2 : ℝ)*(10*Real.log n)=(n : ℝ)^(5/2 : ℝ)*(60*Real.log n) := by ring
      _ ≤ (n : ℝ)^(5/2 : ℝ)*(n : ℝ)^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_left hslow.le (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ)^3 := by rw [←Real.rpow_add hn0]; norm_num
  apply no_pair_block_of_finite_progression (K:=roughCubeCutoff 6 13)
    (fun k hk d hd A hA hAd => rough_prime_non_cube_explicit
      (by decide : 0<13) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hk hA hAd)
    hfinite hgrowth hs hslarge hf B

def manyBlocksHeightCutoff (T C : ℕ) : ℕ :=
  max (widthPrimeCutoff T) (logPowerThreshold (blockHeightConstantFor C) 9 1)

/-- Explicit height cap for a block of size and count at least three. -/
theorem many_blocks_height_explicit {T C n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hn : manyBlocksHeightCutoff T C≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ))) (B : RootBlock (H n (s : ℚ)))
    (hb : 3≤B.size) (hbn : 3*B.size≤n) :
    Real.log s≤(blockHeightConstantFor C : ℝ)*(Real.log n)^9 := by
  have hwidth := (le_max_left _ _).trans hn
  obtain ⟨hn1000,hthird,_⟩ := width_prime_cutoff_bounds hwidth
  have hlog := (theta_error_le_thousandth hθ (hthird.trans (Nat.div_le_self n 3))).1
  have hdegree := constant_log_pow_lt_rpow_of_threshold (blockHeightConstantFor C) 9 1 n
    (by decide) ((le_max_right _ _).trans hn)
  norm_num only [Nat.cast_one,one_div_one,Real.rpow_one] at hdegree
  have hbudget := blockHeightPrimes_selection_budget_explicit hθ hwidth
  clear hn hwidth hthird
  have hc : 3≤B.count := by
    have h := B.size_mul_count hf
    rw [natDegree_H] at h
    have hsize := B.size_ge_two
    nlinarith
  obtain ⟨W⟩ := B.blockHeightWitness_of_prime_budget (by omega) hs hf hb hc hbudget
  exact W.parameter_log_bound_of_eight hC hEight hs (by linarith) hdegree

def twoBlockCutoff (T C : ℕ) : ℕ :=
  max (max (manyBlocksHeightCutoff T C) pairBlockCutoff)
    (max (subpowerBlockCutoff T) (galoisComparisonThreshold (blockHeightConstantFor C)))

/-- Every remaining nontrivial block above the cubic parameter range has
exactly two translates and parameter logarithm greater than `sqrt n`. -/
theorem two_block_reduction_explicit {T C n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hn : twoBlockCutoff T C≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ)))
    (hlarge : (n : ℝ)^3/(10*Real.log n)<s) (B : RootBlock (H n (s : ℚ))) :
    B.count=2 ∧ Real.sqrt n<Real.log s := by
  have hleft := (le_max_left _ _).trans hn
  have hright := (le_max_right _ _).trans hn
  have hheightcap := many_blocks_height_explicit hθ hC hEight
    ((le_max_left _ _).trans hleft) hs hf B
  have hpairs := no_pair_block_explicit ((le_max_right _ _).trans hleft) hs hlarge hf B
  have hsub := no_subpower_block_explicit hθ ((le_max_left _ _).trans hright) hlarge
  have bounds := alternatingComparisons_of_threshold (blockHeightConstantFor C)
    ((le_max_right _ _).trans hright)
  clear hn hleft hright
  have hns := bounds.cubic_large.trans hlarge
  have hheight : (n : ℝ)^(101/200 : ℝ)≤Real.log ((s : ℝ)+n)/Real.log n :=
    le_of_not_gt (fun hsp => hsub hsp hf ⟨B⟩)
  have hsum : (n : ℝ)^(101/200 : ℝ)*Real.log n≤Real.log ((s : ℝ)+n) :=
    (le_div_iff₀ bounds.log_pos).mp hheight
  have hs' : (0 : ℝ)<s := by exact_mod_cast hs
  have hlog2 : Real.log ((s : ℝ)+n)≤Real.log 2+Real.log s := by
    rw [←Real.log_mul (by norm_num) hs'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlow : Real.sqrt n<Real.log s := by linarith [bounds.subpower_lower]
  refine ⟨?_,hlow⟩
  have hcount := B.count_ge_two hf
  have hsize := B.size_ge_two
  by_contra htwo
  have hab : B.size*B.count=n := by simpa only [natDegree_H] using B.size_mul_count hf
  have htriple : 3*B.size≤n := by
    calc
      _ ≤ B.count*B.size := Nat.mul_le_mul_right _ (by omega)
      _ = n := (Nat.mul_comm _ _).trans hab
  exact (not_lt_of_ge ((hheightcap (by omega) htriple).trans bounds.logarithmic_cap.le)) hlow

end Laguerre.EffectiveCutoff
