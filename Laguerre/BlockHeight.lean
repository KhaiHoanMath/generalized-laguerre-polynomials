import Laguerre.BlockHeightLogForm
import Laguerre.FixedRationalLogarithms

/-!
# The many-block parameter bound from rational logarithmic forms

The actual block action supplies the arithmetic witness, the audited PNT
supplies its uniform degree cutoff, and the finite logarithmic-form
calculation gives `log s ≤ C (log n)^9`. The logarithmic input is isolated as an estimate for at most eight
rational bases with an arbitrary fixed positive coefficient. The original
Matveev-based API is retained as a specialization.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics Polynomial
open scoped Classical

/-- An absolute integer coefficient in the many-block parameter bound.
No attempt is made to optimize the corollary's numerical constant. -/
def blockHeightConstant : ℕ := 24000*2^68

/-- The same height coefficient for an arbitrary fixed-eight estimate. -/
def blockHeightConstantFor (C : ℕ) : ℕ := 24000*C

namespace BlockHeightWitness

variable {n s : ℕ} (W : BlockHeightWitness n s)
include W

private theorem log_parameter_sum_le (hs : 0<s) (hu : 1≤Real.log (n:ℝ))
    (hL : 2*Real.log (n:ℝ)<Real.log s) :
    Real.log ((s:ℝ)+n) ≤ 2*Real.log s := by
  have hn : 0<n := by have := W.widthPrime_upper; have := W.widthPrime_prime.pos; omega
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hns : (n:ℝ)≤s := by
    by_contra! h
    have hh := Real.log_le_log hs' h.le
    linarith
  have hsum := Real.log_le_log (show (0:ℝ)<(s:ℝ)+n by positivity)
    (show (s:ℝ)+n≤2*s by linarith)
  rw [Real.log_mul (by norm_num) hs'.ne'] at hsum
  have hlog2 := Real.log_le_sub_one_of_pos (x:=(2:ℝ)) (by norm_num)
  linarith

/-- The nonzero logarithmic form gives the scalar inequality from which
the degree-only absorption argument follows. -/
theorem parameter_log_inequality_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hs : 0<s) (hu : 1≤Real.log (n:ℝ))
    (hL : 2*Real.log (n:ℝ)<Real.log s) :
    Real.log s < (blockHeightConstantFor C:ℝ)*(Real.log n)^9*
      max 1 (Real.log s/(n:ℝ)) := by
  let u := Real.log (n:ℝ)
  let L := Real.log (s:ℝ)
  let P := W.widthPrime
  let E := W.exceptionalPrimes
  let ι := Option (Option E)
  let a : ι → ℕ
    | none => W.cofactorOne
    | some none => W.rootOne
    | some (some p) => p.val
  let b : ι → ℕ
    | none => W.cofactorTwo
    | some none => W.rootTwo
    | some (some _) => 1
  let c : ι → ℤ
    | none => 1
    | some none => P
    | some (some p) => W.primeCoefficient p.val
  let A : ι → ℝ
    | none => 1000*u^2
    | some none => max 1 (2*L/(P:ℝ))
    | some (some _) => u
  have hu0 : 0<u := by dsimp [u]; linarith
  have hL0 : 0<L := by dsimp [L,u] at *; linarith
  have hP0 : (0:ℝ)<P := by exact_mod_cast W.widthPrime_prime.pos
  have hn0 : (0:ℝ)<n := by
    exact_mod_cast (show 0<n by have := W.widthPrime_upper; have := W.widthPrime_prime.pos; omega)
  have hP1 : (1:ℝ)≤P := by exact_mod_cast W.widthPrime_prime.one_le
  have hPn : (P:ℝ)≤n := by
    exact_mod_cast (show W.widthPrime≤n by have := W.widthPrime_upper; omega)
  have hthree : (n:ℝ)<3*P := by exact_mod_cast W.widthPrime_lower
  have hcard : Fintype.card ι ≤ 8 := by
    simp only [ι,Fintype.card_option,Fintype.card_coe]
    have := W.exceptionalPrimes_card
    dsimp [E]
    omega
  have hprime (p : E) : p.val.Prime ∧ p.val≤n := by
    have h := Nat.mem_primesLE.mp (W.exceptionalPrimes_small p.property)
    exact ⟨h.2,h.1⟩
  have ha (i : ι) : 0<a i := by
    rcases i with _ | (_ | p)
    · exact W.cofactorOne_pos
    · exact W.rootOne_pos
    · exact (hprime p).1.pos
  have hb (i : ι) : 0<b i := by
    rcases i with _ | (_ | p)
    · exact W.cofactorTwo_pos
    · exact W.rootTwo_pos
    · exact Nat.zero_lt_one
  have hd₁ : 0≤Real.log W.cofactorOne :=
    Real.log_nonneg (by exact_mod_cast W.cofactorOne_pos)
  have hd₂ : 0≤Real.log W.cofactorTwo :=
    Real.log_nonneg (by exact_mod_cast W.cofactorTwo_pos)
  have hroot : Real.log W.rootOne ≤ 2*L/(P:ℝ) ∧
      Real.log W.rootTwo ≤ 2*L/(P:ℝ) := by
    have hsum := W.log_parameter_sum_le hs hu hL
    have hdiv := div_le_div_of_nonneg_right hsum hP0.le
    exact ⟨W.root_log_height.1.trans hdiv,W.root_log_height.2.trans hdiv⟩
  have hA (i : ι) : Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i := by
    rcases i with _ | (_ | p)
    · change Real.log W.cofactorOne≤1000*u^2 ∧
        Real.log W.cofactorTwo≤1000*u^2 ∧ 1≤1000*u^2
      have hh := W.cofactor_height
      change Real.log W.cofactorOne+Real.log W.cofactorTwo≤1000*u^2 at hh
      constructor
      · linarith
      constructor
      · linarith
      · dsimp [u]; nlinarith
    · exact ⟨hroot.1.trans (le_max_right ..),hroot.2.trans (le_max_right ..),le_max_left ..⟩
    · refine ⟨?_,?_,hu⟩
      · exact Real.log_le_log (by exact_mod_cast (hprime p).1.pos)
          (by exact_mod_cast (hprime p).2)
      · simpa only [b,A,Nat.cast_one,Real.log_one] using hu0.le
  have hc (i : ι) : |(c i:ℝ)|≤(P:ℝ) := by
    rcases i with _ | (_ | p)
    · simpa only [c,Int.cast_one,abs_one] using hP1
    · simp only [c,Int.cast_natCast,abs_of_pos hP0]
      exact le_rfl
    · exact (W.primeCoefficient_abs_lt p.val).le
  have hsum : (∑ i : ι, (c i:ℝ)*(Real.log (a i)-Real.log (b i))) = W.logForm := by
    simp only [ι,Fintype.sum_option,a,b,c,Int.cast_one,one_mul,Int.cast_natCast,
      Nat.cast_one,Real.log_one,sub_zero]
    have he : (∑ p : E, (W.primeCoefficient p.val:ℝ)*Real.log p.val) =
        ∑ p∈W.exceptionalPrimes,(W.primeCoefficient p:ℝ)*Real.log p :=
      Finset.sum_coe_sort W.exceptionalPrimes (fun p => (W.primeCoefficient p:ℝ)*Real.log p)
    rw [he,W.logForm_eq]
    dsimp only [P]
    ring
  have hprod : (∏ i : ι, A i) =
      1000*u^2*max 1 (2*L/(P:ℝ))*u^E.card := by
    simp [ι,Fintype.prod_option,A,mul_assoc]
  have hform := hEight ι a b c A (P:ℝ) hcard ha hb hA hP1 hc
    (by rw [hsum]; exact (W.logForm_pos hs).ne')
  rw [hsum,abs_of_pos (W.logForm_pos hs),hprod] at hform
  have hupper := W.log_logForm_le hs
  change Real.log W.logForm≤u-L at hupper
  have hlogP : 1+Real.log (P:ℝ)≤2*u := by
    have h := Real.log_le_log hP0 hPn
    dsimp [u] at *
    linarith
  have hpow : u^E.card≤u^6 := pow_le_pow_right₀ hu W.exceptionalPrimes_card
  have hmax0 : 0≤max 1 (2*L/(P:ℝ)) := (show (0:ℝ)≤1 by norm_num).trans (le_max_left ..)
  have hbound : (C:ℝ)*(1000*u^2*max 1 (2*L/(P:ℝ))*u^E.card)*
      (1+Real.log P) ≤ (C:ℝ)*2000*u^9*max 1 (2*L/(P:ℝ)) := by
    have hlog0 : 0≤1+Real.log (P:ℝ) := by linarith [Real.log_nonneg hP1]
    have h₁ := mul_le_mul_of_nonneg_left hpow
      (show 0≤(C:ℝ)*(1000*u^2*max 1 (2*L/(P:ℝ))) by positivity)
    have h₂ := mul_le_mul h₁ hlogP hlog0
      (show 0≤(C:ℝ)*(1000*u^2*max 1 (2*L/(P:ℝ)))*u^6 by positivity)
    calc
      _ = ((C:ℝ)*(1000*u^2*max 1 (2*L/(P:ℝ)))*u^E.card)*
          (1+Real.log P) := by ring
      _ ≤ ((C:ℝ)*(1000*u^2*max 1 (2*L/(P:ℝ)))*u^6)*(2*u) := h₂
      _ = _ := by ring
  have hmax : max 1 (2*L/(P:ℝ)) ≤ 6*max 1 (L/(n:ℝ)) := by
    apply max_le
    · have := le_max_left (1:ℝ) (L/(n:ℝ)); linarith
    · have hdiv : 2*L/(P:ℝ) ≤ 6*L/(n:ℝ) :=
        (div_le_div_iff₀ hP0 hn0).mpr (by nlinarith)
      apply hdiv.trans
      have h := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (L/(n:ℝ)))
        (show (0:ℝ)≤6 by norm_num)
      convert h using 1
      ring
  have hbound₂ := mul_le_mul_of_nonneg_left hmax
    (show 0≤(C:ℝ)*2000*u^9 by positivity)
  have hfinal : L < (24000*(C:ℝ))*u^9*max 1 (L/(n:ℝ)) := by
    change 2*u<L at hL
    nlinarith only [hform,hupper,hbound,hbound₂,hL]
  simpa only [blockHeightConstantFor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,u,L] using hfinal

/-- Absorbing the parameter on the right gives the actual logarithmic
height bound once the degree dominates the fixed coefficient. -/
theorem parameter_log_bound_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hs : 0<s) (hu : 1≤Real.log (n:ℝ))
    (hdegree : (blockHeightConstantFor C:ℝ)*(Real.log n)^9 < n) :
    Real.log s ≤ (blockHeightConstantFor C:ℝ)*(Real.log n)^9 := by
  let K := (blockHeightConstantFor C:ℝ)*(Real.log n)^9
  have hK : 0<K := by dsimp [K,blockHeightConstantFor]; positivity
  have hn : (0:ℝ)<n := hK.trans hdegree
  by_cases hsmall : Real.log s≤2*Real.log (n:ℝ)
  · have hp : Real.log (n:ℝ) ≤ (Real.log n)^9 := by
      simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1≤9)
    have hconst : (2:ℝ)≤blockHeightConstantFor C := by
      have hC1 : (1:ℝ) ≤ C := by exact_mod_cast hC
      dsimp [blockHeightConstantFor]
      push_cast
      linarith
    have h := mul_le_mul_of_nonneg_right hconst
      (pow_nonneg (show 0≤Real.log (n:ℝ) by linarith) 9)
    nlinarith
  have h := W.parameter_log_inequality_of_eight hC hEight hs hu (lt_of_not_ge hsmall)
  change Real.log s < K*max 1 (Real.log s/(n:ℝ)) at h
  by_cases hlarge : (n:ℝ)≤Real.log s
  · rw [max_eq_right ((one_le_div hn).mpr hlarge)] at h
    have hL : 0<Real.log s := hn.trans_le hlarge
    have hmul := mul_lt_mul_of_pos_right hdegree (div_pos hL hn)
    have he : (n:ℝ)*(Real.log s/(n:ℝ))=Real.log s := by field_simp
    rw [he] at hmul
    exact False.elim (lt_asymm h hmul)
  · rw [max_eq_left ((div_le_one hn).mpr (le_of_not_ge hlarge)),mul_one] at h
    exact h.le

/-- The original Matveev specialization of the fixed-rank inequality. -/
theorem parameter_log_inequality (hMat : MatveevRationalEstimate)
    (hs : 0<s) (hu : 1≤Real.log (n:ℝ))
    (hL : 2*Real.log (n:ℝ)<Real.log s) :
    Real.log s < (blockHeightConstant:ℝ)*(Real.log n)^9*
      max 1 (Real.log s/(n:ℝ)) := by
  simpa only [blockHeightConstant, blockHeightConstantFor] using
    W.parameter_log_inequality_of_eight (by positivity : 0 < (2^68 : ℕ))
      hMat.fixedEight hs hu hL

/-- The original Matveev specialization of the absorbed height bound. -/
theorem parameter_log_bound (hMat : MatveevRationalEstimate)
    (hs : 0<s) (hu : 1≤Real.log (n:ℝ))
    (hdegree : (blockHeightConstant:ℝ)*(Real.log n)^9 < n) :
    Real.log s ≤ (blockHeightConstant:ℝ)*(Real.log n)^9 := by
  exact W.parameter_log_bound_of_eight (by positivity : 0 < (2^68 : ℕ))
    hMat.fixedEight hs hu hdegree

end BlockHeightWitness

/-- The coefficient in the many-block estimate is absolute; the threshold
is independent of the parameter and the chosen Galois block. -/
theorem exists_many_blocks_height_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      ∀ _hf : Irreducible (H n (s:ℚ)), ∀ B : RootBlock (H n (s:ℚ)),
        3≤B.size → 3*B.size≤n →
        Real.log s ≤ (blockHeightConstantFor C:ℝ)*(Real.log n)^9 := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow : ∀ᶠ n : ℕ in atTop,
      (blockHeightConstantFor C:ℝ)*(Real.log n)^9 < n := by
    have h := (isLittleO_log_rpow_rpow_atTop (9:ℝ) (by norm_num : (0:ℝ)<1)).bound
      (show (0:ℝ)<1/(2*blockHeightConstantFor C) by dsimp [blockHeightConstantFor]; positivity)
    filter_upwards [hcast.eventually h,eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hu : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    rw [Real.rpow_ofNat,Real.rpow_one,Real.norm_of_nonneg (pow_nonneg hu 9),
      Real.norm_of_nonneg hn0.le] at hn
    have hmul := mul_le_mul_of_nonneg_left hn
      (show (0:ℝ)≤blockHeightConstantFor C by positivity)
    have hK : (blockHeightConstantFor C:ℝ)≠0 := by dsimp [blockHeightConstantFor]; positivity
    have he : (blockHeightConstantFor C:ℝ)*(1/(2*blockHeightConstantFor C)*(n:ℝ))=(n:ℝ)/2 := by
      field_simp
    rw [he] at hmul
    linarith
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      ∀ hf : Irreducible (H n (s:ℚ)), ∀ B : RootBlock (H n (s:ℚ)),
        3≤B.size → 3*B.size≤n →
        Real.log s ≤ (blockHeightConstantFor C:ℝ)*(Real.log n)^9 := by
    filter_upwards [RootBlock.eventually_exists_blockHeightWitness,hslow,
      (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with n hw hdeg hu
    intro s hs hf B hb hbn
    have hc : 3≤B.count := by
      have h := B.size_mul_count hf
      rw [natDegree_H] at h
      have hsize := B.size_ge_two
      nlinarith
    obtain ⟨W⟩ := hw s hs hf B hb hc
    exact W.parameter_log_bound_of_eight hC hEight hs hu hdeg
  obtain ⟨N,hN⟩ := eventually_atTop.1 hevent
  exact ⟨N,fun n s hn => hN n hn s⟩

/-- Matveev's universal estimate implies the many-block height cap. -/
theorem exists_many_blocks_height_of_matveev (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      ∀ _hf : Irreducible (H n (s:ℚ)), ∀ B : RootBlock (H n (s:ℚ)),
        3≤B.size → 3*B.size≤n →
        Real.log s ≤ (blockHeightConstant:ℝ)*(Real.log n)^9 := by
  exact exists_many_blocks_height_of_eight (by positivity : 0 < (2^68 : ℕ)) hMat.fixedEight

end Laguerre
