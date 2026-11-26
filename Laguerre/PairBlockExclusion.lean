import Laguerre.PairBlockLocal
import Laguerre.ProgressionCubeUniform

/-!
# Excluding pair blocks above the cubic range

The odd triple-width nodes give a progression of cubes times smooth
coefficients. Normalize its step by the gcd and apply the proved cubic
progression obstruction. All thresholds are independent of the positive
integral parameter.
-/

namespace Laguerre
open Polynomial Filter Real Asymptotics
open scoped Topology

/-- A useful eventual comparison at the cubic parameter boundary. -/
theorem eventually_cubic_over_log_ge_six_rpow :
    ∀ᶠ n : ℕ in atTop,
      6*(n:ℝ)^(5/2:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/60)).filter_mono hcast
  filter_upwards [hslow,hcast.eventually_gt_atTop 1] with n hslow hn
  have hn0 : (0:ℝ)<n := by linarith
  have hlog : 0<Real.log n := Real.log_pos hn
  change ‖Real.log (n:ℝ)‖ ≤ (1/60:ℝ)*‖(n:ℝ)^(1/2:ℝ)‖ at hslow
  rw [Real.norm_of_nonneg hlog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hslow
  have h60 : 60*Real.log n≤(n:ℝ)^(1/2:ℝ) := by linarith
  apply (le_div_iff₀ (by positivity : 0<10*Real.log n)).mpr
  calc
    6*(n:ℝ)^(5/2:ℝ)*(10*Real.log n) =
        (n:ℝ)^(5/2:ℝ)*(60*Real.log n) := by ring
    _ ≤ (n:ℝ)^(5/2:ℝ)*(n:ℝ)^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_left h60 (Real.rpow_nonneg hn0.le _)
    _ = (n:ℝ)^3 := by rw [←Real.rpow_add hn0]; norm_num

private theorem uniform_six_steps :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ d∈Finset.Icc 1 6, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ 13*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ d∈Finset.Icc 1 6, ∀ A : ℕ,
      (k:ℝ)^(5/2:ℝ)≤A → A.Coprime d →
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ 13*k<p ∧ p∣A+d*j ∧
        ¬3∣(A+d*j).factorization p := by
    apply (Finset.eventually_all (Finset.Icc 1 6)).mpr
    intro d hd
    exact eventually_rough_prime_non_cube d 13 (Finset.mem_Icc.mp hd).1 (by decide)
  exact eventually_atTop.mp h

/-- Blocks of size two are impossible above the cubic parameter range,
for all sufficiently large degrees. This theorem has no unproved
progression, logarithmic-form, or group-theoretic input. -/
theorem eventually_no_pair_block :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      (n:ℝ)^3/(10*Real.log n)<s →
      Irreducible (H n (s:ℚ)) →
      ∀ B : RootBlock (H n (s:ℚ)), B.size≠2 := by
  obtain ⟨K,hK⟩ := uniform_six_steps
  filter_upwards [eventually_cubic_over_log_ge_six_rpow,
    eventually_ge_atTop (max 144 (12*K))] with n hgrowth hn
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
  intro s hs hslarge hf B hB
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

/-- A single parameter-independent threshold excludes pair blocks. -/
theorem exists_no_pair_block :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n:ℝ)^3/(10*Real.log n)<s →
      Irreducible (H n (s:ℚ)) →
      ∀ B : RootBlock (H n (s:ℚ)), B.size≠2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_no_pair_block
  exact ⟨N,fun n s hn hs hlarge hf=>hN n hn s hs hlarge hf⟩

end Laguerre
