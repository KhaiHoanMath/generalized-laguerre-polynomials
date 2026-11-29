import Laguerre.EffectiveSmallParameter
import Laguerre.CubicAlternating

/-! Numerical cubic-range prime cycles and alternating containment,
conditional on the specified Chebyshev error certificate alone. -/

namespace Laguerre.EffectiveCutoff
open Polynomial Finset Real MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem remove_three_upper_endpoints_explicit (T : Finset ℕ) {n : ℕ}
    (hn : 2 ≤ n) (hT : ∀ p ∈ T, p ≤ n) :
    T.card ≤ (T.filter (fun p => p+3 ≤ n)).card+3 := by
  have hsub : T.filter (fun p => ¬p+3 ≤ n) ⊆ Icc (n-2) n := by
    intro p hp
    obtain ⟨hp,hpn⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨by omega, hT p hp⟩
  have hc := card_le_card hsub
  have hsize : (Icc (n-2) n).card = 3 := by simp only [Nat.card_Icc]; omega
  rw [hsize] at hc
  have he := card_filter_add_card_filter_not (s := T) (p := fun p => p+3 ≤ n)
  omega

/-- A prime near the degree has no square multiple in the cubic-range
parameter interval, with every degree comparison specified. -/
theorem cubic_prime_no_square_of_theta {T L n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 2001≤L) (hnpow : 3^L≤n)
    (hs : 0<s) (hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n)) :
    ∃ p : ℕ, p.Prime ∧ 9*n<10*p ∧ p+3≤n ∧
      ∀ j : ℕ, j<n → ¬p^2∣s+j := by
  have hn : 100≤n := (by norm_num : 100≤(3 : ℕ)^5).trans
    ((pow_le_pow_right' (by decide : 1≤(3 : ℕ)) (by omega : 5≤L)).trans hnpow)
  have hlog0 := log_ge_of_three_pow hnpow
  have hLreal : (2001 : ℝ)≤L := by exact_mod_cast hL
  have hlog : 40<Real.log n := by linarith
  have hslow := log_comparison_of_three_pow (K:=1000) (m:=1) (d:=1)
    (by decide) (by norm_num; exact hL) hnpow
  have hslow' : 1000*Real.log (n : ℝ)≤n := by
    norm_num at hslow
    exact hslow.le
  have hprime : primeIntervalCutoff T 1≤n := by
    apply le_trans (b:=3^L) _ hnpow
    unfold primeIntervalCutoff
    apply pow_le_pow_right' (by decide : 1≤(3 : ℕ))
    apply max_le hT
    norm_num
    omega
  let d := n/10
  let T := n.primesLE \ (n-d).primesLE
  let S := T.filter (fun p => p+3 ≤ n)
  have hd0 : 0 < d := by dsimp [d]; omega
  have hd10 : 10*d ≤ n := by dsimp [d]; omega
  have hd20 : n ≤ 20*d := by dsimp [d]; omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n:ℝ) := by linarith
  have hd20' : (n:ℝ) ≤ 20*(d:ℝ) := by exact_mod_cast hd20
  have hdl : (n:ℝ)/(1*Real.log n) < d := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
    calc
      (n : ℝ) ≤ 20*(d : ℝ) := hd20'
      _ < 40*(d : ℝ) := by nlinarith only [hdpos]
      _ < (d : ℝ)*(1*Real.log n) := by
        simpa only [one_mul,mul_comm] using mul_lt_mul_of_pos_right hlog hdpos
  have hcount := prime_interval_lower_explicit hθ (by decide : 0<1) hprime
    (by omega : 2*d≤n) (by simpa only [Nat.cast_one] using hdl)
  have hTmem (p : ℕ) (hp : p ∈ T) : p.Prime ∧ n-d < p ∧ p ≤ n := by
    obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hpr, by
      by_contra! h
      exact hnot (Nat.mem_primesLE.mpr ⟨h,hpr⟩),hpn⟩
  have hTcard : T.card = n.primeCounting-(n-d).primeCounting := by
    dsimp [T]
    rw [card_sdiff_of_subset (by
      intro p hp
      obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega,hpr⟩),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hremove : (T.card:ℝ) ≤ (S.card:ℝ)+3 := by
    exact_mod_cast remove_three_upper_endpoints_explicit T (by omega) (fun p hp => (hTmem p hp).2.2)
  rw [← hTcard] at hcount
  by_contra! hnone
  have hcover (p : ℕ) (hp : p ∈ S) : ∃ k, s ≤ k*p^2 ∧ k*p^2 < s+n := by
    obtain ⟨hp,hend⟩ := mem_filter.mp hp
    obtain ⟨hpr,hlo,hhi⟩ := hTmem p hp
    have hloc : 9*n < 10*p := by omega
    obtain ⟨j,hj,k,hk⟩ := hnone p hpr hloc hend
    refine ⟨k, ?_, ?_⟩ <;> rw [mul_comm] <;> omega
  have hupper := square_multiplier_count_real S (by omega) hs hd0 (by omega)
    (fun p hp => (hTmem p (mem_filter.mp hp).1).2) hcover
  have hterm : 4*(s:ℝ)*(d:ℝ)/(n:ℝ)^3 ≤ (2/5:ℝ)*(d:ℝ)/Real.log n := by
    have hh := (le_div_iff₀ (by positivity : 0 < 10*Real.log (n:ℝ))).mp hsmall
    apply (div_le_div_iff₀ (pow_pos hn0 3) hln).mpr
    have hmul := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d : (0:ℝ) ≤ _)
    nlinarith
  have hdlbig : 50*Real.log (n:ℝ) ≤ d := by
    have hh : 1000*Real.log (n : ℝ)≤20*(d : ℝ) := hslow'.trans hd20'
    linarith only [hh]
  have hlarge : (20:ℝ) ≤ (2/5:ℝ)*(d:ℝ)/Real.log n := by
    apply (le_div_iff₀ hln).mpr
    have hh := mul_le_mul_of_nonneg_left hdlbig (by norm_num : (0 : ℝ)≤2/5)
    linarith only [hh]
  have heq : 4*(d:ℝ)/(5*Real.log n) =
      2*((2/5:ℝ)*(d:ℝ)/Real.log n) := by ring
  rw [heq] at hcount
  linarith

/-- The square-free prime supplies an actual prime cycle of the Galois
action. No irreducibility hypothesis is needed for this assertion. -/
theorem cubic_has_prime_cycle_of_theta {T L n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 2001≤L) (hn : 3^L≤n)
    (hs : 0<s) (hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n)) :
    ∃ p : ℕ, p.Prime ∧ 9*n<10*p ∧ p+3≤n ∧
      p∣Nat.card (H n (s : ℚ)).Gal ∧ HasGaloisCycle (H n (s : ℚ)) p := by
  obtain ⟨p,hp,hlarge,hfixed,hsquare⟩ := cubic_prime_no_square_of_theta hθ hT hL hn hs hsmall
  have hhalf : n<2*p := by omega
  have hdiv := Newton.upper_half_no_square_prime_dvd_galois_order hp hhalf (by omega) hs hsquare
  exact ⟨p,hp,hlarge,hfixed,hdiv,hasGaloisCycle_of_dvd_card _ hp
    (by simpa only [natDegree_H] using hhalf) hdiv⟩

/-- Explicit cubic-range primitivity for the actual root action. -/
theorem cubic_galois_primitive_of_theta {T L n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 2001≤L) (hn : 3^L≤n)
    (hs : 0<s) (hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n))
    (hf : Irreducible (H n (s : ℚ))) :
    IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨p,hp,hlarge,_,hdiv,_⟩ := cubic_has_prime_cycle_of_theta hθ hT hL hn hs hsmall
  apply root_action_primitive_of_large_prime_dvd hf hp _ hdiv
  simp only [natDegree_H]
  omega

/-- Explicit cubic-range alternating containment, conditional only on
the numerical theta estimate and the displayed irreducibility premise. -/
theorem cubic_containsAlternating_of_theta {T L n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 2001≤L) (hn : 3^L≤n)
    (hs : 0<s) (hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n))
    (hf : Irreducible (H n (s : ℚ))) : ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨p,hp,hlarge,hfixed,hdiv,_⟩ := cubic_has_prime_cycle_of_theta hθ hT hL hn hs hsmall
  apply containsAlternating_of_primitive_large_prime hf
    (cubic_galois_primitive_of_theta hθ hT hL hn hs hsmall hf) hp
  · simp only [natDegree_H]
    omega
  · simpa only [natDegree_H] using hfixed
  · exact hdiv

/-- The closed natural cutoff for the cubic-range Galois statements. -/
def cubicArithmeticCutoff (T : ℕ) : ℕ := 3^(max (T+1) 2001)

theorem cubic_containsAlternating_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : cubicArithmeticCutoff T≤n)
    (hs : 0<s) (hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n))
    (hf : Irreducible (H n (s : ℚ))) : ContainsAlternating (H n (s : ℚ)) :=
  cubic_containsAlternating_of_theta hθ (le_max_left _ _) (le_max_right _ _) hn hs hsmall hf

end Laguerre.EffectiveCutoff
