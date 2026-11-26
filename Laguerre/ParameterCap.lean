import Laguerre.TwoCluster
import Laguerre.FourFibers
import Laguerre.ParameterDivisibility
import Laguerre.Uniformity
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The effective parameter cap

At the exceptional trace zero the specialization at `s=-1` gives a sharp
divisibility by `s+1`. Combined with the strict real trace bound, this
bounds the parameter of every reducible positive integral member.
-/

namespace Laguerre

open Polynomial

/-- The sharp `s+1` divisibility for a zero centered trace (Proposition 2.4). -/
theorem successor_dvd_of_zero_centered {n d s : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hdn : d < n)
    {S : Multiset ℂ} (hS : S ≤ (H n (s : ℂ)).roots)
    (htrace : S.sum + (d:ℂ)*(s:ℂ) = 0) :
    s+1 ∣ d.gcd (n-d) * (d.lcm (n-d))^(n-1) := by
  let P := H n (s:ℤ)
  have hdeg : P.natDegree = n := natDegree_H _ _
  have hcast : (s : ZMod (s+1)) = -1 := eq_neg_of_add_eq_zero_left (ZMod.natCast_self' s)
  have hm : P.map (Int.castRingHom (ZMod (s+1))) =
      X^(P.natDegree-1)*(X-C ((n:ℤ) : ZMod (s+1))) := by
    rw [hdeg]
    simpa only [P, map_H, map_natCast, Int.cast_natCast, hcast] using
      first_fiber_residual (R := ZMod (s+1)) n (by omega)
  have hτ : -(d:ℤ)*s ≡ (d:ℤ) [ZMOD ((s+1:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨d, by push_cast; ring⟩
  have hmap : P.map (Int.castRingHom ℂ) = H n (s:ℂ) := by simp [P]
  have hs : S.sum = ((-(d:ℤ)*s : ℤ) : ℂ) := by push_cast; linear_combination htrace
  have hh := TwoCluster.subset_trace_dvd (P := P) (monic_H _ _) (hdeg ▸ hn)
    (M := s+1) (by omega) hm (A := d) (c := n) (by exact_mod_cast hd.ne')
    (by omega) hτ (IsAlgClosed.splits _) (hmap ▸ hS) hs
  have ha : ((d:ℤ)-n).natAbs = n-d := by omega
  simpa only [Int.natAbs_natCast, ha, hdeg] using hh

/-- Lifting a monic rational divisor to the integers preserves its degree
and every coefficient, since a monic polynomial is primitive. -/
theorem integral_lift_of_factor {n s : ℕ} {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) :
    ∃ g : ℤ[X], g.Monic ∧ g ∣ H n (s:ℤ) ∧ g.map (algebraMap ℤ ℚ) = f := by
  have hH : (H n (s:ℤ)).map (algebraMap ℤ ℚ) = H n (s:ℚ) := by simp
  have hd' : f ∣ (H n (s:ℤ)).map (algebraMap ℤ ℚ) := hH ▸ hdiv
  obtain ⟨g, he⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ (monic_H _ _) hd'
  rw [hf.leadingCoeff, C_1, mul_one] at he
  have hg := (IsFractionRing.injective ℤ ℚ).monic_map_iff.mpr (he ▸ hf)
  exact ⟨g, hg, (monic_H n (s:ℤ)).dvd_of_fraction_map_dvd_fraction_map hg (he ▸ hd'), he⟩

/-- The division form of the refined bound avoids negative exponents in `ℕ`. -/
theorem gcd_lcm_cap_eq_div {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    d.gcd (n-d) * (d.lcm (n-d))^(n-1) =
    (d*(n-d))^(n-1)/(d.gcd (n-d))^(n-2) := by
  let g := d.gcd (n-d)
  let l := d.lcm (n-d)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hmul : g*l = d*(n-d) := Nat.gcd_mul_lcm ..
  apply Nat.eq_div_of_mul_eq_right (pow_ne_zero _ hg.ne')
  change g^(n-2) * (g*l^(n-1)) = (d*(n-d))^(n-1)
  rw [← hmul, mul_pow, ← mul_assoc, ← pow_succ, show n-2+1=n-1 by omega]

private theorem degree_product_le_quarter {d n : ℕ} (hd : d ≤ n) : d*(n-d) ≤ n^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  zify [hd]
  nlinarith [sq_nonneg (2*(d:ℤ)-n)]

private theorem cap_numbers {n d s : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hdn : d < n)
    {a : ℤ} (hsmall : a.natAbs < d*(n-d)) (hdiv : (s:ℤ) ∣ a^n)
    (hsucc : a = 0 → s+1 ∣ d.gcd (n-d) * (d.lcm (n-d))^(n-1)) :
    (a ≠ 0 → s ≤ (d*(n-d)-1)^n) ∧
    (a = 0 → s+1 ≤ (d*(n-d))^(n-1)/(d.gcd (n-d))^(n-2)) ∧
    s < (n^2/4)^n := by
  let B := d*(n-d)
  let g := d.gcd (n-d)
  let l := d.lcm (n-d)
  have hB : 0 < B := Nat.mul_pos hd (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hl : 0 < l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' (by omega))
  have hm : g*l = B := Nat.gcd_mul_lcm ..
  have hbound : B ≤ n^2/4 := degree_product_le_quarter hdn.le
  have hnon (h : a ≠ 0) : s ≤ (B-1)^n := by
    have hdvd : s ∣ a.natAbs^n := by
      obtain ⟨k,hk⟩ := hdiv
      exact ⟨k.natAbs, by simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hk⟩
    exact (Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr h) _) hdvd).trans
      (Nat.pow_le_pow_left (by dsimp [B]; omega) _)
  have hzero (h : a = 0) : s+1 ≤ g*l^(n-1) :=
    Nat.le_of_dvd (Nat.mul_pos hg (pow_pos hl _)) (hsucc h)
  refine ⟨hnon, fun h => (hzero h).trans_eq (gcd_lcm_cap_eq_div hn hd), ?_⟩
  by_cases ha : a = 0
  · have hgpow : g ≤ g^(n-1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hg (show 1 ≤ n-1 by omega)
    have hb : g*l^(n-1) ≤ B^(n-1) := by
      rw [← hm, mul_pow]; exact Nat.mul_le_mul_right _ hgpow
    have hh := (hzero ha).trans (hb.trans ((Nat.pow_le_pow_right hB (by omega : n-1 ≤ n)).trans
      (Nat.pow_le_pow_left hbound n)))
    omega
  · exact ((hnon ha).trans_lt (Nat.pow_lt_pow_left (by omega : B-1 < B) (by omega : n ≠ 0))).trans_le
      (Nat.pow_le_pow_left hbound n)


/-- For any proper monic rational divisor, its centered trace is the indicated
integer. The two divisibilities and both refined upper bounds hold for it. -/
theorem factor_parameter_cap {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) {f : ℚ[X]}
    (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) (hd : 0 < f.natDegree) (hdn : f.natDegree < n) :
    let d := f.natDegree
    ∃ a : ℤ, (a : ℚ) = -f.nextCoeff+(d:ℚ)*s ∧ a.natAbs < d*(n-d) ∧
      (s:ℤ) ∣ a^n ∧
      (a = 0 → s+1 ∣ d.gcd (n-d) * (d.lcm (n-d))^(n-1)) ∧
      (a ≠ 0 → s ≤ (d*(n-d)-1)^n) ∧
      (a = 0 → s+1 ≤ (d*(n-d))^(n-1)/(d.gcd (n-d))^(n-2)) ∧
      s < (n^2/4)^n := by
  dsimp only
  obtain ⟨g, hg, hgd, he⟩ := integral_lift_of_factor hf hdiv
  let d := f.natDegree
  let a : ℤ := -g.nextCoeff+(d:ℤ)*s
  have hdeg : g.natDegree = d := by rw [← hg.natDegree_map (algebraMap ℤ ℚ), he]
  have hnxt : (g.nextCoeff : ℚ) = f.nextCoeff := by
    rw [← he, nextCoeff_map_of_monic _ hg]; rfl
  have ha : (a:ℚ) = -f.nextCoeff+(d:ℚ)*s := by simp [a,hnxt]
  have hsmall : a.natAbs < d*(n-d) := by
    have hb := centered_factor_trace_rat n (s:ℚ) (by exact_mod_cast hs) hf hdiv hd hdn
    change |-f.nextCoeff+(d:ℚ)*s| < (d:ℚ)*(n-d) at hb
    rw [← ha] at hb
    have hle : d ≤ n := hdn.le
    have h := (show (a.natAbs : ℚ) < (d*(n-d):ℕ) by
      simpa only [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_natAbs, Int.cast_abs] using hb)
    exact_mod_cast h
  have hsdiv := factor_parameter_dvd_trace_pow (by omega : 0<n) hs hg hgd
  rw [hdeg] at hsdiv
  have hsucc (hz : a = 0) : s+1 ∣ d.gcd (n-d)*(d.lcm (n-d))^(n-1) := by
    let G := g.map (algebraMap ℤ ℂ)
    have hgdvd : G ∣ H n (s:ℂ) := by simpa [G] using map_dvd (algebraMap ℤ ℂ) hgd
    apply successor_dvd_of_zero_centered hn hd hdn
      (roots.le_of_dvd (monic_H n (s:ℂ)).ne_zero hgdvd)
    have ht := (IsAlgClosed.splits G).nextCoeff_eq_neg_sum_roots_of_monic (hg.map _)
    rw [show G.roots.sum = -G.nextCoeff by rw [ht, neg_neg]]
    rw [show G.nextCoeff = (g.nextCoeff : ℂ) from nextCoeff_map_of_monic _ hg]
    change -g.nextCoeff+(d:ℤ)*s = 0 at hz
    change -(g.nextCoeff:ℂ)+(d:ℂ)*s = 0
    exact_mod_cast hz
  exact ⟨a, ha, hsmall, hsdiv, hsucc, cap_numbers hn hd hdn hsmall hsdiv hsucc⟩

/-- Reducibility forces both the integer cap and its logarithmic consequence. -/
theorem reducible_parameter_cap {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hred : ¬ Irreducible (H n (s:ℚ))) :
    s < (n^2/4)^n ∧ Real.log s < 2*(n:ℝ)*Real.log n := by
  obtain ⟨d, hd, hhalf, f, hf, hdeg, hdiv⟩ := exists_smallFactor n s (by omega) hred
  obtain ⟨a, _, _, _, _, _, _, hcap⟩ := factor_parameter_cap hn hs hf hdiv (by omega) (by omega)
  refine ⟨hcap, ?_⟩
  have hlt := hcap.trans_le (Nat.pow_le_pow_left (Nat.div_le_self (n^2) 4) n)
  have hlog := Real.log_lt_log (by exact_mod_cast hs : 0 < (s:ℝ))
    (by exact_mod_cast hlt : (s:ℝ) < ((n:ℝ)^2)^n)
  rw [Real.log_pow, Real.log_pow] at hlog
  convert hlog using 1
  ring

/-- An unconditional irreducibility range holding at every degree at least two. -/
theorem irreducible_of_parameter_ge_cap {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hlarge : (n^2/4)^n ≤ s) : Irreducible (H n (s:ℚ)) := by
  by_contra h
  exact (not_lt_of_ge hlarge) (reducible_parameter_cap hn hs h).1

end Laguerre
