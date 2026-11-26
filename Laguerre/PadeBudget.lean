import Laguerre.PadeResultant
import Laguerre.PadeBounds
import Laguerre.Annulus
import Laguerre.RootGap
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
/-!
# Global Padé bounds for an integral factor

Prime factorization converts the local resultant estimates into the lower
bound for its real logarithm.
-/

namespace Laguerre
open Polynomial Real Finset

/-- The truncated prime contribution attached to the positive integer K. -/
noncomputable def truncatedPrimeSum (d K : ℕ) : ℝ :=
  ∑ p ∈ K.primeFactors, min (K.factorization p : ℝ) ((d:ℝ)/((p:ℝ)-1)) * Real.log p

private theorem log_padic_int {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    0 < (padicNorm p (z:ℚ) : ℝ) ∧
    Real.log (padicNorm p (z:ℚ) : ℝ) = -(z.natAbs.factorization p : ℝ)*Real.log p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hz), Rat.cast_zpow, Rat.cast_natCast,
    padicValRat.of_int, padicValInt, zpow_neg, zpow_natCast, ← Nat.factorization_def _ hp]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  constructor
  · positivity
  · rw [Real.log_inv, Real.log_pow]; ring

private theorem log_nat_primes (k : ℕ) :
    Real.log k = ∑ p ∈ k.primeFactors, (k.factorization p : ℝ)*Real.log p :=
  Real.log_nat_eq_sum_factorization k

private theorem factor_const_ne {n r : ℕ} {F : ℤ[X]} (hd : F ∣ padeP n r) : F.coeff 0 ≠ 0 := by
  have hpos : 0 < rising ((r:ℤ)+1) n := by
    clear hd
    induction n with
    | zero => simp
    | succ n ih => rw [rising_succ]; positivity
  have hh : 0 < (padeP n r).coeff 0 := by
    rw [padeP, coeff_zero_eq_eval_zero, eval_comp]
    simpa [← coeff_zero_eq_eval_zero] using hpos
  obtain ⟨g,hg⟩ := hd
  rw [hg, mul_coeff_zero] at hh
  intro hz; simp [hz] at hh

private theorem prime_log_lower {p : ℕ} (hp : p.Prime) (n r : ℕ) (F : ℤ[X])
    (hm : F.Monic) (hd : F ∣ padeP n r) :
    ((n:ℝ)+r+1) * (F.coeff 0).natAbs.factorization p * Real.log p -
      ((n:ℝ)+1) * min ((F.coeff 0).natAbs.factorization p : ℝ) ((F.natDegree:ℝ)/((p:ℝ)-1)) * Real.log p -
      (F.natDegree:ℝ) * Real.log ((r:ℝ)+1) ≤
      ((F.resultant (padeQ n r)).natAbs.factorization p : ℝ) * Real.log p := by
  let A : ℝ := (F.coeff 0).natAbs.factorization p
  let b : ℝ := (F.natDegree:ℝ)/((p:ℝ)-1)
  let L := Real.log p
  let c := padeRadiusInv p
  let u : ℝ := padicNorm p ((F.coeff 0 : ℤ) : ℚ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hR := log_padic_int hp (pade_factor_resultant_ne_zero n r F hd)
  have hK := log_padic_int hp (factor_const_ne hd)
  have hu : 0 < u := hK.1
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hc : 0 < c := Real.rpow_pos_of_pos hpR _
  have h := Real.log_le_log hR.1 (pade_resultant_at_prime hp n r F hm hd)
  change Real.log _ ≤ Real.log (u^r * (min 1 (c^F.natDegree*u))^(n+1) * ((r:ℝ)+1)^F.natDegree) at h
  have hmin : 0 < min 1 (c^F.natDegree*u) := lt_min zero_lt_one (by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, hR.2] at h
  have hLu : Real.log u = -A*L := hK.2
  have hLc : Real.log c = 1/((p:ℝ)-1)*L := by
    change Real.log ((p : ℝ)^(_ : ℝ)) = _
    exact Real.log_rpow hpR _
  have harg : Real.log (c^F.natDegree*u) = (b-A)*L := by
    rw [Real.log_mul (by positivity) hu.ne', Real.log_pow,hLu,hLc]
    dsimp [b]; ring
  have hlm : Real.log (min 1 (c^F.natDegree*u)) = (min A b-A)*L := by
    rcases le_total 1 (c^F.natDegree*u) with h₁ | h₁
    · rw [min_eq_left h₁, Real.log_one]
      have hpos := Real.log_nonneg h₁
      rw [harg] at hpos
      have := nonneg_of_mul_nonneg_left hpos hL
      rw [min_eq_left (by linarith : A ≤ b)]; ring
    · rw [min_eq_right h₁, harg]
      have hn := Real.log_nonpos (by positivity) h₁
      rw [harg] at hn
      have := nonpos_of_mul_nonpos_left hn hL
      rw [min_eq_right (by linarith : b ≤ A)]
  rw [hLu, hlm, Nat.cast_add_one] at h
  change _ ≤ ((F.resultant (padeQ n r)).natAbs.factorization p : ℝ)*L
  change ((n:ℝ)+r+1)*A*L-((n:ℝ)+1)*min A b*L-_*_ ≤ _
  dsimp only [L] at *; linarith

/-- The lower integral-resultant estimate.
It applies to every monic integral factor of the reflected member. -/
theorem pade_resultant_log_lower (n r : ℕ) (F : ℤ[X]) (hm : F.Monic) (hd : F ∣ padeP n r) :
    let K := (F.coeff 0).natAbs
    ((n:ℝ)+r+1)*Real.log K - ((n:ℝ)+1)*truncatedPrimeSum F.natDegree K -
      (F.natDegree:ℝ)*K.primeFactors.card*Real.log ((r:ℝ)+1) ≤
      Real.log (F.resultant (padeQ n r)).natAbs := by
  let K := (F.coeff 0).natAbs
  let R := (F.resultant (padeQ n r)).natAbs
  have hS := sum_le_sum (s := K.primeFactors)
    (fun p hp => prime_log_lower (Nat.prime_of_mem_primeFactors hp) n r F hm hd)
  have hbound : ∑ p ∈ K.primeFactors, (R.factorization p : ℝ)*Real.log p ≤ Real.log R := by
    let term := fun p : ℕ => (R.factorization p : ℝ)*Real.log p
    calc
      _ ≤ ∑ p ∈ K.primeFactors ∪ R.primeFactors, term p := by
        apply sum_le_sum_of_subset_of_nonneg subset_union_left
        intro p hp _
        have hprime := mem_union.mp hp |>.elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
      _ = _ := by
        rw [log_nat_primes]
        symm
        apply sum_subset subset_union_right
        intro p _ hp
        have h0 : R.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [h0]
  apply le_trans _ hbound
  apply le_of_eq_of_le _ hS
  simp only [sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
  rw [log_nat_primes]
  dsimp [K,truncatedPrimeSum]

/-- The logarithmic budget for a factor, given a common strictly positive
denominator in the complex pointwise estimates. -/
theorem pade_budget_of_complex_bound (n r : ℕ) (F : ℤ[X]) (hm : F.Monic)
    (hd : F ∣ padeP n r) (hdeg : 0 < F.natDegree) {B : ℝ} (hB : 0 < B)
    (hC : ∀ z : ℂ, ((padeP n r).map (Int.castRingHom ℂ)).IsRoot z →
      ‖(H r ((n:ℂ)+1)).eval z‖ < ‖z‖^(n+r+1)/B^(n+1)) :
    let K := (F.coeff 0).natAbs
    Real.log B < truncatedPrimeSum F.natDegree K / F.natDegree +
      (K.primeFactors.card:ℝ)*Real.log ((r:ℝ)+1)/((n:ℝ)+1) := by
  let K := (F.coeff 0).natAbs
  let R := (F.resultant (padeQ n r)).natAbs
  let φ := Int.castRingHom ℂ
  let f := F.map φ
  let Q := (padeQ n r).map φ
  have hfm : f.Monic := hm.map _
  have hsp : f.Splits := IsAlgClosed.splits _
  have hnat : f.natDegree = F.natDegree := hm.natDegree_map _
  have hcard : f.roots.card = F.natDegree := hsp.natDegree_eq_card_roots.symm.trans hnat
  have ht : f.roots ≠ 0 := by intro h; rw [← hcard,h,Multiset.card_zero] at hdeg; omega
  have hR : (F.resultant (padeQ n r) : ℂ) = (f.roots.map Q.eval).prod := by
    have he := resultant_eq_prod_eval f Q (padeQ n r).natDegree natDegree_map_le hsp
    simp only [hfm.leadingCoeff,one_pow,one_mul,hnat] at he
    simpa only [f,Q,φ,resultant_map_map,Int.coe_castRingHom] using he
  have hpos : ∀ z ∈ f.roots, 0 < ‖Q.eval z‖ := by
    intro z hz
    apply norm_pos_iff.mpr
    intro hzero
    have := Multiset.prod_eq_zero (s := f.roots.map Q.eval) (Multiset.mem_map.mpr ⟨z,hz,hzero⟩)
    rw [← hR] at this
    exact pade_factor_resultant_ne_zero n r F hd (by exact_mod_cast this)
  have hc : ∀ z ∈ f.roots, ‖Q.eval z‖ < ‖z‖^(n+r+1)/B^(n+1) := by
    intro z hz
    have hroot := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd φ hd) ((mem_roots hfm.ne_zero).mp hz)
    simpa [Q,φ,padeQ] using hC z hroot
  have HH := Multiset.prod_map_lt_prod_map ht (fun z => ‖Q.eval z‖) (fun z => ‖z‖^(n+r+1)/B^(n+1)) hpos hc
  let v := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hK : (f.roots.map fun x => ‖x‖).prod = (K:ℝ) := by
    have he := congrArg v (hsp.eval_eq_prod_roots_of_monic hfm 0)
    rw [map_multiset_prod] at he
    simpa [f,φ,K, ← coeff_zero_eq_eval_zero, Multiset.map_map, Function.comp_def,
      v, IsAbsoluteValue.toAbsoluteValue, Complex.norm_intCast, Nat.cast_natAbs] using he.symm
  have hR' : (f.roots.map fun x => ‖Q.eval x‖).prod = (R:ℝ) := by
    have he := congrArg v hR
    rw [map_multiset_prod] at he
    simpa [R,Multiset.map_map, Function.comp_def, v, IsAbsoluteValue.toAbsoluteValue, Complex.norm_intCast,
      Nat.cast_natAbs] using he.symm
  rw [hR',Multiset.prod_map_div,Multiset.prod_map_pow,hK,Multiset.map_const',Multiset.prod_replicate,hcard] at HH
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (pade_factor_resultant_ne_zero n r F hd)
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (factor_const_ne hd)
  have hL := Real.log_lt_log hR0 HH
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hL
  push_cast at hL
  have hlower := pade_resultant_log_lower n r F hm hd
  change _ ≤ Real.log R at hlower
  have hd' : 0 < (F.natDegree:ℝ) := by exact_mod_cast hdeg
  change Real.log B < truncatedPrimeSum F.natDegree K / F.natDegree + _
  change ((n:ℝ)+r+1)*Real.log K - ((n:ℝ)+1)*truncatedPrimeSum F.natDegree K -
      (F.natDegree:ℝ)*K.primeFactors.card*Real.log ((r:ℝ)+1) ≤ _ at hlower
  calc
    _ < (((n:ℝ)+1)*truncatedPrimeSum F.natDegree K +
        (F.natDegree:ℝ)*K.primeFactors.card*Real.log ((r:ℝ)+1)) /
        ((F.natDegree:ℝ)*((n:ℝ)+1)) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith
    _ = _ := by field_simp; ring

/-- The sharp tangent budget for every monic factor of the reflected
Laguerre polynomial, including the constant log(2) + 1/2 in the paper. -/
theorem pade_tangent_budget (n r : ℕ) (hn : 2 ≤ n) (hr : n+1 ≤ r) (F : ℤ[X])
    (hm : F.Monic) (hd : F ∣ padeP n r) (hdeg : 0 < F.natDegree) :
    let K := (F.coeff 0).natAbs
    (Real.log ((r:ℝ)+1) + Real.log n)/2 - (Real.log 2+1/2) <
      truncatedPrimeSum F.natDegree K / F.natDegree +
      (K.primeFactors.card:ℝ)*Real.log ((r:ℝ)+1)/((n:ℝ)+1) := by
  let B := exp (-(1/2 : ℝ))*sqrt (((r:ℝ)+1)*n)/2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := pade_budget_of_complex_bound n r F hm hd hdeg (B := B) (by dsimp [B]; positivity) (by
    intro z hz
    have hh : (H n ((((r:ℝ)+1):ℝ):ℂ)).IsRoot (-z) := by
      simpa [padeP,IsRoot.def,Polynomial.map_comp,eval_comp] using hz
    have hrad := (root_annulus n hn ((r:ℝ)+1) (by positivity) hh).1
    rw [norm_neg] at hrad
    exact pade_archimedean_sqrt n r z (by omega) hr hrad)
  have hlog : Real.log B = (Real.log ((r:ℝ)+1)+Real.log n)/2-(Real.log 2+1/2) := by
    rw [show B = _ from rfl, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_sqrt (by positivity),Real.log_mul (by positivity) hn'.ne']
    ring
  simpa only [hlog] using h

/-- Lift a monic rational factor to integers and reflect it, preserving its
degree and the absolute value of its constant term. -/
private theorem monic_reflected_factor (n r : ℕ) {f : ℚ[X]} (hf : f.Monic)
    (hd : f ∣ H n ((r:ℚ)+1)) :
    ∃ F : ℤ[X], F.Monic ∧ F ∣ padeP n r ∧ F.natDegree = f.natDegree ∧
      (F.coeff 0).natAbs = (f.coeff 0).num.natAbs := by
  let H₀ := H n ((r:ℤ)+1)
  let φ := algebraMap ℤ ℚ
  have hmon : H₀.Monic := monic_H _ _
  have hd' : f ∣ H₀.map φ := by simpa [H₀,φ] using hd
  obtain ⟨G,hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hmon hd'
  change G.map φ * C f.leadingCoeff = f at hG
  rw [hf.leadingCoeff, map_one, mul_one] at hG
  have hGm : G.Monic := by
    apply Int.cast_injective (α := ℚ)
    change φ G.leadingCoeff = φ 1
    rw [← leadingCoeff_map_of_injective (show Function.Injective φ from Int.cast_injective),
      hG,hf.leadingCoeff,map_one]
  have hds := hmon.dvd_of_fraction_map_dvd_fraction_map hGm (hG ▸ hd')
  let u := (-1 : ℤ)^G.natDegree
  let F := C u * G.comp (-X)
  have hu : IsUnit (C u : ℤ[X]) := (isUnit_neg_one.pow _).map _
  have hu0 : u ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdeg : F.natDegree = G.natDegree := by
    change (C u * G.comp (-X)).natDegree = G.natDegree
    rw [natDegree_C_mul hu0,natDegree_comp]; simp
  have hgm : F.Monic := by
    change (C u*G.comp (-X)).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by simp), hGm.leadingCoeff]
    simp only [leadingCoeff_neg, leadingCoeff_X, one_mul]
    change (-1:ℤ)^G.natDegree*(-1)^G.natDegree = 1
    rw [← mul_pow]; simp
  have hdd : F ∣ padeP n r := by
    apply hu.mul_left_dvd.mpr
    obtain ⟨J,hJ⟩ := hds
    exact ⟨J.comp (-X), by change H₀.comp (-X) = _; rw [hJ,mul_comp]⟩
  refine ⟨F,hgm,hdd,hdeg.trans (by rw [← hG,hGm.natDegree_map]),?_⟩
  rw [← hG,coeff_map]
  change (F.coeff 0).natAbs = ((G.coeff 0 : ℤ) : ℚ).num.natAbs
  simp [F,u,coeff_zero_eq_eval_zero,eval_comp,Int.natAbs_mul]

/-- The tangent budget for an original monic rational factor of H, normalized
as in the paper. The integer K is the absolute numerator of the constant
term, which is integral by Gauss's lemma. -/
theorem pade_tangent_budget_rational (n s : ℕ) (hn : 2 ≤ n) (hs : n+2 ≤ s) (f : ℚ[X])
    (hf : f.Monic) (hd : f ∣ H n (s:ℚ)) (hdeg : 0 < f.natDegree) :
    let K := (f.coeff 0).num.natAbs
    (Real.log s + Real.log n)/2 - (Real.log 2+1/2) <
      truncatedPrimeSum f.natDegree K / f.natDegree +
      (K.primeFactors.card:ℝ)*Real.log s/((n:ℝ)+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨F,hm,hF,hdegree,hconst⟩ := monic_reflected_factor n r hf (by simpa using hd)
  simpa only [hdegree,hconst,Nat.cast_succ] using
    pade_tangent_budget n r hn (by omega) F hm hF (by omega)

/-- The first Padé budget for an original rational factor, assuming the
common root-modulus gap supplied by the geometry. -/
theorem pade_gap_budget_rational (n r : ℕ) (f : ℚ[X]) (hf : f.Monic)
    (hd : f ∣ H n ((r:ℚ)+1)) (hdeg : 0 < f.natDegree) {B : ℝ} (hB : 0 < B)
    (hgap : ∀ z : ℂ, (H n ((r:ℂ)+1)).IsRoot z → B < ‖z‖-r) :
    let K := (f.coeff 0).num.natAbs
    Real.log B < truncatedPrimeSum f.natDegree K / f.natDegree +
      (K.primeFactors.card:ℝ)*Real.log ((r:ℝ)+1)/((n:ℝ)+1) := by
  obtain ⟨F,hm,hF,hdegree,hconst⟩ := monic_reflected_factor n r hf hd
  have h := pade_budget_of_complex_bound n r F hm hF (by omega) hB (by
    intro z hz
    have hh : (H n ((r:ℂ)+1)).IsRoot (-z) := by
      simpa [padeP,IsRoot.def,Polynomial.map_comp,eval_comp] using hz
    have hrad := hgap (-z) hh
    rw [norm_neg] at hrad
    have hz' : 0 < ‖z‖ := by have hr := Nat.cast_nonneg (α := ℝ) r; linarith
    apply (pade_archimedean_budget n r z (by linarith)).trans_lt
    exact div_lt_div_of_pos_left (pow_pos hz' _) (pow_pos hB _)
      (pow_lt_pow_left₀ hrad hB.le (by omega)))
  simpa only [hdegree,hconst] using h

/-- At the Schur parameter the modulus gap, and hence the first budget, is
unconditional. -/
theorem pade_schur_budget (n : ℕ) (f : ℚ[X]) (hf : f.Monic) (hd : f ∣ H n (1:ℚ))
    (hdeg : 0 < f.natDegree) :
    Real.log (schurConstant*((n:ℝ)+1)) <
      truncatedPrimeSum f.natDegree (f.coeff 0).num.natAbs / f.natDegree := by
  have hb : 0 < schurConstant*((n:ℝ)+1) := mul_pos schurConstant_spec.1 (by positivity)
  have h := pade_gap_budget_rational n 0 f hf (by simpa using hd) hdeg hb (by
    intro z hz
    simpa using schur_root_gap n (by simpa using hz))
  simpa using h
end Laguerre
