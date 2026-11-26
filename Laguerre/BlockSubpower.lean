import Laguerre.PrimeWidthSelection
import Laguerre.PrimeReciprocalInterval
import Laguerre.PrimeCountingDensity
import Laguerre.SubpowerNumerics

/-!
# Excluding blocks with few translates in the subpower range

The finite criterion in this file combines actual Galois block products,
the sharp packet energy, exact prime-width counting, and maximal-valuation
deletion. Its numerical hypotheses involve only the actual prime reciprocal
sum and elementary real inequalities.
-/

noncomputable section
namespace Laguerre

open Polynomial Finset Energy Adelic
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ
attribute [local instance] RootBlock.blockIndexDecidableEq

/-- The rough logarithmic mass left after smooth-part deletion, with no
fixed density or parameter-growth constants built into the statement. -/
theorem rough_node_log_mass_of_deletion {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (J : Finset ℕ)
    (hdiv : (∏ j ∈ J, ∏ p ∈ n.primesLE, p^(s+j).factorization p) ∣ (n-1).factorial) :
    (J.card:ℝ)*Real.log s-(n:ℝ)*Real.log n ≤ ∑ j ∈ J, roughNodeLog n (s+j) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hnode := sum_le_sum (s := J) (fun j _ =>
    Real.log_le_log hs' (show (s:ℝ) ≤ (s+j:ℕ) by exact_mod_cast Nat.le_add_right s j))
  simp only [sum_const,nsmul_eq_mul] at hnode
  have hsum : (∑ j ∈ J, Real.log (s+j:ℕ)) =
      (∑ j ∈ J, ∑ p ∈ n.primesLE, ((s+j).factorization p:ℝ)*Real.log p) +
        ∑ j ∈ J, roughNodeLog n (s+j) := by
    simp_rw [node_log_split n (s+_),sum_add_distrib]
  rw [hsum] at hnode
  have hsmooth := smooth_node_log_bound J hdiv
  have hfacnat : (n-1).factorial ≤ n^n :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans (Nat.factorial_le_pow n)
  have hfac := Real.log_le_log
    (show (0:ℝ) < (n-1).factorial by exact_mod_cast Nat.factorial_pos _)
    (show ((n-1).factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast hfacnat)
  rw [Real.log_pow] at hfac
  linarith

/-- A nonzero remainder supplies at least `a-1` in the integral variance. -/
theorem residue_variance_ge {a ℓ : ℕ} (ha : 0 < a) (hnd : ¬a ∣ ℓ) :
    (a:ℝ)-1 ≤ (ℓ%a:ℕ)*((a:ℝ)-(ℓ%a:ℕ)) := by
  have hr0 : 0 < ℓ%a := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hra : ℓ%a < a := Nat.mod_lt _ ha
  have hr' : (1:ℝ) ≤ (ℓ%a:ℕ) := by exact_mod_cast hr0
  have hra' : (ℓ%a:ℕ)+1 ≤ (a:ℝ) := by exact_mod_cast hra
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (by linarith : 0 ≤ (a:ℝ)-(ℓ%a:ℕ)-1)]

namespace RootBlock

/-- Every selected width has a uniform positive prime-packet weight. -/
theorem primePacketWeight_lower {n a N P : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hN : 0 < N) (hNn : N ≤ n) (hnd : ¬a ∣ N/P) :
    (P:ℝ)^2*((a:ℝ)-1)/(n:ℝ)^2 ≤ primePacketWeight n a N P := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hrem := residue_variance_ge ha hnd
  have hnum : (P:ℝ)^2*((a:ℝ)-1) ≤
      (P:ℝ)^2*((N/P)%a:ℕ)*((a:ℝ)-((N/P)%a:ℕ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hrem (sq_nonneg (P:ℝ))]
  have hden : (n:ℝ)*N ≤ (n:ℝ)^2 := by
    have := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ n by exact_mod_cast hNn) hn'.le
    nlinarith
  have hnum0 : 0 ≤ (P:ℝ)^2*((N/P)%a:ℕ)*((a:ℝ)-((N/P)%a:ℕ)) := by
    have := Nat.mod_lt (N/P) ha
    have : (((N/P)%a:ℕ):ℝ) ≤ a := by exact_mod_cast Nat.le_of_lt this
    have : (0:ℝ) ≤ (a:ℝ)-((N/P)%a:ℕ) := by linarith
    positivity
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg (n:ℝ))).trans
    (div_le_div_of_nonneg_left hnum0 (mul_pos hn' hN') hden)

/-- A finite arithmetic criterion excluding a block with at most `y`
translates. All occupations and block-energy data are supplied by the
polynomial; the prime reciprocal sum is the only prime-distribution input. -/
theorem not_count_le_of_prime_width_mass {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) {y : ℝ} (hy : 0 ≤ y)
    (hgrowth : 2000*(n:ℝ) < y^2)
    (hheight : Real.log ((s:ℝ)+n)/Real.log n ≤ y)
    (hlog : (2999/1000:ℝ)*Real.log n ≤ Real.log s)
    (hcount : (n.primeCounting:ℝ) < (n:ℝ)/10000)
    (S : Finset ℕ) (hS : S ⊆ n.primesLE)
    (hlarge : ∀ p ∈ S, y < p) (hsq : ∀ p ∈ S, n < p^2)
    (hrecip : (67/100:ℝ) < ∑ p ∈ S, 1/(p:ℝ)) : ¬(B.count:ℝ) ≤ y := by
  intro hBy
  let I := primeWidthNodes n B.count S
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hS hp)
  have hI : I ⊆ range n := primeWidthNodes_subset_range S hSprime
  have ha : 2 ≤ B.count := B.count_ge_two hf
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have ha' : (2:ℝ) ≤ B.count := by exact_mod_cast ha
  have hT : 0 < Real.log s := by nlinarith
  have hcardS : (S.card:ℝ) ≤ n.primeCounting := by
    exact_mod_cast (card_le_card hS).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  have hfloor := primeWidths_card_lower (show 0 < B.count by omega) S hSprime hsq
  rw [←primeWidthNodes_card S hSprime] at hfloor
  change (n:ℝ)*(1-1/(B.count:ℝ))*(∑ p ∈ S, 1/(p:ℝ))-S.card ≤ I.card at hfloor
  have hhalf : (1/2:ℝ) ≤ 1-1/(B.count:ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) ha'
    linarith
  have hrecip0 : 0 ≤ ∑ p ∈ S, 1/(p:ℝ) := by positivity
  have hIcard : (67/200:ℝ)*n-n.primeCounting < I.card := by
    have h₁ := mul_le_mul_of_nonneg_right hhalf hrecip0
    have h₂ := mul_le_mul_of_nonneg_left h₁ hn'.le
    have h₃ := mul_lt_mul_of_pos_left hrecip hn'
    nlinarith
  obtain ⟨J,hJI,hdel,hdiv⟩ := exists_smooth_node_deletion I n.primesLE hI
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hdel' : (I.card:ℝ) ≤ J.card+n.primeCounting := by
    exact_mod_cast (hdel.trans_eq (congrArg (J.card+·) (Nat.primesLE_card_eq_primeCounting n)))
  have hJcard : (837/2500:ℝ)*n ≤ J.card := by linarith
  have hmass : (n:ℝ)*Real.log s/1000 ≤ ∑ j ∈ J, roughNodeLog n (s+j) := by
    have hbase := rough_node_log_mass_of_deletion hn0 hs0 J hdiv
    have h₁ := mul_le_mul_of_nonneg_right hJcard hT.le
    have h₂ := mul_le_mul_of_nonneg_left hlog hn'.le
    nlinarith
  have hex (j : ℕ) : ∃ p : ℕ, j ∈ I → p ∈ S ∧ p ∣ n-j ∧ ¬B.count ∣ (n-j)/p := by
    by_cases hj : j ∈ I
    · obtain ⟨p,hp,hd,hnd⟩ := primeWidthNodes_spec S hSprime hj
      exact ⟨p,fun _ => ⟨hp,hd,hnd⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose P hP using hex
  have hPprime (j : ℕ) (hj : j ∈ J) := hSprime (P j) (hP j (hJI hj)).1
  have hPa (j : ℕ) (hj : j ∈ J) : B.count < P j := by
    exact_mod_cast hBy.trans_lt (hlarge (P j) (hP j (hJI hj)).1)
  have hPh (j : ℕ) (hj : j ∈ J) : Real.log ((s:ℝ)+n)/Real.log n ≤ P j :=
    hheight.trans (hlarge (P j) (hP j (hJI hj)).1).le
  have hbound := B.prime_width_roughNodeLog_bound hn hs hu hf J (hJI.trans hI) P
    hPprime hPa (fun j hj => (hP j (hJI hj)).2.1) hPh
  let c : ℝ := y^2*((B.count:ℝ)-1)/(n:ℝ)^2
  have hapos : 0 < (B.count:ℝ)-1 := by linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hweight (j : ℕ) (hj : j ∈ J) : c ≤ primePacketWeight n B.count (n-j) (P j) := by
    have hjn := mem_range.mp (hI (hJI hj))
    have hlower := primePacketWeight_lower hn0 (show 0 < B.count by omega)
      (Nat.sub_pos_of_lt hjn) (Nat.sub_le n j) (hP j (hJI hj)).2.2
    apply le_trans _ hlower
    apply div_le_div_of_nonneg_right _ (sq_nonneg (n:ℝ))
    have hp := hlarge (P j) (hP j (hJI hj)).1
    have hsquare : y^2 ≤ (P j:ℝ)^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsquare (by linarith)
  have hrough (j : ℕ) : 0 ≤ roughNodeLog n (s+j) := by
    apply sum_nonneg
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp'.one_le))
  have hweighted : c*((n:ℝ)*Real.log s/1000) ≤
      ∑ j ∈ J, primePacketWeight n B.count (n-j) (P j)*roughNodeLog n (s+j) := by
    apply (mul_le_mul_of_nonneg_left hmass hc).trans
    rw [mul_sum]
    exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hweight j hj) (hrough j))
  have hlargeEnergy : 2*((B.count:ℝ)-1)*Real.log s < c*((n:ℝ)*Real.log s/1000) := by
    have hfrac : 2 < y^2/((n:ℝ)*1000) :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    have h := mul_lt_mul_of_pos_right hfrac (mul_pos hapos hT)
    calc
      _ = 2*(((B.count:ℝ)-1)*Real.log s) := by ring
      _ < (y^2/((n:ℝ)*1000))*(((B.count:ℝ)-1)*Real.log s) := h
      _ = _ := by
        dsimp only [c]
        field_simp [hn'.ne']
  have hlog40 : Real.log 40 ≤ 40 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40)]
  have hbudget : ((B.count:ℝ)-1)*
      ((1/2:ℝ)*Real.log s+(31/20:ℝ)*Real.log n+Real.log 40) ≤
      2*((B.count:ℝ)-1)*Real.log s := by
    have hinner : (1/2:ℝ)*Real.log s+(31/20:ℝ)*Real.log n+Real.log 40 ≤
        2*Real.log s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ (B.count:ℝ)-1)]
  exact (hlargeEnergy.trans_le (hweighted.trans (hbound.trans hbudget))).false

end RootBlock

open Filter

/-- The small-number-of-blocks branch of the subpower exclusion. The
prime distribution, local packet occupations, and global energy estimates
are all proved; no external group or arithmetic input remains in this branch. -/
theorem eventually_no_small_count_subpower_block :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      (n:ℝ)^3/(10*Real.log n) < s →
      Real.log ((s:ℝ)+n)/Real.log n < (n:ℝ)^(101/200:ℝ) →
      ∀ _hf : Irreducible (H n (s:ℚ)), ∀ B : RootBlock (H n (s:ℚ)),
        (n:ℝ)^(101/200:ℝ) < B.count := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_prime_reciprocal_interval_lower,
    eventually_primeCounting_lt_mul (by norm_num : (0:ℝ)<1/10000),
    eventually_log_height_of_cubic_div_log,eventually_subpower_square_gt_linear,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 10000,
    eventually_ge_atTop (2:ℕ)] with n hrecip hcount hlog hgrowth hu hn
  intro s hs hheight hf B
  change 10000 ≤ Real.log (n:ℝ) at hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hln : 0 < Real.log (n:ℝ) := by linarith
  have hs0 : (0:ℝ) < s := (by positivity : 0 < (n:ℝ)^3/(10*Real.log n)).trans hs
  have hT := hlog s hs
  have hns : n ≤ s := by
    exact_mod_cast (Real.log_le_log_iff hn0 hs0).mp (by linarith : Real.log (n:ℝ) ≤ Real.log s)
  let y := (n:ℝ)^(101/200:ℝ)
  let S := n.primesLE.filter (fun p : ℕ => y < (p:ℝ))
  have hy : 0 ≤ y := Real.rpow_nonneg hn0.le _
  have hS : S ⊆ n.primesLE := filter_subset _ _
  have hlarge (p : ℕ) (hp : p ∈ S) : y < p := (mem_filter.mp hp).2
  have hsq (p : ℕ) (hp : p ∈ S) : n < p^2 := by
    have hl := hlarge p hp
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have hsquare : y^2 < (p:ℝ)^2 := by nlinarith
    have hnlt : (n:ℝ) < y^2 := by dsimp [y]; nlinarith
    exact_mod_cast hnlt.trans hsquare
  exact lt_of_not_ge (B.not_count_le_of_prime_width_mass hn hns hu hf hy hgrowth hheight.le hT
    (by simpa only [mul_comm,div_eq_mul_inv,one_mul] using hcount) S hS hlarge hsq hrecip)

/-- An absolute natural threshold for the proved branch of the subpower
block obstruction. It is uniform in the parameter and in the block. -/
theorem exists_no_small_count_subpower_block :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℕ,
      (n:ℝ)^3/(10*Real.log n) < s →
      Real.log ((s:ℝ)+n)/Real.log n < (n:ℝ)^(101/200:ℝ) →
      ∀ _hf : Irreducible (H n (s:ℚ)), ∀ B : RootBlock (H n (s:ℚ)),
        (n:ℝ)^(101/200:ℝ) < B.count :=
  eventually_atTop.1 eventually_no_small_count_subpower_block

end Laguerre
