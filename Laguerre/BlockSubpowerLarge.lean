import Laguerre.BlockSubpower
import Laguerre.HeightOnePackets

/-!
# Completing the subpower block obstruction

The prime-width density and smooth-part deletion force a prime exceeding
the degree to divide one of the selected nodes. Actual inertia then rules
out blocks whose size is below the prime-width threshold. Together with
the complementary block-count estimate, this proves the complete subpower
obstruction, uniformly in the polynomial parameter.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Energy Adelic
open scoped Classical

/-- Uniformly in every modulus `d ≥ 2`, the selected prime widths contain
a node with a prime divisor exceeding the degree. The proof combines
the exact width count with smooth-part deletion and logarithmic mass. -/
theorem exists_rough_prime_at_prime_width {n s d : ℕ}
    (hn : 2 ≤ n) (hs : n ≤ s) (hd : 2 ≤ d)
    (hlog : (2999/1000:ℝ)*Real.log n ≤ Real.log s)
    (hcount : (n.primeCounting:ℝ) < (n:ℝ)/10000)
    (S : Finset ℕ) (hS : S ⊆ n.primesLE)
    (hsq : ∀ P ∈ S, n < P^2)
    (hrecip : (67/100:ℝ) < ∑ P ∈ S, 1/(P:ℝ)) :
    ∃ j ∈ primeWidthNodes n d S, ∃ p : ℕ,
      p.Prime ∧ n < p ∧ p ∣ s+j := by
  let I := primeWidthNodes n d S
  have hSprime : ∀ P ∈ S, P.Prime := fun P hP => Nat.prime_of_mem_primesLE (hS hP)
  have hI : I ⊆ range n := primeWidthNodes_subset_range S hSprime
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hT : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1<s by omega))
  have hcardS : (S.card:ℝ) ≤ n.primeCounting := by
    exact_mod_cast (card_le_card hS).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  have hfloor := primeWidths_card_lower (show 0 < d by omega) S hSprime hsq
  rw [←primeWidthNodes_card S hSprime] at hfloor
  change (n:ℝ)*(1-1/(d:ℝ))*(∑ P ∈ S, 1/(P:ℝ))-S.card ≤ I.card at hfloor
  have hhalf : (1/2:ℝ) ≤ 1-1/(d:ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hd'
    linarith
  have hrecip0 : 0 ≤ ∑ P ∈ S, 1/(P:ℝ) := by positivity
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
  by_contra! hnone
  have hzero : ∑ j ∈ J, roughNodeLog n (s+j) = 0 := by
    apply sum_eq_zero
    intro j hj
    unfold roughNodeLog
    apply sum_eq_zero
    intro p hp
    obtain ⟨hpf,hnp⟩ := mem_filter.mp hp
    exact (hnone j (hJI hj) p (Nat.prime_of_mem_primeFactors hpf) hnp
      (Nat.dvd_of_mem_primeFactors hpf)).elim
  rw [hzero] at hmass
  exact (by positivity : 0 < (n:ℝ)*Real.log s/1000).not_ge hmass

namespace RootBlock

/-- The actual inertia obstruction excludes a block of size at most the
prime-width threshold. All local fields and all arithmetic counting are
constructed by the proof. -/
theorem not_size_le_of_prime_width_mass {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ))) {y : ℝ}
    (hheight : Real.log ((s:ℝ)+n)/Real.log n ≤ y)
    (hlog : (2999/1000:ℝ)*Real.log n ≤ Real.log s)
    (hcount : (n.primeCounting:ℝ) < (n:ℝ)/10000)
    (S : Finset ℕ) (hS : S ⊆ n.primesLE)
    (hlarge : ∀ P ∈ S, y < P) (hsq : ∀ P ∈ S, n < P^2)
    (hrecip : (67/100:ℝ) < ∑ P ∈ S, 1/(P:ℝ)) : ¬(B.size:ℝ) ≤ y := by
  intro hBy
  obtain ⟨j,hjI,p,hp,hnp,hnode⟩ := exists_rough_prime_at_prime_width hn hs
    B.size_ge_two hlog hcount S hS hsq hrecip
  have hSprime : ∀ P ∈ S, P.Prime := fun P hP => Nat.prime_of_mem_primesLE (hS hP)
  have hj : j < n := mem_range.mp (primeWidthNodes_subset_range S hSprime hjI)
  obtain ⟨P,hPS,hPN,hnd⟩ := primeWidthNodes_spec S hSprime hjI
  have hP : P.Prime := hSprime P hPS
  have hPb : B.size < P := by exact_mod_cast hBy.trans_lt (hlarge P hPS)
  have hs0 : 0 < s := by omega
  have hepos := hp.factorization_pos_of_dvd (show s+j ≠ 0 by omega) hnode
  have he : (s+j).factorization p < P := by
    exact_mod_cast (large_prime_exponent_lt (show 1<n by omega) hs0 hj hnp).trans
      (hheight.trans_lt (hlarge P hPS))
  have hPe : ¬P ∣ (s+j).factorization p := fun hd => (Nat.le_of_dvd hepos hd).not_gt he
  have hdiv := B.size_dvd_nodeWidth hf hp hnp hs0 hj hnode hP hPb hPN hPe
  have hcop : B.size.Coprime P :=
    (hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by have := B.size_ge_two; omega) hPb)).symm
  apply hnd
  apply hcop.dvd_mul_left.mp
  simpa only [Nat.mul_div_cancel' hPN] using hdiv

end RootBlock

open Filter

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The complete subpower block obstruction, uniform in the parameter.
The prime distribution, both block-count regimes, and the actual inertia
packet action are proved internally. -/
theorem eventually_no_subpower_block :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      (n:ℝ)^3/(10*Real.log n) < s →
      Real.log ((s:ℝ)+n)/Real.log n < (n:ℝ)^(101/200:ℝ) →
      Irreducible (H n (s:ℚ)) → ¬Nonempty (RootBlock (H n (s:ℚ))) := by
  filter_upwards [eventually_no_small_count_subpower_block,
    eventually_prime_reciprocal_interval_lower,
    eventually_primeCounting_lt_mul (by norm_num : (0:ℝ)<1/10000),
    eventually_log_height_of_cubic_div_log,eventually_subpower_square_gt_linear,
    eventually_ge_atTop (2:ℕ)] with n hsmall hrecip hcount hlog hgrowth hn
  intro s hs hheight hf ⟨B⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hs0 : (0:ℝ) < s := (by positivity : 0 < (n:ℝ)^3/(10*Real.log n)).trans hs
  have hT := hlog s hs
  have hns : n ≤ s := by
    exact_mod_cast (Real.log_le_log_iff hn0 hs0).mp (by linarith : Real.log (n:ℝ) ≤ Real.log s)
  let y := (n:ℝ)^(101/200:ℝ)
  let S := n.primesLE.filter (fun P : ℕ => y < (P:ℝ))
  have hy : 0 ≤ y := Real.rpow_nonneg hn0.le _
  have hS : S ⊆ n.primesLE := filter_subset _ _
  have hlarge (P : ℕ) (hP : P ∈ S) : y < P := (mem_filter.mp hP).2
  have hsq (P : ℕ) (hP : P ∈ S) : n < P^2 := by
    have hl := hlarge P hP
    have hP0 : (0:ℝ) ≤ P := Nat.cast_nonneg _
    have hsquare : y^2 < (P:ℝ)^2 := by nlinarith
    have hnlt : (n:ℝ) < y^2 := by dsimp [y]; nlinarith
    exact_mod_cast hnlt.trans hsquare
  have hsize : y < B.size := lt_of_not_ge
    (B.not_size_le_of_prime_width_mass hn hns hf hheight.le hT
      (by simpa only [mul_comm,div_eq_mul_inv,one_mul] using hcount) S hS hlarge hsq hrecip)
  have hcountB : y < B.count := hsmall s hs hheight hf B
  have hprod : (B.size:ℝ)*(B.count:ℝ) = n := by
    exact_mod_cast (B.size_mul_count hf).trans (natDegree_H n (s:ℚ))
  have hmul : y^2 < (B.size:ℝ)*(B.count:ℝ) := by
    have := mul_lt_mul hsize hcountB.le (Real.rpow_pos_of_pos hn0 (101/200:ℝ))
      (Nat.cast_nonneg B.size)
    nlinarith
  dsimp [y] at hmul
  nlinarith

/-- An absolute natural threshold for the full subpower obstruction. -/
theorem exists_no_subpower_block :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℕ,
      (n:ℝ)^3/(10*Real.log n) < s →
      Real.log ((s:ℝ)+n)/Real.log n < (n:ℝ)^(101/200:ℝ) →
      Irreducible (H n (s:ℚ)) → ¬Nonempty (RootBlock (H n (s:ℚ))) :=
  eventually_atTop.1 eventually_no_subpower_block

end Laguerre
