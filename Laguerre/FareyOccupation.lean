import Laguerre.Irreducibility
import Laguerre.UniformArithmeticDeletion
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Selecting and weighing the nodes in the Farey argument

The combinatorial and integer-arithmetic part of Lemma 3.20 is independent
of the choice of a splitting field.  This file selects many packet widths
whose admissible occupations are separated from the proposed factor density,
then applies maximal-valuation deletion to their actual integral nodes.
-/

namespace Laguerre
open Finset Real

/-- A coarse elementary prime-counting bound sufficient for the deletion
argument. It follows from the primorial bound, with no prime number theorem. -/
theorem prime_count_lt_hundredth {n : ℕ} (hn : 0 < n)
    (hu : 10000 ≤ Real.log (n : ℝ)) :
    (n.primesLE.card : ℝ) < (n : ℝ) / 100 := by
  let P := n.primesLE
  let T := P.filter (· ≤ n / 1000)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : T.card ≤ n / 1000 := by
    have hsub : T ⊆ Icc 1 (n / 1000) := by
      intro p hp
      obtain ⟨hpP, hp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpP).2.one_le, hp⟩
    simpa using card_le_card hsub
  have ht' : (T.card : ℝ) ≤ (n : ℝ) / 1000 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (Nat.mul_le_mul_right 1000 ht).trans (Nat.div_mul_le_self n 1000)
  have hlog1000 : Real.log 1000 ≤ 999 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 by norm_num)]
  have hpoint (p : ℕ) (hp : p ∈ P) :
      Real.log n / 2 ≤ Real.log p +
        (if p ≤ n / 1000 then Real.log n / 2 else 0) := by
    have hp' := (Nat.mem_primesLE.mp hp).2
    by_cases h : p ≤ n / 1000
    · rw [if_pos h]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.one_le)]
    · rw [if_neg h, add_zero]
      have hmul : n < p * 1000 :=
        (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 1000)).mp (lt_of_not_ge h)
      have hh := Real.log_le_log hn'
        (show (n : ℝ) ≤ (p : ℝ) * 1000 by exact_mod_cast hmul.le)
      rw [Real.log_mul (by exact_mod_cast hp'.ne_zero) (by norm_num)] at hh
      linarith
  have hsum := sum_le_sum (s := P) hpoint
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
    sum_const, nsmul_eq_mul] at hsum
  change (P.card : ℝ) * _ ≤ _ + (T.card : ℝ) * _ at hsum
  have htheta : ∑ p ∈ P, Real.log p ≤ 3 * (n : ℝ) := by
    have hlog := Real.log_le_log
      (show (0 : ℝ) < primorial n by exact_mod_cast primorial_pos n)
      (show (primorial n : ℝ) ≤ (4 : ℝ)^n by
        exact_mod_cast primorial_le_four_pow n)
    rw [Real.log_pow] at hlog
    have hprod : Real.log (primorial n : ℝ) = ∑ p ∈ P, Real.log p := by
      rw [primorial_eq_prod_primesLE, Nat.cast_prod,
        Real.log_prod (fun p hp => by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero)]
    rw [hprod] at hlog
    have h4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    nlinarith
  have hsmall := mul_le_mul_of_nonneg_right ht'
    (show 0 ≤ Real.log (n : ℝ) / 2 by linarith)
  have hlarge := mul_le_mul_of_nonneg_left hu hn'.le
  apply (mul_lt_mul_iff_left₀ (show 0 < Real.log (n : ℝ) / 2 by linarith)).mp
  change (P.card : ℝ) * (Real.log (n : ℝ) / 2) < _
  nlinarith

/-- An interval contains many integers not divisible by a fixed integer
at least two. We choose one width from each disjoint consecutive pair. -/
theorem exists_many_excluded_widths (n b : ℕ) (hb : 2 ≤ b) :
    ∃ I : Finset ℕ, I ⊆ range n ∧
      7 * (n : ℝ) / 16 - 2 < I.card ∧
      ∀ j ∈ I, (n : ℝ) / 8 ≤ (n - j : ℕ) ∧ ¬ b ∣ n - j := by
  let K := Ico ((n + 15) / 16) (n / 2)
  let w := fun k : ℕ => if b ∣ 2*k then 2*k+1 else 2*k
  have hw (k : ℕ) : 2*k ≤ w k ∧ w k ≤ 2*k+1 := by
    dsimp [w]
    split_ifs <;> omega
  have hnot (k : ℕ) : ¬ b ∣ w k := by
    dsimp [w]
    split_ifs with h
    · intro h'
      have h1 : b ∣ 1 := by
        simpa using Nat.dvd_sub h' h
      have := Nat.le_of_dvd (by decide : 0 < 1) h1
      omega
    · exact h
  have hbounds {k : ℕ} (hk : k ∈ K) : w k < n ∧ n ≤ 8 * w k := by
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hk
    obtain ⟨hwlo, hwhi⟩ := hw k
    omega
  let I := K.image (fun k => n - w k)
  refine ⟨I, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hpos : 0 < w k := by
      have h := hbounds hk
      omega
    have hkn := (hbounds hk).1
    exact mem_range.mpr (by omega)
  · have hinj : Set.InjOn (fun k => n - w k) (K : Set ℕ) := by
      intro k hk l hl heq
      dsimp only at heq
      have hk' := hbounds hk
      have hl' := hbounds hl
      have hk'' := hw k
      have hl'' := hw l
      omega
    rw [show I.card = K.card from card_image_iff.mpr hinj]
    dsimp [K]
    rw [Nat.card_Ico]
    have hnat : 7*n < 16*(n/2 - (n+15)/16)+32 := by omega
    have hreal : (7 : ℝ)*n < 16*(n/2 - (n+15)/16 : ℕ)+32 := by
      exact_mod_cast hnat
    linarith
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hkn := (hbounds hk).1
    rw [Nat.sub_sub_self hkn.le]
    constructor
    · apply (div_le_iff₀ (by norm_num)).mpr
      simpa only [mul_comm] using (show (n : ℝ) ≤ 8 * w k by exact_mod_cast (hbounds hk).2)
    · exact hnot k

/-- Reducing an admissible packet occupation gives a coprime numerator and
denominator; the denominator is at most its positive valuation exponent. -/
theorem reduced_packet_occupation {N k e : ℕ} (hN : 0 < N) (he : 0 < e)
    (hk : N ∣ k*e) :
    ∃ a b : ℕ, 0 < b ∧ a.Coprime b ∧ b ≤ e ∧
      (k : ℝ)/N = (a : ℝ)/b := by
  let g := k.gcd N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  have hk' : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)
  have hN' : g*(N/g) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right k N)
  have hb : 0 < N/g :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right k N)) hg
  refine ⟨k/g, N/g, hb, Nat.coprime_div_gcd_div_gcd hg,
    Nat.le_of_dvd he (packet_denominator hN hk).2, ?_⟩
  apply (div_eq_div_iff (by exact_mod_cast hN.ne') (by exact_mod_cast hb.ne')).mpr
  exact_mod_cast (show k*(N/g) = (k/g)*N by
    calc
      _ = (g*(k/g))*(N/g) := congrArg (fun t => t*(N/g)) hk'.symm
      _ = (k/g)*(g*(N/g)) := by ring
      _ = _ := by rw [hN'])

/-- The width-selection step in Lemma 3.20. There are more than
`7n/16 - 2` nodes, all with width at least `n/8`, on which every admissible
packet occupation stays a definite distance from the factor density. -/
theorem exists_farey_nodes (n : ℕ) {A x : ℝ} (_hA : 0 < A)
    (_hx : 0 < x) (hxhalf : x ≤ 1/2) :
    let η := min (x/2) (1/(4*A^2))
    ∃ I : Finset ℕ, I ⊆ range n ∧
      7*(n : ℝ)/16-2 < I.card ∧
      ∀ j ∈ I, (n : ℝ)/8 ≤ (n-j : ℕ) ∧
        ∀ k e : ℕ, 0 < e → (e : ℝ) ≤ A → n-j ∣ k*e →
          η ≤ |(k : ℝ)/(n-j : ℕ)-x| := by
  let η := min (x/2) (1/(4*A^2))
  change ∃ I : Finset ℕ, I ⊆ range n ∧ _ ∧ ∀ j ∈ I, _ ∧ _
  have hηx : η ≤ x/2 := min_le_left _ _
  have hηA : η ≤ 1/(4*A^2) := min_le_right _ _
  by_cases hc : ∃ a b : ℕ, 0 < b ∧ (b : ℝ) ≤ A ∧ a.Coprime b ∧
      |(a : ℝ)/b-x| < η
  · obtain ⟨a,b,hb,hbA,hcop,hclose⟩ := hc
    have hb2 : 2 ≤ b := by
      by_contra! h
      have hb1 : b = 1 := by omega
      rw [hb1, Nat.cast_one, div_one] at hclose
      obtain ⟨hlo,hhi⟩ := abs_lt.mp hclose
      have ha0 : (0 : ℝ) < a := by linarith
      have ha1 : (a : ℝ) < 1 := by linarith
      have : 0 < a ∧ a < 1 := by exact_mod_cast And.intro ha0 ha1
      omega
    obtain ⟨I,hI,hcard,hgap⟩ := exists_many_excluded_widths n b hb2
    refine ⟨I,hI,hcard,?_⟩
    intro j hj
    obtain ⟨hwidth,hnot⟩ := hgap j hj
    refine ⟨hwidth,?_⟩
    intro k e he heA hke
    have hN : 0 < n-j := by have := mem_range.mp (hI hj); omega
    exact excluded_width_gap hN he hke heA hb hbA hcop hnot hηA hclose
  · obtain ⟨I,hI,hcard,hgap⟩ := exists_many_excluded_widths n 2 (by decide)
    refine ⟨I,hI,hcard,?_⟩
    intro j hj
    refine ⟨(hgap j hj).1,?_⟩
    intro k e he heA hke
    have hN : 0 < n-j := by have := mem_range.mp (hI hj); omega
    obtain ⟨a,b,hb,hcop,hbe,heq⟩ := reduced_packet_occupation hN he hke
    by_contra! h
    apply hc
    refine ⟨a,b,hb,(show (b : ℝ) ≤ e by exact_mod_cast hbe).trans heA,hcop,?_⟩
    rwa [← heq]

/-- A prime greater than the degree has a valuation exponent smaller than
`log (s+n) / log n` at every node `s+j`, `j<n`. -/
theorem large_prime_exponent_lt {n s j p : ℕ} (hn : 1 < n) (hs : 0 < s)
    (hj : j < n) (hp : n < p) :
    ((s+j).factorization p : ℝ) < Real.log ((s : ℝ)+n) / Real.log n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hnode : 0 < s+j := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpow : p ^ (s+j).factorization p ≤ s+j :=
    Nat.le_of_dvd hnode (Nat.ordProj_dvd (s+j) p)
  have hh := Real.log_le_log (pow_pos hp' _)
    (show (p : ℝ) ^ (s+j).factorization p ≤ (s+j : ℕ) by exact_mod_cast hpow)
  rw [Real.log_pow] at hh
  have hlognp : Real.log (n : ℝ) ≤ Real.log p :=
    Real.log_le_log (by linarith) (by exact_mod_cast hp.le)
  have hmul := mul_le_mul_of_nonneg_left hlognp
    (show (0 : ℝ) ≤ (s+j).factorization p by positivity)
  have hstrict : Real.log (s+j : ℕ) < Real.log ((s : ℝ)+n) :=
    Real.log_lt_log (by exact_mod_cast hnode)
      (by exact_mod_cast (show s+j < s+n by omega))
  apply (lt_div_iff₀ (Real.log_pos hn')).mpr
  linarith

/-- The logarithm of the part of an integer supported on primes greater
than the degree. -/
noncomputable def roughNodeLog (n m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors.filter (n < ·), (m.factorization p : ℝ) * Real.log p

/-- Splitting the logarithmic factorization at the degree. -/
theorem node_log_split (n m : ℕ) :
    Real.log m = (∑ p ∈ n.primesLE, (m.factorization p : ℝ) * Real.log p) +
      roughNodeLog n m := by
  let t := fun p : ℕ => (m.factorization p : ℝ) * Real.log p
  have hsub : m.primeFactors.filter (· ≤ n) ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hpm,hpn⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpn,Nat.prime_of_mem_primeFactors hpm⟩
  have heq : ∑ p ∈ m.primeFactors.filter (· ≤ n), t p = ∑ p ∈ n.primesLE, t p := by
    apply sum_subset hsub
    intro p hp hnmem
    have hp' := (Nat.mem_primesLE.mp hp).1
    have hnot : p ∉ m.primeFactors := by simpa [hp'] using hnmem
    simp [t,Finsupp.notMem_support_iff.mp (show p ∉ m.factorization.support from hnot)]
  rw [Real.log_nat_eq_sum_factorization]
  change (∑ p ∈ m.primeFactors, t p) = _
  rw [← sum_filter_add_sum_filter_not m.primeFactors (· ≤ n) t, heq]
  simp only [not_le]
  rfl

private theorem log_smooth_part (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    Real.log ((∏ p ∈ P, p ^ m.factorization p : ℕ) : ℝ) =
      ∑ p ∈ P, (m.factorization p : ℝ) * Real.log p := by
  rw [Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro p hp
    rw [Nat.cast_pow,Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (hP p hp).ne_zero

/-- The total logarithmic contribution of the retained small-prime parts
is bounded by a factorial, as soon as maximal-valuation deletion applies. -/
theorem smooth_node_log_bound {n s : ℕ} (J : Finset ℕ)
    (hdiv : (∏ j ∈ J, ∏ p ∈ n.primesLE, p^(s+j).factorization p) ∣ (n-1).factorial) :
    (∑ j ∈ J, ∑ p ∈ n.primesLE, ((s+j).factorization p : ℝ) * Real.log p) ≤
      Real.log ((n-1).factorial : ℝ) := by
  let S := fun j : ℕ => ∏ p ∈ n.primesLE, p^(s+j).factorization p
  have hpos (j : ℕ) : 0 < S j := by
    apply prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hh := Real.log_le_log
    (show (0 : ℝ) < ∏ j ∈ J, S j by exact_mod_cast prod_pos (fun j _ => hpos j))
    (show ((∏ j ∈ J, S j : ℕ) : ℝ) ≤ (n-1).factorial by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdiv)
  rw [Nat.cast_prod,Real.log_prod (fun j _ => by exact_mod_cast (hpos j).ne')] at hh
  simp_rw [S,log_smooth_part n.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)] at hh
  exact hh

/-- The retained actual nodes have a large logarithmic contribution from
primes greater than the degree. The constant `1/50` is the one in Lemma 3.20. -/
theorem rough_node_log_mass {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    (J : Finset ℕ) (hcard : (21/50 : ℝ)*n < J.card)
    (hdiv : (∏ j ∈ J, ∏ p ∈ n.primesLE, p^(s+j).factorization p) ∣ (n-1).factorial) :
    (n : ℝ)/50 * Real.log s < ∑ j ∈ J, roughNodeLog n (s+j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hls : (5/2 : ℝ)*Real.log n ≤ Real.log s := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hbig
    rwa [Real.log_rpow hn'] at h
  have hlspos : 0 < Real.log (s : ℝ) := by linarith
  have hnode := sum_le_sum (s := J) (fun j _ =>
    Real.log_le_log hs' (show (s : ℝ) ≤ (s+j : ℕ) by exact_mod_cast Nat.le_add_right s j))
  simp only [sum_const,nsmul_eq_mul] at hnode
  have hsum : (∑ j ∈ J, Real.log (s+j : ℕ)) =
      (∑ j ∈ J, ∑ p ∈ n.primesLE, ((s+j).factorization p : ℝ)*Real.log p) +
      ∑ j ∈ J, roughNodeLog n (s+j) := by
    simp_rw [node_log_split n (s+_),sum_add_distrib]
  rw [hsum] at hnode
  have hsmooth := smooth_node_log_bound J hdiv
  have hfacnat : (n-1).factorial ≤ n^n :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans (Nat.factorial_le_pow n)
  have hfac := Real.log_le_log
    (show (0 : ℝ) < (n-1).factorial by exact_mod_cast Nat.factorial_pos _)
    (show ((n-1).factorial : ℝ) ≤ (n : ℝ)^n by exact_mod_cast hfacnat)
  rw [Real.log_pow] at hfac
  have hstrict := mul_lt_mul_of_pos_right hcard hlspos
  have hgrowth := mul_le_mul_of_nonneg_left hls hn'.le
  nlinarith

/-- Unconditional node selection, maximal-valuation deletion, and rough-part
mass in the Farey argument. The remaining analytic input is the relation
between packet occupations and the global energy of the factor. -/
theorem exists_farey_rough_nodes {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {x : ℝ} (hx : 0 < x) (hxhalf : x ≤ 1/2) :
    let A := Real.log ((s : ℝ)+n) / Real.log n
    let η := min (x/2) (1/(4*A^2))
    ∃ J : Finset ℕ, J ⊆ range n ∧
      (n : ℝ)/50*Real.log s < ∑ j ∈ J, roughNodeLog n (s+j) ∧
      ∀ j ∈ J, (n : ℝ)/8 ≤ (n-j : ℕ) ∧
        ∀ k e : ℕ, 0 < e → (e : ℝ) ≤ A → n-j ∣ k*e →
          η ≤ |(k : ℝ)/(n-j : ℕ)-x| := by
  let A := Real.log ((s : ℝ)+n) / Real.log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := (Real.log_pos_iff hn'.le).mp (by linarith)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hA : 0 < A := div_pos (Real.log_pos (by linarith)) (by linarith)
  obtain ⟨I,hI,hcard,hgap⟩ := exists_farey_nodes n hA hx hxhalf
  obtain ⟨J,hJI,hdel,hdiv⟩ := exists_smooth_node_deletion I n.primesLE hI
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hprime := prime_count_lt_hundredth hn hu
  have hnlarge : (400 : ℝ) ≤ n := by
    have hlog := Real.log_le_sub_one_of_pos hn'
    linarith
  have hcardJ : (21/50 : ℝ)*n < J.card := by
    have hdel' : (I.card : ℝ) ≤ J.card + n.primesLE.card := by exact_mod_cast hdel
    linarith
  refine ⟨J,hJI.trans hI,rough_node_log_mass hn hs hu hbig J hcardJ hdiv,?_⟩
  intro j hj
  exact hgap j (hJI hj)

/-- A prime larger than the degree belongs to at most one of the parameter
nodes. This is why the packet energies can be summed without repetition. -/
theorem large_prime_node_unique {n s p i j : ℕ} (hi : i < n) (hj : j < n)
    (hp : n < p) (hpi : p ∣ s+i) (hpj : p ∣ s+j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hd : p ∣ j-i := by
      simpa only [show s+j-(s+i) = j-i by omega] using Nat.dvd_sub hpj hpi
    have := Nat.le_of_dvd (by omega : 0 < j-i) hd
    omega
  · exact hij
  · have hd : p ∣ i-j := by
      simpa only [show s+i-(s+j) = i-j by omega] using Nat.dvd_sub hpi hpj
    have := Nat.le_of_dvd (by omega : 0 < i-j) hd
    omega

/-- The contributions of all prime packets above the degree, expressed in
terms of their occupations. The local energy theorem identifies each
summand with the corresponding normalized prime energy. -/
noncomputable def packetEnergySum (n s : ℕ) (x : ℝ) (k : ℕ → ℕ → ℕ) : ℝ :=
  ∑ j ∈ range n, ∑ p ∈ (s+j).primeFactors.filter (n < ·),
    (n-j : ℕ) * ((k j p : ℝ)/(n-j : ℕ)-x)^2 *
      ((s+j).factorization p : ℝ) * Real.log p

/-- The analytic lower bound at the end of the Farey argument follows
from the proved width selection and logarithmic mass. The occupation
divisibility is the precise remaining local arithmetic input. -/
theorem farey_packet_energy_lower {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {x : ℝ} (hx : 0 < x) (hxhalf : x ≤ 1/2) (k : ℕ → ℕ → ℕ)
    (hocc : ∀ j < n, ∀ p ∈ (s+j).primeFactors, n < p →
      n-j ∣ k j p * (s+j).factorization p) :
    let A := Real.log ((s : ℝ)+n) / Real.log n
    let η := min (x/2) (1/(4*A^2))
    (n : ℝ)^2 * η^2 / 400 * Real.log s < packetEnergySum n s x k := by
  let A := Real.log ((s : ℝ)+n) / Real.log n
  let η := min (x/2) (1/(4*A^2))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : 1 < n := by
    have hlog := Real.log_pos_iff hn'.le
    exact_mod_cast hlog.mp (show 0 < Real.log (n : ℝ) by linarith)
  have hA : 0 < A := div_pos (Real.log_pos (by
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
    linarith)) (by linarith)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨J,hJ,hmass,hgap⟩ := exists_farey_rough_nodes hn hs hu hbig hx hxhalf
  let t := fun j p : ℕ => (n-j : ℕ) * ((k j p : ℝ)/(n-j : ℕ)-x)^2 *
    ((s+j).factorization p : ℝ) * Real.log p
  have ht (j p : ℕ) (hp : p ∈ (s+j).primeFactors) : 0 ≤ t j p := by
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    dsimp [t]
    positivity
  have hterm (j : ℕ) (hj : j ∈ J) (p : ℕ)
      (hp : p ∈ (s+j).primeFactors.filter (n < ·)) :
      ((n : ℝ)/8*η^2) * (((s+j).factorization p : ℝ)*Real.log p) ≤ t j p := by
    obtain ⟨hpf,hpn⟩ := mem_filter.mp hp
    have hjn := mem_range.mp (hJ hj)
    have he : 0 < (s+j).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpf)
    have heA := large_prime_exponent_lt hn1 hs hjn hpn
    have hg := (hgap j hj).2 (k j p) ((s+j).factorization p) he heA.le
      (hocc j hjn p hpf hpn)
    have hsq : η^2 ≤ ((k j p : ℝ)/(n-j : ℕ)-x)^2 := by
      nlinarith [sq_abs ((k j p : ℝ)/(n-j : ℕ)-x)]
    have hw := (hgap j hj).1
    have hbase := mul_le_mul hw hsq (sq_nonneg η) (by positivity : (0 : ℝ) ≤ (n-j : ℕ))
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).one_le)
    have hmul := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ ((s+j).factorization p : ℝ)*Real.log p by positivity)
    simpa only [t,mul_assoc] using hmul
  have hsum := sum_le_sum (s := J) (fun j hj =>
    sum_le_sum (s := (s+j).primeFactors.filter (n < ·)) (fun p hp => hterm j hj p hp))
  simp only [← mul_sum] at hsum
  change ((n : ℝ)/8*η^2) * (∑ j ∈ J, roughNodeLog n (s+j)) ≤ _ at hsum
  have hall : (∑ j ∈ J, ∑ p ∈ (s+j).primeFactors.filter (n < ·), t j p) ≤
      packetEnergySum n s x k := by
    apply sum_le_sum_of_subset_of_nonneg hJ
    intro j _ _
    exact sum_nonneg (fun p hp => ht j p (mem_filter.mp hp).1)
  have hstrict := mul_lt_mul_of_pos_left hmass
    (show 0 < (n : ℝ)/8*η^2 by positivity)
  have heq : ((n : ℝ)/8*η^2) * ((n : ℝ)/50*Real.log s) =
      (n : ℝ)^2*η^2/400*Real.log s := by ring
  rw [heq] at hstrict
  exact hstrict.trans_le (hsum.trans hall)

/-- Lemma 3.20 reduced to its two genuine energy inputs: the local packet
occupation divisibility and the global upper bound for their total energy.
All width counting, deletion, exponent bounds and Farey comparisons are
proved in this file. -/
theorem farey_dichotomy_of_packet_bound {n s d : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    (hd : 0 < d) (hdhalf : 2*d ≤ n) (k : ℕ → ℕ → ℕ)
    (hocc : ∀ j < n, ∀ p ∈ (s+j).primeFactors, n < p →
      n-j ∣ k j p * (s+j).factorization p)
    (henergy : packetEnergySum n s ((d : ℝ)/n) k <
      3*(n : ℝ)*((d : ℝ)/n)*(1-(d : ℝ)/n)*Real.log s) :
    (d : ℝ) < 4800 ∨ ((n : ℝ)/4800)^(1/4 : ℝ) <
      Real.log ((s : ℝ)+n) / Real.log n := by
  let x := (d : ℝ)/n
  let A := Real.log ((s : ℝ)+n) / Real.log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 < x := div_pos (by exact_mod_cast hd) hn'
  have hxhalf : x ≤ 1/2 := by
    apply (div_le_iff₀ hn').mpr
    have h := (show 2*(d : ℝ) ≤ n by exact_mod_cast hdhalf)
    linarith
  have hA : 0 < A := div_pos (Real.log_pos (by
    have hn1 : (1 : ℝ) < n := (Real.log_pos_iff hn'.le).mp (by linarith)
    linarith)) (by linarith)
  have hlo := farey_packet_energy_lower hn hs hu hbig hx hxhalf k hocc
  have hls : 0 < Real.log (s : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hbig
    rw [Real.log_rpow hn'] at h
    linarith
  have hcombined := hlo.trans henergy
  have hnumeric : (n : ℝ) * (min (x/2) (1/(4*A^2)))^2 < 1200*x*(1-x) := by
    have hcancel := (mul_lt_mul_iff_left₀ hls).mp hcombined
    change (n : ℝ)^2 * (min (x/2) (1/(4*A^2)))^2 / 400 < 3*n*x*(1-x) at hcancel
    apply (mul_lt_mul_iff_left₀ hn').mp
    nlinarith
  rcases farey_energy_dichotomy hx hA hnumeric with hdeg | hpow
  · left
    simpa only [x,mul_div_cancel₀ _ hn'.ne'] using hdeg
  · right
    have hroot : (((n : ℝ)/4800)^(1/4 : ℝ))^4 = (n : ℝ)/4800 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    by_contra! h
    have hh := pow_le_pow_left₀ hA.le h 4
    rw [hroot] at hh
    linarith

end Laguerre
