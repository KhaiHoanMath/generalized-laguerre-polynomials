import Laguerre.BoundedPrimeLogarithms
import Laguerre.UniformIrreducibility
import Laguerre.SmallPrimeSupport

/-!
# The prime rank of a possible reducible specialization

The complete Baker–Wüstholz theorem and the proved low-height range give
an explicit necessary growing-rank bound at one absolute degree threshold.
At most five primes in the small-radical pair can be at least the degree,
so the required growing support already occurs among the smaller primes.
Fixed-rank versions are also provided, with thresholds depending on the
prescribed rank. These restrictions do not discharge the varying-rank
Matveev input.
-/

namespace Laguerre
open Real Polynomial UniqueFactorizationMonoid

private theorem bounded_rank_eventually_rpow_exceeds {t M : ℝ}
    (ht : 0<t) (hM : 0<M) :
    ∃ N : ℕ, 2≤N ∧ ∀ n : ℕ, N≤n → M<(n:ℝ)^t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (exp (log M/t))
  refine ⟨max 2 k, le_max_left _ _, ?_⟩
  intro n hn
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hkn : k≤n := (le_max_right _ _).trans hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hcut := (Real.lt_log_iff_exp_lt hn').mpr
    (hk.trans_le (by exact_mod_cast hkn))
  have h := (div_lt_iff₀ ht).mp hcut
  rw [Real.rpow_def_of_pos hn']
  exact (Real.log_lt_iff_lt_exp hM).mp h

/-- A small-radical pair among the first four nodes has subpolynomial
logarithmic height if its number of distinct primes is bounded in advance.
The primes themselves and the positive parameter remain unrestricted. -/
theorem bounded_rank_four_fiber_height (R : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, 2≤N ∧ ∀ n s i j : ℕ, N≤n → 0<s → i<j → j≤3 →
      radical ((s+i)*(s+j)) < n^6 →
      ((s+i)*(s+j)).primeFactors.card ≤ R → log s < (n:ℝ)^ε := by
  let t := ε/2
  let η := t/12
  have ht : 0<t := by dsimp [t]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  have hηeq : (6:ℝ)*(2*η)=t := by dsimp [η]; ring
  have htt : t+t=ε := by dsimp [t]; ring
  obtain ⟨D,hD,hheight⟩ := nearby_height_of_bounded_prime_rank R hη
  let M := 6+D
  have hM : 0<M := by dsimp [M]; linarith
  obtain ⟨N,hN,hcut⟩ := bounded_rank_eventually_rpow_exceeds ht hM
  refine ⟨N,hN,?_⟩
  intro n s i j hn hs hij hj hrad hRank
  have hn2 := hN.trans hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  let x := s+i
  let h := j-i
  have hx : 0<x := by dsimp [x]; omega
  have hh : 0<h := by dsimp [h]; omega
  have hxy : x+h=s+j := by dsimp [x,h]; omega
  have hRank' : (x*(x+h)).primeFactors.card ≤ R := by
    simpa only [hxy] using hRank
  have hfit := hheight x h hx hh hRank'
  rw [hxy] at hfit
  have hsx : log s ≤ log x := Real.log_le_log hs'
    (by exact_mod_cast (Nat.le_add_right s i))
  have hhlog : log h ≤ 2 := by
    have hh' : (0:ℝ)<h := by exact_mod_cast hh
    have hle : (h:ℝ)≤3 := by exact_mod_cast (show h≤3 by dsimp [h]; omega)
    have hlog := Real.log_le_log hh' hle
    have hlog3 := Real.log_le_sub_one_of_pos (x:=(3:ℝ)) (by norm_num)
    linarith
  let Z := (n:ℝ)^t
  have hZ : 1≤Z := Real.one_le_rpow hn1 ht.le
  have hZpos : 0<Z := by linarith
  have hZbig : M<Z := hcut n hn
  have hZ2 : (n:ℝ)^ε=Z*Z := by rw [←htt,Real.rpow_add hn']
  have hr : ((radical (x*(s+j)):ℕ):ℝ)≤(n:ℝ)^(6:ℝ) := by
    simpa only [Real.rpow_ofNat] using
      (show ((radical (x*(s+j)):ℕ):ℝ)≤(n:ℝ)^6 by exact_mod_cast hrad.le)
  have hradpow := Real.rpow_le_rpow (by positivity) hr (show 0≤2*η by positivity)
  rw [←Real.rpow_mul hn'.le,hηeq] at hradpow
  have hDprod := mul_le_mul_of_nonneg_left hradpow (show 0≤D by linarith)
  change D*_≤D*Z at hDprod
  have hbound : log s ≤ M*Z := by dsimp only [M]; nlinarith
  exact (hbound.trans_lt (mul_lt_mul_of_pos_right hZbig hZpos)).trans_eq hZ2.symm

/-- An unconditional arithmetic criterion: every small-radical pair
among the first four nodes may have arbitrary primes, but at most `R`
of them. The threshold is uniform in the parameter and all those primes. -/
theorem exists_irreducible_of_bounded_four_fiber_rank (R : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (∀ i j : ℕ, i<j → j≤3 → radical ((s+i)*(s+j)) < n^6 →
        ((s+i)*(s+j)).primeFactors.card ≤ R) →
      Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nh,_,hheight⟩ := bounded_rank_four_fiber_height R
    (ε:=1/8) (by norm_num)
  obtain ⟨Ns,hsmall⟩ := exists_small_parameter_irreducible
  refine ⟨max Nh (max Ns (3^10000)),?_⟩
  intro n s hn hs hRank
  have hNh : Nh≤n := (le_max_left ..).trans hn
  have hNs : Ns≤n := (le_max_left Ns _).trans
    ((le_max_right ..).trans hn)
  have hNu : 3^10000≤n := (le_max_right Ns _).trans
    ((le_max_right ..).trans hn)
  obtain ⟨hn0,hu⟩ := log_degree_of_exp_threshold hNu
  apply irreducible_from_two_estimates n s hn0 hs hu
    (hsmall n s hNs hs)
  intro hred
  have hn2 : 2≤n := by
    by_contra! h
    have hn1 : n=1 := by omega
    norm_num [hn1] at hu
  obtain ⟨i,j,hij,hj,hrad⟩ := four_fiber_integral hn2 hs hred
  exact hheight n s i j hNh hs hij hj hrad (hRank i j hij hj hrad)

/-- Consequently the prime rank of a four-fiber obstruction to
irreducibility must tend to infinity with the degree. The conclusion
contains the actual nearby nodes and the exact radical bound. -/
theorem exists_reducible_four_fiber_rank_gt (R : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      ¬Irreducible (H n (s:ℚ)) →
      ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((s+i)*(s+j)) < n^6 ∧
        R < ((s+i)*(s+j)).primeFactors.card := by
  obtain ⟨N,hN⟩ := exists_irreducible_of_bounded_four_fiber_rank R
  refine ⟨N,?_⟩
  intro n s hn hs hred
  by_contra! h
  apply hred
  apply hN n s hn hs
  intro i j hij hj hrad
  exact h i j hij hj hrad

/-- A growing rank is allowed: the four-fiber height bound remains
unconditional when `4096(r+2)log(r+2) ≤ log n`. The threshold is absolute,
independent of `r`, the prime bases, and the positive parameter. -/
theorem growing_rank_four_fiber_height :
    ∃ N : ℕ, 2≤N ∧ ∀ n s i j : ℕ, N≤n → 0<s → i<j → j≤3 →
      radical ((s+i)*(s+j)) < n^6 →
      (let r := ((s+i)*(s+j)).primeFactors.card
       4096*((r:ℝ)+2)*log ((r:ℝ)+2)≤log n) →
      log s < (n:ℝ)^(1/8:ℝ) := by
  obtain ⟨D,hD,hheight⟩ := nearby_height_of_bounded_prime_rank_uniform
    (η:=1/384) (by norm_num)
  let M := 6+D
  have hM : 0<M := by dsimp [M]; linarith
  obtain ⟨N,hN,hcut⟩ := bounded_rank_eventually_rpow_exceeds
    (t:=1/16) (by norm_num) hM
  refine ⟨N,hN,?_⟩
  intro n s i j hn hs hij hj hrad hRank
  have hn2 := hN.trans hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  let x := s+i
  let h := j-i
  let r := ((s+i)*(s+j)).primeFactors.card
  have hx : 0<x := by dsimp [x]; omega
  have hh : 0<h := by dsimp [h]; omega
  have hxy : x+h=s+j := by dsimp [x,h]; omega
  have hRank' : (x*(x+h)).primeFactors.card≤r := by simp only [hxy]; exact le_rfl
  have hfit := hheight r x h hx hh hRank'
  rw [hxy] at hfit
  have hsx : log s ≤ log x := Real.log_le_log hs'
    (by exact_mod_cast (Nat.le_add_right s i))
  have hhlog : log h ≤ 2 := by
    have hh' : (0:ℝ)<h := by exact_mod_cast hh
    have hle : (h:ℝ)≤3 := by exact_mod_cast (show h≤3 by dsimp [h]; omega)
    have hlog := Real.log_le_log hh' hle
    have hlog3 := Real.log_le_sub_one_of_pos (x:=(3:ℝ)) (by norm_num)
    linarith
  have hcoef := LaguerreBWRational.boundedRankBWConstant_sq_le_degree_rpow hn' r hRank
  have hr : ((radical (x*(s+j)):ℕ):ℝ)≤(n:ℝ)^(6:ℝ) := by
    simpa only [Real.rpow_ofNat] using
      (show ((radical (x*(s+j)):ℕ):ℝ)≤(n:ℝ)^6 by exact_mod_cast hrad.le)
  have hradpow := Real.rpow_le_rpow (by positivity) hr
    (by norm_num : (0:ℝ)≤2*(1/384))
  rw [←Real.rpow_mul hn'.le] at hradpow
  norm_num at hradpow
  have hD0 : 0≤D := by linarith
  have hprod : D*(LaguerreBWRational.boundedRankBWConstant r)^2*
      (((radical (x*(s+j)):ℕ):ℝ)^(2*(1/384):ℝ)) ≤ D*(n:ℝ)^(1/16:ℝ) := by
    calc
      _ ≤ D*(n:ℝ)^(1/32:ℝ)*(n:ℝ)^(1/32:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hcoef hD0) (by norm_num; exact hradpow)
          (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg hD0 (Real.rpow_nonneg hn'.le _))
      _ = _ := by rw [mul_assoc,←Real.rpow_add hn']; norm_num
  let Z := (n:ℝ)^(1/16:ℝ)
  have hZ : 1≤Z := Real.one_le_rpow hn1 (by norm_num)
  have hZpos : 0<Z := by linarith
  have hZbig : M<Z := hcut n hn
  have hZ2 : (n:ℝ)^(1/8:ℝ)=Z*Z := by
    dsimp [Z]
    rw [←Real.rpow_add hn']
    norm_num
  have hbound : log s ≤ M*Z := by dsimp only [M]; nlinarith
  exact (hbound.trans_lt (mul_lt_mul_of_pos_right hZbig hZpos)).trans_eq hZ2.symm

/-- Every small-radical four-fiber pair belonging to a sufficiently
large reducible specialization has logarithmic prime rank bounded below.
This assertion has one absolute degree threshold. -/
theorem exists_reducible_four_fiber_rank_lower_bound :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → ¬Irreducible (H n (s:ℚ)) →
      ∀ i j : ℕ, i<j → j≤3 → radical ((s+i)*(s+j)) < n^6 →
      (let r := ((s+i)*(s+j)).primeFactors.card
       log n < 4096*((r:ℝ)+2)*log ((r:ℝ)+2)) := by
  obtain ⟨Nh,_,hheight⟩ := growing_rank_four_fiber_height
  obtain ⟨Ns,hsmall⟩ := exists_small_parameter_irreducible
  refine ⟨max Nh (max Ns (3^10000)),?_⟩
  intro n s hn hs hred i j hij hj hrad
  have hNh : Nh≤n := (le_max_left ..).trans hn
  have hNs : Ns≤n := (le_max_left Ns _).trans ((le_max_right ..).trans hn)
  have hNu : 3^10000≤n := (le_max_right Ns _).trans ((le_max_right ..).trans hn)
  obtain ⟨hn0,hu⟩ := log_degree_of_exp_threshold hNu
  dsimp only
  by_contra! hRank
  have hheight' := hheight n s i j hNh hs hij hj hrad hRank
  exact hred (irreducible_from_two_estimates n s hn0 hs hu
    (hsmall n s hNs hs) (fun _ => hheight'))

/-- The actual four-fiber obstruction has simultaneously small radical
and large rank. The form `r log r ≳ log n` records the precise surviving
loss in the ordinary Baker–Wüstholz route. -/
theorem exists_reducible_four_fiber_growing_rank :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → ¬Irreducible (H n (s:ℚ)) →
      ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((s+i)*(s+j)) < n^6 ∧
      (let r := ((s+i)*(s+j)).primeFactors.card
       log n < 4096*((r:ℝ)+2)*log ((r:ℝ)+2)) := by
  obtain ⟨N,hN⟩ := exists_reducible_four_fiber_rank_lower_bound
  refine ⟨max N 2,?_⟩
  intro n s hn hs hred
  have hnN : N≤n := (le_max_left ..).trans hn
  have hn2 : 2≤n := (le_max_right ..).trans hn
  obtain ⟨i,j,hij,hj,hrad⟩ := four_fiber_integral hn2 hs hred
  exact ⟨i,j,hij,hj,hrad,hN n s hnN hs hred i j hij hj hrad⟩

/-- The required growing rank already occurs among primes strictly below
the degree. Every small-radical pair of a sufficiently large reducible
specialization satisfies this bound, with one absolute degree threshold. -/
theorem exists_reducible_four_fiber_small_prime_rank_lower_bound :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → ¬Irreducible (H n (s:ℚ)) →
      ∀ i j : ℕ, i<j → j≤3 → radical ((s+i)*(s+j)) < n^6 →
      (let q := (((s+i)*(s+j)).primeFactors.filter (· < n)).card
       log n < 4096*((q:ℝ)+7)*log ((q:ℝ)+7)) := by
  obtain ⟨N,hN⟩ := exists_reducible_four_fiber_rank_lower_bound
  refine ⟨max N 2,?_⟩
  intro n s hn hs hred i j hij hj hrad
  have hnN : N≤n := (le_max_left ..).trans hn
  have hn2 : 2≤n := (le_max_right ..).trans hn
  have h := hN n s hnN hs hred i j hij hj hrad
  let r := ((s+i)*(s+j)).primeFactors.card
  let q := (((s+i)*(s+j)).primeFactors.filter (· < n)).card
  change log n < 4096*((r:ℝ)+2)*log ((r:ℝ)+2) at h
  change log n < 4096*((q:ℝ)+7)*log ((q:ℝ)+7)
  have hcard : r ≤ q+5 := (primeFactors_card_le_small_add_five hn2 hrad).2
  have hcast : (r:ℝ) ≤ (q:ℝ)+5 := by exact_mod_cast hcard
  have hr0 : (0:ℝ)<(r:ℝ)+2 := by positivity
  have hrq : (r:ℝ)+2 ≤ (q:ℝ)+7 := by linarith
  have hlog0 : 0≤log ((r:ℝ)+2) := Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hprod := mul_le_mul hrq (Real.log_le_log hr0 hrq) hlog0
    (by positivity : (0:ℝ)≤(q:ℝ)+7)
  exact h.trans_le (by nlinarith only [hprod])

/-- A reducible member must have an actual first-four-node pair with
small radical, at most five prime divisors at least the degree, and
logarithmically growing support among the smaller primes. -/
theorem exists_reducible_four_fiber_small_prime_rank :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → ¬Irreducible (H n (s:ℚ)) →
      ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((s+i)*(s+j)) < n^6 ∧
      (((s+i)*(s+j)).primeFactors.filter (n ≤ ·)).card ≤ 5 ∧
      (let q := (((s+i)*(s+j)).primeFactors.filter (· < n)).card
       log n < 4096*((q:ℝ)+7)*log ((q:ℝ)+7)) := by
  obtain ⟨N,hN⟩ := exists_reducible_four_fiber_small_prime_rank_lower_bound
  refine ⟨max N 2,?_⟩
  intro n s hn hs hred
  have hnN : N≤n := (le_max_left ..).trans hn
  have hn2 : 2≤n := (le_max_right ..).trans hn
  obtain ⟨i,j,hij,hj,hrad⟩ := four_fiber_integral hn2 hs hred
  exact ⟨i,j,hij,hj,hrad,(primeFactors_card_le_small_add_five hn2 hrad).1,
    hN n s hnN hs hred i j hij hj hrad⟩

end Laguerre
