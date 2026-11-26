import Laguerre.Irreducibility
import Laguerre.Edges
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Order.Interval.Finset.Nat

/-!
# Coefficients and the prime-square obstruction

The integer parameter is written `s+1` in the coefficient calculations, so
the nodes in the paper are `s+1,...,s+n`. This avoids truncated subtractions
in the count of multiples of a prime in an interval.
-/

namespace Laguerre

open Finset

/-- In the two-digit range the exponent of `p` in a binomial coefficient is
the carry from the units digit. -/
theorem choose_factorization_two_digits {p n j : ℕ} (hp : p.Prime) (hnp : n < p^2)
    (hj : j ≤ n) :
    (n.choose j).factorization p = if n % p < j % p then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl := Nat.eq_zero_of_le_zero hj
    simp
  have h := Nat.factorization_choose hp hj (Nat.log_lt_of_lt_pow hn hnp)
  have hI : Finset.Ico 1 2 = {1} := by decide
  rw [h, hI]
  have hrem : n%p = (j%p + (n-j)%p)%p := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hj]
  have hr₁ := Nat.mod_lt j hp.pos
  have hr₂ := Nat.mod_lt (n-j) hp.pos
  by_cases hc : p ≤ j%p+(n-j)%p
  · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (a := j%p+(n-j)%p-p) (by omega)] at hrem
    have : n % p < j % p := by omega
    simp only [Finset.filter_singleton, pow_one, hc, this, ↓reduceIte, Finset.card_singleton]
  · rw [Nat.mod_eq_of_lt (a := j%p+(n-j)%p) (by omega)] at hrem
    have : ¬n % p < j % p := by omega
    simp only [Finset.filter_singleton, pow_one, hc, this, ↓reduceIte, Finset.card_empty]

private theorem rising_nat_pos (s k : ℕ) : 0 < rising (s+1) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rising_succ]; positivity

/-- When there is no multiple of `p²`, the rising-factorial valuation is
the difference of the counts of multiples at the two ends of the interval. -/
theorem rising_factorization_no_square {p : ℕ} (hp : p.Prime) (s k : ℕ)
    (hsq : ∀ i < k, ¬p^2 ∣ s+i+1) :
    (rising (s+1) k).factorization p + s / p = (s+k)/p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun i hi => hsq i (by omega))
    rw [rising_succ, Nat.factorization_mul (rising_nat_pos s k).ne' (by omega),
      Finsupp.add_apply]
    have he : s + 1 + k = s+k+1 := by omega
    change _ + (s+1+k).factorization p + s/p = (s+k+1)/p
    rw [he]
    by_cases hd : p ∣ s+k+1
    · have hl : 1 ≤ (s+k+1).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hd)
      have hu : ¬2 ≤ (s+k+1).factorization p :=
        fun h => hsq k (by omega) ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
      rw [Nat.succ_div_of_dvd hd]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.succ_div_of_not_dvd hd]
      omega

/-- The coefficient-valuation formula behind the Newton polygon, avoiding
signed floor functions. -/
theorem coeff_factorization_no_square {p n : ℕ} (hp : p.Prime) (hnp : n < p^2)
    (s : ℕ) (hsq : ∀ i < n, ¬p^2 ∣ s+i+1) {j : ℕ} (hj : j ≤ n) :
    ((H n (s+1)).coeff j).factorization p + s/p =
      (s+(n-j))/p + (if n%p < j%p then 1 else 0) := by
  rw [coeff_H, Nat.cast_id, Nat.factorization_mul (Nat.choose_pos hj).ne'
    (rising_nat_pos s (n-j)).ne', Finsupp.add_apply, choose_factorization_two_digits hp hnp hj]
  have hk := rising_factorization_no_square hp s (n-j) fun i hi => hsq i (by omega)
  omega

/-- The abscissa of the left endpoint of the side of slope `-1/p`. -/
def squareSideStart (s n p : ℕ) : ℕ :=
  if p ≤ s%p+n%p then s%p+n%p+1-p else 0

/-- At slope `-1/p`, the minimum of the weighted coefficient heights is achieved
exactly in one residue class; its first and last occurrences are the endpoints
of the Newton side. -/
theorem square_side_minimum {p n : ℕ} (hp : p.Prime) (hnp : n < p^2)
    (s : ℕ) (hsq : ∀ i < n, ¬p^2 ∣ s+i+1) {j : ℕ} (hj : j ≤ n) :
    let w := p*((H n (s+1)).coeff j).factorization p + j
    let m := p*(n/p) + squareSideStart s n p
    m ≤ w ∧ (w = m ↔ j % p = squareSideStart s n p) := by
  let v := j%p
  let b := n%p
  let t := s%p
  let u := (s+(n-j))%p
  have hv : v < p := Nat.mod_lt _ hp.pos
  have hb : b < p := Nat.mod_lt _ hp.pos
  have ht : t < p := Nat.mod_lt _ hp.pos
  have hu : u < p := Nat.mod_lt _ hp.pos
  have hzero := coeff_factorization_no_square hp hnp s hsq hj
  let w := p*((H n (s+1)).coeff j).factorization p + j
  have hw : w+u = p*(n/p) + t+b + (if b < v then p else 0) := by
    have hmul := congrArg (fun a : ℕ => p*a) hzero
    change p*(_+_) = p*(_+_) at hmul
    rw [Nat.mul_add, Nat.mul_add] at hmul
    have hd := Nat.mod_add_div (s+(n-j)) p
    have hs := Nat.mod_add_div s p
    have hn := Nat.mod_add_div n p
    dsimp [w,u,b,v,t]
    by_cases h : n%p < j%p <;> simp only [h, ↓reduceIte, mul_one, mul_zero] at hmul ⊢ <;> omega
  have hc : (u + v) % p = (t+b)%p := by
    have hmod : s+(n-j) + v ≡ t+b [MOD p] := calc
      s+(n-j)+v ≡ s+(n-j)+j [MOD p] := (Nat.mod_modEq j p).add_left _
      _ = s+n := by omega
      _ ≡ t+b [MOD p] := (Nat.mod_modEq s p).symm.add (Nat.mod_modEq n p).symm
    calc
      (u+v)%p = (s+(n-j)+v)%p := (Nat.mod_modEq _ p).add_right v
      _ = _ := hmod
  change p*(n/p) + (if p ≤ t+b then t+b+1-p else 0) ≤ w ∧
    (w = p*(n/p) + (if p ≤ t+b then t+b+1-p else 0) ↔
      v = (if p ≤ t+b then t+b+1-p else 0))
  by_cases h₁ : p ≤ u+v
  · rw [Nat.mod_eq_sub_mod h₁, Nat.mod_eq_of_lt (by omega)] at hc
    by_cases h₂ : p ≤ t+b
    · rw [Nat.mod_eq_sub_mod h₂, Nat.mod_eq_of_lt (by omega)] at hc
      split_ifs at hw ⊢ <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hc
      split_ifs at hw ⊢ <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hc
    by_cases h₂ : p ≤ t+b
    · rw [Nat.mod_eq_sub_mod h₂, Nat.mod_eq_of_lt (by omega)] at hc
      split_ifs at hw ⊢ <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hc
      split_ifs at hw ⊢ <;> omega

/-- The left endpoint lies in the incomplete final base-`p` block. -/
theorem squareSideStart_le_remainder (s n : ℕ) {p : ℕ} (hp : 0 < p) :
    squareSideStart s n p ≤ n%p := by
  have := Nat.mod_lt s hp
  unfold squareSideStart
  split_ifs <;> omega

/-- Any residue class with representative at most `n%p` ranges precisely from
that representative to its translate by `p*(n/p)` inside `[0,n]`. -/
theorem residue_width_bounds {p n j k : ℕ} (hj : j ≤ n) (hjk : j%p = k) :
    k ≤ j ∧ j ≤ k + p*(n/p) := by
  have hm := Nat.mod_add_div j p
  have hd := Nat.mul_le_mul_left p (Nat.div_le_div_right (c := p) hj)
  omega

/-- If the segment widths of complementary factors sum to `p*(n/p)`, and
the first width is divisible by `p`, then its degree has no units-digit carry.
This is the arithmetic deduction from the Newton polygon product theorem. -/
theorem no_carry_of_widths {n p d l m : ℕ} (hp : 0 < p) (hd : d ≤ n)
    (hl : l ≤ d) (hm : m ≤ n-d) (hsum : l+m = p*(n/p)) (hdiv : p ∣ l) :
    d%p ≤ n%p := by
  have hh := Nat.mod_add_div n p
  have hsmall : d-l ≤ n%p := by omega
  have hsmall' : d-l < p := lt_of_le_of_lt hsmall (Nat.mod_lt _ hp)
  calc
    d%p = (l+(d-l))%p := by rw [Nat.add_sub_of_le hl]
    _ = (d-l)%p := by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
    _ ≤ n%p := by simpa only [Nat.mod_eq_of_lt hsmall'] using hsmall

/-- A prime in the upper interval `(n-d,n]` gives a carry. -/
theorem prime_dvd_choose_upper_interval {p n d : ℕ} (hp : p.Prime) (hd : d ≤ n/2)
    (hnp : n < p^2) (hlo : n-d < p) (hhi : p ≤ n) : p ∣ n.choose d := by
  have hd' : d ≤ n := by omega
  have hdsmall : d < p := by omega
  have hdiff : n-p < p := by omega
  have hrem : n%p = n-p := by rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt hdiff]
  have hc : n%p < d%p := by rw [hrem, Nat.mod_eq_of_lt hdsmall]; omega
  have hval := choose_factorization_two_digits hp hnp hd'
  rw [if_pos hc] at hval
  simpa using (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hd').ne').mpr
    (show 1 ≤ (n.choose d).factorization p by omega)

/-- The square-multiplier counting step for an arbitrary finite subset of
`(n-d,n]`. The lower integer endpoint is `1 + ⌊(s-1)/n²⌋ = ⌈s/n²⌉`. -/
theorem square_multiplier_count (S : Finset ℕ) {n s d : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hd : d ≤ n/2)
    (hwindow : ∀ p ∈ S, n-d < p ∧ p ≤ n)
    (hcover : ∀ p ∈ S, ∃ k, s ≤ k*p^2 ∧ k*p^2 < s+n) :
    S.card ≤ (s+n-1)/(n-d+1)^2+1-((s-1)/n^2+1) := by
  classical
  let f (p : ℕ) := if h : p ∈ S then (hcover p h).choose else 0
  have hf {p : ℕ} (h : p ∈ S) : s ≤ f p * p^2 ∧ f p * p^2 < s+n := by
    simpa only [f, dif_pos h] using (hcover p h).choose_spec
  have hfpos {p : ℕ} (h : p ∈ S) : 0 < f p := by
    by_contra! hz
    have hzero : f p = 0 := by omega
    have := (hf h).1
    rw [hzero, zero_mul] at this
    omega
  let a := (s-1)/n^2+1
  let b := (s+n-1)/(n-d+1)^2
  have hmem {p : ℕ} (h : p ∈ S) : f p ∈ Finset.Icc a b := by
    obtain ⟨hlo,hhi⟩ := hwindow p h
    obtain ⟨hslo,hshi⟩ := hf h
    apply Finset.mem_Icc.mpr
    constructor
    · apply (Nat.div_lt_iff_lt_mul (pow_pos hn 2)).mpr
      have hmul := Nat.mul_le_mul_left (f p) (Nat.pow_le_pow_left hhi 2)
      omega
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have hmul : f p * (n-d+1)^2 ≤ f p * p^2 :=
        Nat.mul_le_mul_left (f p) (Nat.pow_le_pow_left hlo 2)
      omega
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq hsame
    have hh {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (heq : f a = f b) : ¬a < b := by
      intro hab
      exact distinct_square_multipliers hab (by have := (hwindow a ha).1; omega)
        (hfpos ha) (hf ha).1 (heq ▸ (hf hb).2)
    have hpq := hh hp hq hsame
    have hqp := hh hq hp hsame.symm
    omega
  simpa only [a,b,Nat.card_Icc] using
    (Finset.card_le_card_of_injOn f (fun _ h => hmem h) hinj)

open Polynomial Newton

private theorem powered_nonarch (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    (integerPadic p (a+b))^p ≤ max ((integerPadic p a)^p) ((integerPadic p b)^p) := by
  have h := pow_le_pow_left₀ ((integerPadic p).nonneg _) (integerPadic_nonarch p a b) p
  rcases le_total (integerPadic p a) (integerPadic p b) with hab | hba
  · rw [max_eq_right hab] at h
    exact h.trans (le_max_right _ _)
  · rw [max_eq_left hba] at h
    exact h.trans (le_max_left _ _)

/-- The `p`th power of the usual nonarchimedean absolute value. Using it at
radius `1/p` realizes slope `-1/p` with integer exponents throughout. -/
private noncomputable def squareNorm (p : ℕ) [hp : Fact p.Prime] : AbsoluteValue ℤ ℝ where
  toFun a := (integerPadic p a)^p
  map_mul' a b := by rw [map_mul, mul_pow]
  nonneg' a := pow_nonneg ((integerPadic p).nonneg _) _
  eq_zero' a := (pow_eq_zero_iff hp.out.ne_zero).trans ((integerPadic p).eq_zero)
  add_le' a b := (powered_nonarch p a b).trans (max_le_add_of_nonneg
    (pow_nonneg ((integerPadic p).nonneg _) _) (pow_nonneg ((integerPadic p).nonneg _) _))

private theorem squareNorm_eval (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) :
    squareNorm p a = ((p : ℝ)⁻¹)^(p*padicValInt p a) := by
  change (padicNorm p (a : ℚ) : ℝ)^p = _
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast ha), Rat.cast_zpow, padicValRat.of_int,
    zpow_neg, zpow_natCast, Rat.cast_natCast, ← inv_pow, ← pow_mul, Nat.mul_comm]

private theorem H_coeff_cast (n s j : ℕ) :
    (((H n (s+1)).coeff j : ℕ) : ℤ) = (H n ((s : ℤ)+1)).coeff j := by
  change (Nat.castRingHom ℤ) ((H n (s+1)).coeff j) = _
  rw [← coeff_map, map_H]
  congr


private theorem square_weight {p : ℕ} [Fact p.Prime] (F : ℤ[X]) {j : ℕ} (hj : F.coeff j ≠ 0) :
    weight (squareNorm p) (p : ℝ)⁻¹ F j = ((p : ℝ)⁻¹)^(p*padicValInt p (F.coeff j)+j) := by
  rw [weight, squareNorm_eval p hj, pow_add]

private theorem H_square_weight {p : ℕ} [hp : Fact p.Prime] (n s : ℕ) {j : ℕ} (hj : j ≤ n) :
    weight (squareNorm p) (p : ℝ)⁻¹ (H n ((s : ℤ)+1)) j =
      ((p : ℝ)⁻¹)^(p*((H n (s+1)).coeff j).factorization p + j) := by
  have hn : 0 < ((H n (s+1)).coeff j : ℕ) := by
    rw [coeff_H]; exact Nat.mul_pos (Nat.choose_pos hj) (rising_nat_pos s _)
  have hZ : (H n ((s : ℤ)+1)).coeff j ≠ 0 := by
    rw [← H_coeff_cast]; exact_mod_cast hn.ne'
  rw [square_weight _ hZ, ← H_coeff_cast, padicValInt.of_nat, Nat.factorization_def _ hp.out]

private theorem square_endpoints {p n : ℕ} [hp : Fact p.Prime] (hnp : n < p^2) (s : ℕ)
    (hsq : ∀ i < n, ¬p^2 ∣ s+i+1) :
    let a := squareSideStart s n p
    let v := squareNorm p
    let c := (p : ℝ)⁻¹
    let F := H n ((s : ℤ)+1)
    Endpoint v c false F a ∧ Endpoint v c true F (a+p*(n/p)) := by
  let a := squareSideStart s n p
  let v := squareNorm p
  let c := (p : ℝ)⁻¹
  let F := H n ((s : ℤ)+1)
  let m := p*(n/p)+a
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hc' : c < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hpos : 0 < c^m := pow_pos hc m
  have ha : a ≤ n%p := squareSideStart_le_remainder s n hp.out.pos
  have ha' : a < p := ha.trans_lt (Nat.mod_lt _ hp.out.pos)
  have hn := Nat.mod_add_div n p
  have hsides (j : ℕ) : weight v c F j ≤ c^m ∧
      (weight v c F j = c^m ↔ j ≤ n ∧ j%p = a) := by
    by_cases hj : j ≤ n
    · obtain ⟨hg, he⟩ := square_side_minimum hp.out hnp s hsq hj
      rw [show weight v c F j = c^(p*((H n (s+1)).coeff j).factorization p+j) from
        H_square_weight n s hj]
      exact ⟨(pow_right_strictAnti₀ hc hc').antitone hg, by
        rw [and_iff_right hj, (pow_right_strictAnti₀ hc hc').injective.eq_iff]; exact he⟩
    · have hz : F.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by simpa [F] using lt_of_not_ge hj)
      simp only [weight, hz, map_zero, zero_mul, hj, false_and, iff_false]
      exact ⟨hpos.le, hpos.ne⟩
  have ha_eq : weight v c F a = c^m := (hsides a).2.mpr ⟨by omega, Nat.mod_eq_of_lt ha'⟩
  have hb_eq : weight v c F (a+p*(n/p)) = c^m :=
    (hsides _).2.mpr ⟨by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt ha']⟩
  have hnorm : F.gaussNorm v c = c^m := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := F.exists_eq_gaussNorm v c
      rw [hi]; exact (hsides i).1
    · rw [← ha_eq]; exact F.le_gaussNorm v hc.le a
  constructor
  · refine ⟨ha_eq.trans hnorm.symm, ?_⟩
    intro k hk
    change k < a at hk
    rw [hnorm]
    refine lt_of_le_of_ne (hsides k).1 (fun he => ?_)
    have ht := (hsides k).2.mp he
    have hb := residue_width_bounds ht.1 ht.2
    omega
  · refine ⟨hb_eq.trans hnorm.symm, ?_⟩
    intro k hk
    change a+p*(n/p) < k at hk
    rw [hnorm]
    refine lt_of_le_of_ne (hsides k).1 (fun he => ?_)
    have ht := (hsides k).2.mp he
    have hb := residue_width_bounds ht.1 ht.2
    omega

private theorem width_dvd {p : ℕ} [hp : Fact p.Prime] {F : ℤ[X]} (hF : F ≠ 0)
    {i j : ℕ} (hi : Endpoint (squareNorm p) (p : ℝ)⁻¹ false F i)
    (hj : Endpoint (squareNorm p) (p : ℝ)⁻¹ true F j) : i ≤ j ∧ p ∣ j-i := by
  have hc : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hc' : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hi' := mem_support_iff.mp (hi.mem_support hc hF)
  have hj' := mem_support_iff.mp (hj.mem_support hc hF)
  have he := hi.attains.trans hj.attains.symm
  rw [square_weight F hi', square_weight F hj'] at he
  have h := (pow_right_strictAnti₀ hc hc').injective he
  have hrem : i ≡ j [MOD p] := by
    have := congrArg (fun x => x%p) h
    simpa [Nat.ModEq, Nat.add_mod] using this
  refine ⟨?_, hrem.dvd'⟩
  by_contra! hlt
  have ht := hi.strict j (by simpa using hlt)
  rw [hj.attains] at ht
  exact (lt_irrefl _ ht)

/-- The prime-square obstruction in the paper for an integral factor.
Its proof uses the multiplicativity of the two endpoints of a Newton face. -/
theorem prime_square_obstruction_int {n p : ℕ} (hp : p.Prime) (hnp : n < p^2) (s : ℕ)
    {f g : ℤ[X]} (hfg : f*g = H n ((s : ℤ)+1)) (hdiv : p ∣ n.choose f.natDegree) :
    ∃ i < n, p^2 ∣ s+i+1 := by
  by_contra! hsq
  let : Fact p.Prime := ⟨hp⟩
  let v := squareNorm p
  let c := (p : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hna : IsNonarchimedean v := powered_nonarch p
  have hne : f*g ≠ 0 := hfg ▸ (monic_H n ((s : ℤ)+1)).ne_zero
  have hf := (mul_ne_zero_iff.mp hne).1
  have hg := (mul_ne_zero_iff.mp hne).2
  obtain ⟨l, hl⟩ := exists_endpoint v hc false f hf
  obtain ⟨L, hL⟩ := exists_endpoint v hc true f hf
  obtain ⟨b, hb⟩ := exists_endpoint v hc false g hg
  obtain ⟨B, hB⟩ := exists_endpoint v hc true g hg
  obtain ⟨hleft, hright⟩ := square_endpoints hnp s hsq
  have hleft' := Endpoint.mul hna hc hf hg hl hb
  have hright' := Endpoint.mul hna hc hf hg hL hB
  rw [hfg] at hleft' hright'
  have ha := hleft'.unique hleft
  have hz := hright'.unique hright
  have hdeg : f.natDegree+g.natDegree = n := by
    rw [← natDegree_mul hf hg, hfg, natDegree_H]
  obtain ⟨hlL,hdvd⟩ := width_dvd hf hl hL
  have hbB := (width_dvd hg hb hB).1
  have hLD := hL.le_natDegree hc hf
  have hBD := hB.le_natDegree hc hg
  have hsums : L-l+(B-b) = p*(n/p) := by omega
  have hcarry := no_carry_of_widths hp.pos (by omega : f.natDegree ≤ n)
    (by omega : L-l ≤ f.natDegree) (by omega : B-b ≤ n-f.natDegree) hsums hdvd
  have hval := choose_factorization_two_digits hp hnp (by omega : f.natDegree ≤ n)
  rw [if_neg (not_lt.mpr hcarry)] at hval
  have hpos := (hp.pow_dvd_iff_le_factorization
     (Nat.choose_pos (by omega : f.natDegree ≤ n)).ne').mp
       (show p^1 ∣ n.choose f.natDegree by simpa using hdiv)
  omega

/-- The same obstruction for an arbitrary rational polynomial divisor.
Gauss's lemma supplies an integral divisor of the same degree. -/
theorem prime_square_obstruction {p n s : ℕ} (hp : p.Prime) (hnp : n < p^2)
    (hs : 0 < s) {f : ℚ[X]} (hf : f ∣ H n (s : ℚ)) (hdiv : p ∣ n.choose f.natDegree) :
    ∃ j < n, p^2 ∣ s+j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let F := H n ((s : ℤ)+1)
  let φ := algebraMap ℤ ℚ
  have hmon : F.Monic := monic_H _ _
  have hmap : F.map φ = H n ((s+1 : ℕ) : ℚ) := by simp [F, φ]
  have hfd : f ∣ F.map φ := hmap ▸ hf
  have hfne : f ≠ 0 := ne_zero_of_dvd_ne_zero ((hmon.map φ).ne_zero) hfd
  have hlc := leadingCoeff_ne_zero.mpr hfne
  obtain ⟨G, hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hmon hfd
  change G.map φ * C f.leadingCoeff = f at hG
  have hinj : Function.Injective φ := Int.cast_injective
  have hGmon : G.Monic := by
    have h := congrArg leadingCoeff hG
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective hinj] at h
    apply hinj
    change φ G.leadingCoeff = φ 1
    rw [map_one]
    exact (mul_left_inj' hlc).mp (h.trans (one_mul _).symm)
  have hdG : G.map φ ∣ F.map φ := dvd_trans (Dvd.intro _ hG) hfd
  obtain ⟨J,hJ⟩ := hmon.dvd_of_fraction_map_dvd_fraction_map hGmon hdG
  have hdeg : G.natDegree = f.natDegree := by
    rw [← hG, natDegree_mul_C hlc, natDegree_map_eq_of_injective hinj]
  obtain ⟨i, hi, hi'⟩ := prime_square_obstruction_int hp hnp s hJ.symm (hdeg ▸ hdiv)
  exact ⟨i, hi, by simpa [Nat.add_right_comm] using hi'⟩

/-- The prime-counting bound of the prime-square proposition, with the
ceiling `⌈s/n²⌉` written using natural division. -/
theorem prime_square_count {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {f : ℚ[X]}
    (hf : f ∣ H n (s : ℚ)) (hd : f.natDegree ≤ n/2) :
    n.primeCounting - (n-f.natDegree).primeCounting ≤
      (s+n-1)/(n-f.natDegree+1)^2 + 1 - ((s-1)/n^2+1) := by
  let d := f.natDegree
  let S := n.primesLE \ (n-d).primesLE
  have hmem {p : ℕ} (hp : p ∈ S) : p.Prime ∧ n-d < p ∧ p ≤ n := by
    obtain ⟨hyes,hno⟩ := Finset.mem_sdiff.mp hp
    have hh := Nat.mem_primesLE.mp hyes
    have hlo : ¬ p ≤ n-d := fun h => hno (Nat.mem_primesLE.mpr ⟨h, hh.2⟩)
    exact ⟨hh.2, by omega, hh.1⟩
  have hcard : S.card = n.primeCounting - (n-d).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_sdiff_of_subset
    intro p hp
    obtain ⟨hp, hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, hp'⟩
  rw [← hcard]
  apply square_multiplier_count S hn hs hd (fun p hp => (hmem hp).2)
  intro p hp
  obtain ⟨hprime,hlo,hhi⟩ := hmem hp
  have hn' : n < p^2 := by
    have hd' : d ≤ n/2 := hd
    have hmul := Nat.mul_le_mul_left p hprime.two_le
    rw [pow_two]; omega
  have hc := prime_dvd_choose_upper_interval hprime hd hn' hlo hhi
  obtain ⟨j,hj,k,hk⟩ := prime_square_obstruction hprime hn' hs hf hc
  refine ⟨k, ?_, ?_⟩
  all_goals rw [mul_comm]; omega

end Laguerre
