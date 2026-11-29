import Laguerre.NearbyRelationElimination
import Laguerre.BoundedPrimeLogarithms

/-!
# Nine independent large logarithms modulo the small logarithms

The proved Baker–Wüstholz estimate at rank 25 excludes a mixed relation
among the reference, the eight extracted roots and the small logarithms
when the degree is sufficiently large and `n ≤ log s ≤ n^7`.

The key gain is a scalar form with only one root of logarithmic height
`O(log s / n)`. Its remaining height factors are powers of `log n`.
The conclusion strengthens the arithmetic shape of a surviving block;
it does not supply the general simultaneous eight-form lower bound.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- The determinant height and the two coefficient cutoffs have only
logarithmic size when `log s ≤ n^7`. -/
theorem nearby_relation_height_log_bounds {n s : ℕ}
    (hn : 3 ≤ n) (hs : 0 < s) (hL : 2*Real.log n ≤ Real.log s)
    (hupper : Real.log s ≤ (n : ℝ)^7) :
    1 ≤ nearbyRelationHeight s ∧
      1+Real.log (18*(n : ℝ)*nearbyRelationHeight s) ≤ 5000*Real.log n ∧
      Real.log (80*nearbyRelationHeight s*n) ≤ 5000*Real.log n := by
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL0 : 0 < Real.log s := by linarith
  have hbase : 1 ≤ 132*Real.log s := by linarith
  have hV : 1 ≤ nearbyRelationHeight s := by
    have hh := one_le_pow₀ hbase (n := 33)
    unfold nearbyRelationHeight
    linarith
  have hV0 : 0 < nearbyRelationHeight s := by linarith
  have hlogL : Real.log (Real.log s) ≤ 7*Real.log n := by
    have hh := Real.log_le_log hL0 hupper
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hlogV : Real.log (nearbyRelationHeight s) ≤ 4700*Real.log n := by
    have hlog34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<34)
    have hlog132 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<132)
    rw [nearbyRelationHeight,Real.log_mul (by norm_num)
      (pow_ne_zero 33 (mul_ne_zero (by norm_num) hL0.ne')),
      Real.log_pow,Real.log_mul (by norm_num) hL0.ne']
    norm_num only [Nat.cast_ofNat]
    linarith only [hu,hlogL,hlog34,hlog132]
  refine ⟨hV,?_,?_⟩
  · rw [Real.log_mul (mul_ne_zero (by norm_num) hn0.ne') hV0.ne',
      Real.log_mul (by norm_num) hn0.ne']
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<18)
    linarith only [hu,hlogV,hh]
  · rw [Real.log_mul (mul_ne_zero (by norm_num) hV0.ne') hn0.ne',
      Real.log_mul (by norm_num) hV0.ne']
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<80)
    linarith only [hu,hlogV,hh]

/-- The scalar inequality obtained from a one-root form is incompatible
with large degree once its coefficient and small-height factors are fixed. -/
theorem one_root_window_contradiction {n u L C : ℝ}
    (hn : 0 < n)
    (hsmall : 10000*u ≤ n)
    (hlarge : 40000*C*1000^8*u^33 ≤ n)
    (hlo : n ≤ L)
    (hbound : L < 5000*u + 20000*C*(1000*u^2)^8*u^17*(L/n)) : False := by
  have hL : 0 < L := hn.trans_le hlo
  have hscaled := mul_le_mul_of_nonneg_right hlarge hL.le
  have hsmall' : 10000*u ≤ L := hsmall.trans hlo
  have hb : (5000*u + 20000*C*(1000*u^2)^8*u^17*(L/n))*n ≤ L*n := by
    have hsmallScaled := mul_le_mul_of_nonneg_right hsmall' hn.le
    field_simp
    nlinarith only [hscaled,hsmallScaled]
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hbound hn)

/-- Quantitative consequence of the one-root form and a rank-25 scalar
logarithmic bound. This lemma records the exact analytic input for the
unconditional Baker–Wüstholz specialization. -/
theorem WeightedNearbyPowerData.power_log_relation_inequality
    {C : ℝ} (hC : 0 ≤ C)
    (hBW : ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 25 →
      ∀ a b : ι → ℕ, ∀ c : ι → ℤ, ∀ A : ι → ℝ, ∀ B : ℝ,
      (∀ i, 0<a i) → (∀ i, 0<b i) →
      (∀ i, Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i) →
      1≤B → (∀ i, |(c i : ℝ)|≤B) →
      (∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i)))≠0 →
      -(C*(∏ i,A i)*(1+Real.log B)) <
        Real.log |∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i))|)
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 3 ≤ n) (hs : 0 < s) (hL : 2*Real.log n ≤ Real.log s)
    (hH : 1 ≤ H) (hHL : H ≤ Real.log s)
    (hupper : Real.log s ≤ (n : ℝ)^7)
    (q : W.LogIndex → ℚ)
    (hq : (∑ a, q a • Real.log (W.powerLogBase a)) = 0)
    (hne : q (.inl ()) ≠ 0 ∨ (fun i => q (.inr (.inl i))) ≠ 0) :
    Real.log s < 5000*Real.log n +
      20000*C*H^8*(Real.log n)^17*max 1 (Real.log s/(n : ℝ)) := by
  obtain ⟨j,e,d,hneform,he,hd,hsmall⟩ :=
    W.exists_one_root_form_of_power_log_relation hn hs hL hHL q hq hne
  obtain ⟨hV,hBlog,hsmalllog⟩ := nearby_relation_height_log_bounds hn hs hL hupper
  let u : ℝ := Real.log n
  let U : ℝ := max 1 (Real.log s/(n : ℝ))
  let ι := Option W.SmallLogIndex
  let a : ι → ℕ
    | none => W.root j
    | some k => W.smallLogBase k
  let b : ι → ℕ := fun _ => 1
  let c : ι → ℤ
    | none => e
    | some k => d k
  let A : ι → ℝ
    | none => 4*U
    | some (.inl _) => H
    | some (.inr _) => u
  let B : ℝ := 18*(n : ℝ)*nearbyRelationHeight s
  have hu : 1 ≤ u := (nearby_log_height_domain hn hs hL).1
  have hU : 1 ≤ U := le_max_left _ _
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hH0 : 0 ≤ H := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hV0 : 0 < nearbyRelationHeight s := by linarith
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith only [hV,hn1]
  have hcard : Fintype.card ι ≤ 25 := by
    have hh : (∑ i : Fin 8, (W.primes i).card) ≤ 16 := by
      calc
        _ ≤ ∑ _i : Fin 8, 2 := Finset.sum_le_sum (fun i _ => W.prime_count i)
        _ = _ := by norm_num
    simp only [ι,WeightedNearbyPowerData.SmallLogIndex,Fintype.card_option,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fintype.card_coe]
    omega
  have ha (k : ι) : 0 < a k := by
    rcases k with _ | (i | ⟨i,p⟩)
    · exact W.root_pos j
    · exact W.cofactor_pos i
    · exact (W.primes_prime i p p.property).pos
  have hheight (k : ι) : Real.log (a k) ≤ A k ∧ Real.log (b k) ≤ A k ∧ 1 ≤ A k := by
    rcases k with _ | (i | ⟨i,p⟩)
    · refine ⟨W.root_log_height hn hs hL j,?_,?_⟩
      · simp only [b,A,Nat.cast_one,Real.log_one]
        positivity
      · change 1 ≤ 4*U
        linarith
    · refine ⟨W.cofactor_height i,?_,hH⟩
      simpa only [b,Nat.cast_one,Real.log_one] using hH0
    · refine ⟨?_,?_,hu⟩
      · exact Real.log_le_log (by exact_mod_cast (W.primes_prime i p p.property).pos)
          (by exact_mod_cast W.primes_small i p p.property)
      · simpa only [b,Nat.cast_one,Real.log_one] using hu0
  have hc (k : ι) : |(c k : ℝ)| ≤ B := by
    rcases k with _ | k
    · exact he
    · exact hd k
  have hsum : (∑ k, (c k : ℝ)*(Real.log (a k)-Real.log (b k))) =
      (e : ℝ)*Real.log (W.root j) + ∑ k, (d k : ℝ)*Real.log (W.smallLogBase k) := by
    simp only [ι,Fintype.sum_option,a,b,c,Nat.cast_one,Real.log_one,sub_zero]
  have hprime : (∏ i : Fin 8, u^(W.primes i).card) ≤ u^16 := by
    calc
      _ ≤ ∏ _i : Fin 8, u^2 := Finset.prod_le_prod
        (fun i _ => pow_nonneg hu0 _) (fun i _ => pow_le_pow_right₀ hu (W.prime_count i))
      _ = _ := by simp; ring
  have hprod : (∏ k, A k) ≤ 4*U*H^8*u^16 := by
    have hh : (∏ k, A k) = 4*U*(H^8*∏ i : Fin 8, u^(W.primes i).card) := by
      simp [ι,WeightedNearbyPowerData.SmallLogIndex,A,Finset.prod_pow_eq_pow_sum]
    rw [hh]
    have hmul := mul_le_mul_of_nonneg_left hprime (by positivity : 0≤4*U*H^8)
    simpa only [mul_assoc] using hmul
  have hform := hBW hcard a b c A B ha (fun _ => by decide) hheight hB hc
    (by rwa [hsum])
  rw [hsum] at hform
  have hupperlog := Real.log_le_log (abs_pos.mpr hneform) hsmall
  rw [Real.log_div (by positivity : 80*nearbyRelationHeight s*(n : ℝ)≠0) hs0.ne'] at hupperlog
  have hprod0 : 0 ≤ ∏ k, A k := Finset.prod_nonneg
    (fun k _ => le_trans (by norm_num) (hheight k).2.2)
  have hlog0 : 0 ≤ 1+Real.log B := by linarith [Real.log_nonneg hB]
  have hbnd : C*(∏ k,A k)*(1+Real.log B) ≤ 20000*C*H^8*u^17*U := by
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hprod hC) hBlog hlog0
      (by positivity : 0≤C*(4*U*H^8*u^16))
    change C*(∏ k,A k)*(1+Real.log B) ≤ _ at hh
    calc
      _ ≤ C*(4*U*H^8*u^16)*(5000*u) := hh
      _ = _ := by ring
  change Real.log s < 5000*u + 20000*C*H^8*u^17*U
  change Real.log (80*nearbyRelationHeight s*n) ≤ 5000*u at hsmalllog
  linarith only [hform,hupperlog,hbnd,hsmalllog]

open Filter Asymptotics

/-- One threshold absorbs the logarithmic costs in the bounded-relation
obstruction. Its dependence on the fixed coefficient is explicit in the
quantifier order. -/
theorem exists_bounded_relation_numeric_threshold (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      3 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧
      10000 * Real.log (n : ℝ) ≤ n ∧
      1000 * (Real.log (n : ℝ))^2 ≤ n ∧
      40000 * C * 1000^8 * (Real.log (n : ℝ))^33 ≤ n := by
  let K : ℝ := 10000 + 40000*C*1000^8
  have hterm : 0 ≤ 40000*C*1000^8 := by positivity
  have hK0 : 0 < K := by dsimp [K]; linarith
  have hKlarge : 10000 ≤ K := by dsimp [K]; linarith
  have hKcoef : 40000*C*1000^8 ≤ K := by dsimp [K]; linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlittle : (fun x : ℝ => (Real.log x)^33) =o[atTop]
      (fun x : ℝ => x) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop ((33 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)
  have hslow := (hlittle.bound (show (0 : ℝ) < 1/K by positivity)).filter_mono hcast
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  apply eventually_atTop.mp
  filter_upwards [hslow,hlog,eventually_ge_atTop (3 : ℕ)] with n hh hu hn
  change 1 ≤ Real.log (n : ℝ) at hu
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu0 : 0 ≤ Real.log (n : ℝ) := by linarith
  change ‖(Real.log (n : ℝ))^33‖ ≤ (1/K)*‖(n : ℝ)‖ at hh
  rw [Real.norm_of_nonneg (pow_nonneg hu0 _),Real.norm_of_nonneg hn0] at hh
  have hmain := mul_le_mul_of_nonneg_left hh hK0.le
  have hcancel : K*((1/K)*(n : ℝ)) = n := by field_simp
  rw [hcancel] at hmain
  have hpow1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ))^33 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by norm_num : 1 ≤ 33)
  have hpow2 : (Real.log (n : ℝ))^2 ≤ (Real.log (n : ℝ))^33 :=
    pow_le_pow_right₀ hu (by norm_num : 2 ≤ 33)
  refine ⟨hn,hu,?_,?_,?_⟩
  · exact (mul_le_mul hKlarge hpow1 hu0 hK0.le).trans hmain
  · exact (mul_le_mul (show (1000 : ℝ) ≤ K by linarith) hpow2
      (sq_nonneg _) hK0.le).trans hmain
  · exact (mul_le_mul_of_nonneg_right hKcoef (pow_nonneg hu0 _)).trans hmain


/-- At large degree, no relation involving one of the nine large bases
survives the rank-25 scalar estimate in `n ≤ log s ≤ n^7`. -/
theorem WeightedNearbyPowerData.power_log_relation_large_coefficients_zero
    {C : ℝ} (hC : 0 ≤ C)
    (hBW : ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 25 →
      ∀ a b : ι → ℕ, ∀ c : ι → ℤ, ∀ A : ι → ℝ, ∀ B : ℝ,
      (∀ i, 0<a i) → (∀ i, 0<b i) →
      (∀ i, Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i) →
      1≤B → (∀ i, |(c i : ℝ)|≤B) →
      (∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i)))≠0 →
      -(C*(∏ i,A i)*(1+Real.log B)) <
        Real.log |∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i))|)
    {n s : ℕ} (W : WeightedNearbyPowerData n s (1000*(Real.log n)^2))
    (hn : 3 ≤ n) (hs : 0 < s)
    (hsmall : 10000*Real.log n ≤ n)
    (hcofactor : 1000*(Real.log n)^2 ≤ n)
    (hlarge : 40000*C*1000^8*(Real.log n)^33 ≤ n)
    (hlo : (n : ℝ) ≤ Real.log s) (hupper : Real.log s ≤ (n : ℝ)^7)
    (q : W.LogIndex → ℚ)
    (hq : (∑ a, q a • Real.log (W.powerLogBase a)) = 0) :
    q (.inl ()) = 0 ∧ ∀ i, q (.inr (.inl i)) = 0 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hu0 : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1≤n by omega))
  have hL : 2*Real.log n ≤ Real.log s := by linarith only [hsmall,hlo,hu0]
  have hu : 1 ≤ Real.log n := (nearby_log_height_domain hn hs hL).1
  have hH : 1 ≤ 1000*(Real.log n)^2 := by nlinarith
  have hmax : max 1 (Real.log s/(n : ℝ)) = Real.log s/(n : ℝ) :=
    max_eq_right ((one_le_div hn0).mpr hlo)
  have hbad : (q (.inl ()) ≠ 0 ∨ (fun i => q (.inr (.inl i))) ≠ 0) → False := by
    intro hne
    have hh := W.power_log_relation_inequality hC hBW hn hs hL hH
      (hcofactor.trans hlo) hupper q hq hne
    rw [hmax] at hh
    exact one_root_window_contradiction hn0 hsmall hlarge hlo hh
  have href : q (.inl ()) = 0 := by
    by_contra h
    exact hbad (Or.inl h)
  have hroot : (fun i => q (.inr (.inl i))) = 0 := by
    by_contra h
    exact hbad (Or.inr h)
  exact ⟨href,fun i => congrFun hroot i⟩

/-- A single uniform degree threshold suffices for all parameters and all
nearby-node data. The analytic premise is later discharged by the checked
Baker–Wüstholz theorem at rank 25. -/
theorem exists_nearby_power_log_quotient_independent_of_scalar_bound
    {C : ℝ} (hC : 0 ≤ C)
    (hBW : ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 25 →
      ∀ a b : ι → ℕ, ∀ c : ι → ℤ, ∀ A : ι → ℝ, ∀ B : ℝ,
      (∀ i, 0<a i) → (∀ i, 0<b i) →
      (∀ i, Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ 1≤A i) →
      1≤B → (∀ i, |(c i : ℝ)|≤B) →
      (∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i)))≠0 →
      -(C*(∏ i,A i)*(1+Real.log B)) <
        Real.log |∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i))|)
    : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n : ℝ) ≤ Real.log s → Real.log s ≤ (n : ℝ)^7 →
      ∀ W : WeightedNearbyPowerData n s (1000*(Real.log n)^2),
      ∀ q : W.LogIndex → ℚ,
        (∑ a, q a • Real.log (W.powerLogBase a)) = 0 →
          q (.inl ()) = 0 ∧ ∀ i, q (.inr (.inl i)) = 0 := by
  obtain ⟨N,hN⟩ := exists_bounded_relation_numeric_threshold C hC
  refine ⟨N,?_⟩
  intro n s hn hs hlo hupper W q hq
  obtain ⟨hn3,hu,hsmall,hcofactor,hlarge⟩ := hN n hn
  exact W.power_log_relation_large_coefficients_zero hC hBW hn3 hs
    hsmall hcofactor hlarge hlo hupper q hq

/-- The checked Baker–Wüstholz theorem at rank 25 rules out every mixed
relation in the large-parameter nearby-node window. No logarithmic
estimate is supplied by the caller. -/
theorem exists_nearby_power_log_relations_supported_on_small :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n : ℝ) ≤ Real.log s → Real.log s ≤ (n : ℝ)^7 →
      ∀ W : WeightedNearbyPowerData n s (1000*(Real.log n)^2),
      ∀ q : W.LogIndex → ℚ,
        (∑ a, q a • Real.log (W.powerLogBase a)) = 0 →
          q (.inl ()) = 0 ∧ ∀ i, q (.inr (.inl i)) = 0 :=
  exists_nearby_power_log_quotient_independent_of_scalar_bound
    (C := LaguerreBWRational.boundedRankBWConstant 25)
    (zero_le_one.trans (LaguerreBWRational.boundedRankBWConstant_one_le 25))
    (LaguerreBWRational.bounded_rank_rational_logarithm_lower_bound 25)

/-- The reference and all eight extracted roots are linearly independent
modulo the rational span of the cofactor and exceptional-prime logarithms,
uniformly for sufficiently large degree in `n ≤ log s ≤ n^7`. -/
theorem exists_nearby_large_log_quotient_independent :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n : ℝ) ≤ Real.log s → Real.log s ≤ (n : ℝ)^7 →
      ∀ W : WeightedNearbyPowerData n s (1000*(Real.log n)^2),
        LinearIndependent ℚ
          (fun i : Fin 9 => W.smallLogSpan.mkQ (Real.log (W.largeLogBase i))) := by
  obtain ⟨N,hN⟩ := exists_nearby_power_log_relations_supported_on_small
  refine ⟨max 1 N,?_⟩
  intro n s hn hs hlo hupper W
  exact W.largeLog_quotient_independent (by omega)
    (hN n s (by omega) hs hlo hupper W)

end Laguerre
