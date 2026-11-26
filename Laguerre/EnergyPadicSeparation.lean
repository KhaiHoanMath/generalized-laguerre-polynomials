import Laguerre.EnergyTaylor
import Laguerre.MatrixEnergy
import Laguerre.PadeTail

/-!
# Nonarchimedean separation of Laguerre roots

The differentiated differential equation bounds the normalized Taylor jets at
an integral root. Legendre's factorial estimate then prevents the normalized
Taylor polynomial from vanishing in the smaller p-adic disk. This proves the
finite-place separation hypothesis used by the adelic matrix energy theorem.
-/

noncomputable section
namespace Laguerre.Energy

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

private theorem rootJet_scaled_bound (v : AbsoluteValue K ℝ)
    (hna : IsNonarchimedean v) {n s : ℕ} {α : K}
    (hα : (H n (s : K)).IsRoot α) (hα₀ : α ≠ 0) (ha : v α ≤ 1) :
    ∀ k : ℕ, v (rootJet n (s : K) α k) * (v α)^k ≤ v α := by
  let a := v α
  let D := rootJet n (s : K) α
  have ha0 : 0 ≤ a := v.nonneg α
  have hap : 0 < a := v.pos hα₀
  have hsub (x y : K) : v (x-y) ≤ max (v x) (v y) := by
    simpa only [sub_eq_add_neg, v.map_neg] using hna x (-y)
  have hA (k : ℕ) : v (α + (n : K) + (s : K) - 1 - (k : K)) ≤ 1 := by
    have he : α + (n : K) + (s : K) - 1 - (k : K) =
        α + (((n : ℤ) + (s : ℤ) - 1 - (k : ℤ) : ℤ) : K) := by
      push_cast
      ring
    rw [he]
    exact (hna _ _).trans (max_le ha hna.apply_intCast_le_one)
  have hB (k : ℕ) : v ((n : K)-(k : K)) ≤ 1 := by
    have he : (n : K)-(k : K) = (((n : ℤ)-(k : ℤ) : ℤ) : K) := by push_cast; rfl
    rw [he]
    exact hna.apply_intCast_le_one
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [rootJet_zero hα, v.nonneg α]
  | one => simp [rootJet_one hα₀ hα]
  | more k ih ih' =>
    change v (D (k+2)) * a^(k+2) ≤ a
    have hrec : a * v (D (k+2)) ≤
        max (v (D (k+1))) (v (D k)) := by
      calc
        _ = v (α * D (k+2)) := (v.map_mul ..).symm
        _ = v ((α+(n:K)+(s:K)-1-(k:K))*D (k+1) - ((n:K)-(k:K))*D k) :=
          congrArg v (rootJet_recurrence n (s:K) α k)
        _ ≤ _ := (hsub _ _).trans (by
          rw [v.map_mul,v.map_mul]
          exact max_le_max (mul_le_of_le_one_left (v.nonneg _) (hA k))
            (mul_le_of_le_one_left (v.nonneg _) (hB k)))
    have hmul := mul_le_mul_of_nonneg_right hrec (pow_nonneg ha0 (k+1))
    have h₁ : v (D (k+1))*a^(k+1) ≤ a := ih'
    have h₂ : v (D k)*a^(k+1) ≤ a := by
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih ha0).trans (mul_le_of_le_one_right ha0 ha)
    have hmax : max (v (D (k+1))) (v (D k)) * a^(k+1) ≤ a := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg ha0 (k+1))]
      exact max_le h₁ h₂
    calc
      _ = (a*v (D (k+2))) * a^(k+1) := by rw [pow_succ]; ring
      _ ≤ _ := hmul.trans hmax

/-- A factorial bound and the differential equation give a separation disk
at every integral root for any nonarchimedean absolute value. -/
theorem nonarch_root_separation (v : AbsoluteValue K ℝ) (hna : IsNonarchimedean v)
    {n s : ℕ} {α β : K} (hα : (H n (s:K)).IsRoot α)
    (hβ : (H n (s:K)).IsRoot β) (hα₀ : α ≠ 0) (hne : β ≠ α)
    (ha : v α ≤ 1) {c : ℝ} (hc : 0 < c)
    (hfac : ∀ k : ℕ, 2 ≤ k → k ≤ n → (v (k.factorial:K))⁻¹ ≤ c^(k-1)) :
    v α / c ≤ v (β-α) := by
  by_contra! hclose
  let a := v α
  let δ := v (β-α)
  let t := c*δ/a
  have ha0 : 0 < a := v.pos hα₀
  have hδ : 0 ≤ δ := v.nonneg _
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hc.le hδ) ha0.le
  have ht1 : t < 1 := by
    apply (div_lt_one ha0).mpr
    have h := (lt_div_iff₀ hc).mp hclose
    change δ*c < a at h
    linarith
  let term (k : ℕ) := rootJet n (s:K) α k / (k.factorial:K) * (β-α)^(k-1)
  have hterm (k : ℕ) (hk : k ∈ Icc 2 n) : v (term k) < 1 := by
    obtain ⟨hk2,hkn⟩ := mem_Icc.mp hk
    have he : k-1+1=k := by omega
    have hjet : v (rootJet n (s:K) α k)*a^(k-1) ≤ 1 := by
      apply le_of_mul_le_mul_right (a := a) _ ha0
      have h := rootJet_scaled_bound v hna hα hα₀ ha k
      simpa only [mul_assoc, ← pow_succ, he, one_mul] using h
    have hpow : t^(k-1) < 1 := pow_lt_one₀ ht0 ht1 (by omega)
    apply lt_of_le_of_lt _ hpow
    calc
      v (term k) = v (rootJet n (s:K) α k) * (v (k.factorial:K))⁻¹ * δ^(k-1) := by
        simp only [term, map_mul, map_pow, div_eq_mul_inv, map_inv₀, δ]
      _ ≤ v (rootJet n (s:K) α k)*c^(k-1)*δ^(k-1) := by
        gcongr
        exact hfac k hk2 hkn
      _ = (v (rootJet n (s:K) α k)*a^(k-1))*t^(k-1) := by
        dsimp only [t]
        rw [div_pow, mul_pow]
        field_simp
      _ ≤ t^(k-1) := mul_le_of_le_one_left (pow_nonneg ht0 _) hjet
  have hzero := second_root_taylor hα hβ hα₀ hne
  have he : (∑ k ∈ Icc 2 n, term k) = -1 := eq_neg_of_add_eq_zero_right hzero
  by_cases hset : (Icc 2 n).Nonempty
  · obtain ⟨k,hk,hk'⟩ := hna.finset_image_add_of_nonempty term hset
    rw [he, v.map_neg, map_one] at hk'
    exact (hterm k hk).not_ge hk'
  · rw [not_nonempty_iff_eq_empty.mp hset, sum_empty] at he
    exact zero_ne_one (by linear_combination -he)

end Laguerre.Energy

namespace Laguerre.Adelic

open Polynomial Energy

variable {E : Type*} [Field E] [Algebra ℚ E]

local instance : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective

/-- The absolute value associated to a chosen finite-place norm. -/
def PrimeNorms.absoluteValue (v : PrimeNorms E) (p : Nat.Primes) : AbsoluteValue E ℝ where
  toFun := v.norm p
  map_mul' := map_mul _
  nonneg' := v.nonneg p
  eq_zero' := fun _ => map_eq_zero _
  add_le' := fun x y => (v.nonarchimedean p x y).trans
    (max_le (le_add_of_nonneg_right (v.nonneg p y)) (le_add_of_nonneg_left (v.nonneg p x)))

theorem PrimeNorms.absoluteValue_nonarchimedean (v : PrimeNorms E) (p : Nat.Primes) :
    IsNonarchimedean (v.absoluteValue p) := v.nonarchimedean p

/-- An algebraic integer has norm at most one at each finite place. -/
theorem PrimeNorms.norm_le_one_of_integral (v : PrimeNorms E) (p : Nat.Primes)
    {x : E} (hx : IsIntegral ℤ x) : v.norm p x ≤ 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have h := integral_nonneg (v.place p) hx
  rw [← coe_valHeight (v.place p) hx0] at h
  have hheight : 0 ≤ valHeight (v.place p) x := by exact_mod_cast h
  rw [PrimeNorms.place, logValuation_height hx0] at hheight
  have hp : 0 < Real.log (p.val:ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hlog : Real.log (v.norm p x) ≤ 0 := by
    have hh := (le_div_iff₀ hp).mp hheight
    linarith
  exact (Real.log_nonpos_iff (v.nonneg p x)).mp hlog

private theorem primeNorm_factorial_inv (v : PrimeNorms E) (p : Nat.Primes) (k : ℕ) :
    (v.absoluteValue p (k.factorial:E))⁻¹ = (p.val:ℝ)^(k.factorial.factorization p.val) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have he := v.on_rat p (k.factorial:ℚ)
  rw [map_natCast] at he
  change (v.norm p (k.factorial:E))⁻¹ = _
  rw [he, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast Nat.factorial_ne_zero _),
    Rat.cast_zpow, Rat.cast_natCast, padicValRat.of_nat, zpow_neg, inv_inv,
    zpow_natCast, Nat.factorization_def _ p.property]

/-- The exact finite-place correction in Lemma 3.3. It is zero above the
degree, as required for the global product formula. -/
def separationAllowance (n p : ℕ) : ℝ := if p ≤ n then 1/((p:ℝ)-1) else 0

theorem separationAllowance_nonneg (n : ℕ) (p : Nat.Primes) :
    0 ≤ separationAllowance n p.val := by
  unfold separationAllowance
  split_ifs
  · have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    positivity
  · rfl

omit [Algebra ℚ E] in
private theorem integral_H_root {n s : ℕ} {α : E} (hα : (H n (s:E)).IsRoot α) :
    IsIntegral ℤ α := by
  refine ⟨H n (s:ℤ), monic_H _ _, ?_⟩
  change aeval α (H n (s:ℤ)) = 0
  simpa only [← Polynomial.eval_map_algebraMap, map_H, map_natCast,
    map_intCast, Int.cast_natCast] using hα.eq_zero

private theorem H_root_ne_zero {n s : ℕ} (hs : 0 < s) {α : E}
    (hα : (H n (s:E)).IsRoot α) : α ≠ 0 := by
  intro hz
  have hnonzero : ∀ k : ℕ, rising (s:E) k ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [rising_succ]
      apply mul_ne_zero ih
      exact_mod_cast (show s+k ≠ 0 by omega)
  exact hnonzero n (by simpa [hz] using hα.eq_zero)

/-- The norm form of the p-adic root separation inequality. -/
theorem primeNorm_root_separation (v : PrimeNorms E) (p : Nat.Primes)
    {n s : ℕ} (hs : 0 < s) {α β : E}
    (hα : (H n (s:E)).IsRoot α) (hβ : (H n (s:E)).IsRoot β) (hne : β ≠ α) :
    v.norm p α / (p.val:ℝ)^(separationAllowance n p.val) ≤ v.norm p (β-α) := by
  have ha₀ := H_root_ne_zero hs hα
  have ha : v.absoluteValue p α ≤ 1 := v.norm_le_one_of_integral p (integral_H_root hα)
  apply nonarch_root_separation (v.absoluteValue p) (v.absoluteValue_nonarchimedean p)
    hα hβ ha₀ hne ha (Real.rpow_pos_of_pos (by exact_mod_cast p.property.pos) _)
  intro k hk hkn
  by_cases hpn : p.val ≤ n
  · simpa only [separationAllowance, if_pos hpn, padeRadiusInv] using
      padic_factorial_inv_bound p.property (v.absoluteValue p) (fun q => by
        change v.norm p _ = _
        simpa only [eq_ratCast] using v.on_rat p q)
        (show 0 < k by omega)
  · rw [separationAllowance, if_neg hpn, Real.rpow_zero, one_pow,
      primeNorm_factorial_inv, Nat.factorization_factorial_eq_zero_of_lt
        (lt_of_le_of_lt hkn (lt_of_not_ge hpn)), pow_zero]

/-- Lemma 3.3, at every prime and every positive integral parameter. The
valuation is any chosen extension of the normalized rational p-adic norm. -/
theorem padic_root_separation (v : PrimeNorms E) (p : Nat.Primes)
    {n s : ℕ} (hs : 0 < s) {α β : E}
    (hα : (H n (s:E)).IsRoot α) (hβ : (H n (s:E)).IsRoot β) (hne : α ≠ β) :
    valHeight (v.place p) (α-β) ≤ valHeight (v.place p) α + separationAllowance n p.val := by
  have ha₀ := H_root_ne_zero hs hα
  have hd₀ : α-β ≠ 0 := sub_ne_zero.mpr hne
  have hnorm := primeNorm_root_separation v p hs hα hβ hne.symm
  have hswap : v.norm p (β-α) = v.norm p (α-β) :=
    (v.absoluteValue p).map_sub β α
  rw [hswap] at hnorm
  have hpa : 0 < v.norm p α := (v.absoluteValue p).pos ha₀
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hlogp : 0 < Real.log (p.val:ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hlog := Real.log_le_log (div_pos hpa (Real.rpow_pos_of_pos hp _)) hnorm
  rw [Real.log_div hpa.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at hlog
  rw [PrimeNorms.place, logValuation_height hd₀, logValuation_height ha₀]
  apply (div_le_iff₀ hlogp).mpr
  have he : (-Real.log (v.norm p α) / Real.log (p.val:ℝ) + separationAllowance n p.val) *
      Real.log (p.val:ℝ) = -Real.log (v.norm p α) + separationAllowance n p.val * Real.log (p.val:ℝ) := by
    field_simp
  rw [he]
  linarith

/-- The root-set interface used by the adelic matrix energy theorem. -/
theorem padic_rootSet_separation (v : PrimeNorms E) (p : Nat.Primes)
    {n s : ℕ} (hs : 0 < s) (a b : (H n (s:ℚ)).rootSet E) (hne : a ≠ b) :
    valHeight (v.place p) (a.val-b.val) ≤
      valHeight (v.place p) a.val + separationAllowance n p.val := by
  have hroot (z : (H n (s:ℚ)).rootSet E) : (H n (s:E)).IsRoot z.val := by
    have h := Polynomial.aeval_eq_zero_of_mem_rootSet z.property
    change (H n (s:E)).eval z.val = 0
    simpa only [← Polynomial.eval_map_algebraMap, map_H, map_natCast] using h
  exact padic_root_separation v p hs (hroot a) (hroot b) (fun he => hne (Subtype.ext he))

end Laguerre.Adelic
