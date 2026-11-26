import Laguerre.EnergyPadicSeparation
import Laguerre.LaguerreRootPackets

/-!
# Rational factors occupy integral fractions of a local root packet

If the roots of a monic rational polynomial have norms either one or `r`,
their product has norm `r^k`, where `k` is the number in the nonunit packet.
The constant coefficient has integral p-adic valuation. Comparing its norm
with `r^N = p^(-e)` proves `N ∣ e*k` without an inertia-group hypothesis.
-/

noncomputable section
namespace Laguerre.Adelic

open Polynomial

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The number of roots of a rational polynomial in the open unit disk,
counted with multiplicity. The field and the extension of the norm are fixed. -/
def factorPacketCount (v : PrimeNorms E) (p : Nat.Primes) (f : ℚ[X]) : ℕ := by
  classical
  exact ((f.aroots E).filter fun a => v.norm p a < 1).card

theorem factorPacketCount_le_natDegree (v : PrimeNorms E) (p : Nat.Primes) (f : ℚ[X]) :
    factorPacketCount v p f ≤ f.natDegree := by
  classical
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans f.card_roots_map_le_natDegree

private theorem product_packet_norms (v : PrimeNorms E) (p : Nat.Primes)
    {r : ℝ} (hr : r < 1) (t : Multiset E)
    (ht : ∀ a ∈ t, v.norm p a = 1 ∨ v.norm p a = r) :
    (t.map (v.norm p)).prod = r ^ (t.filter fun a => v.norm p a < 1).card := by
  classical
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have htail : ∀ x ∈ t, v.norm p x = 1 ∨ v.norm p x = r :=
      fun x hx => ht x (Multiset.mem_cons_of_mem hx)
    obtain ha | ha := ht a (Multiset.mem_cons_self _ _)
    · simp [ha, ih htail]
    · simp [ha, hr, ih htail, pow_succ, mul_comm]

/-- The constant term records the number of roots in a packet of common norm. -/
theorem factor_constant_packet_norm (v : PrimeNorms E) (p : Nat.Primes)
    {f : ℚ[X]} (hf : f.Monic) (hsplit : (f.map (algebraMap ℚ E)).Splits)
    {r : ℝ} (hr : r < 1)
    (hroots : ∀ a ∈ f.aroots E, v.norm p a = 1 ∨ v.norm p a = r) :
    v.norm p (algebraMap ℚ E (f.coeff 0)) = r^(factorPacketCount v p f) := by
  classical
  have he := hsplit.eval_eq_prod_roots_of_monic (hf.map (algebraMap ℚ E)) 0
  have hw := congrArg (v.absoluteValue p) he
  rw [← coeff_zero_eq_eval_zero, coeff_map] at hw
  have hprod := product_packet_norms v p hr (f.aroots E) hroots
  change _ = r^((f.aroots E).filter fun a => v.norm p a < 1).card
  rw [← hprod]
  simp only [zero_sub, map_multiset_prod, Multiset.map_map,
    Function.comp_def, AbsoluteValue.map_neg] at hw
  change v.norm p ((algebraMap ℚ E) (f.coeff 0)) =
    ((f.aroots E).map (v.norm p)).prod at hw
  exact hw

/-- The denominator of a packet slope restricts the number of roots selected
by every monic rational factor. No irreducibility or inertia assumption is used. -/
theorem factor_packet_occupation_dvd (v : PrimeNorms E) (p : Nat.Primes)
    {f : ℚ[X]} (hf : f.Monic) (hsplit : (f.map (algebraMap ℚ E)).Splits)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N e : ℕ}
    (hrpow : r^N = (p.val:ℝ)^(-(e:ℤ)))
    (hroots : ∀ a ∈ f.aroots E, v.norm p a = 1 ∨ v.norm p a = r) :
    N ∣ e * factorPacketCount v p f := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let k := factorPacketCount v p f
  have hconst := factor_constant_packet_norm v p hf hsplit hr1 hroots
  have hq0 : f.coeff 0 ≠ 0 := by
    intro hq
    rw [hq, map_zero, map_zero] at hconst
    exact (pow_pos hr0 _).ne' hconst.symm
  have hnorm : (p.val:ℝ)^(-padicValRat p.val (f.coeff 0)) = r^k := by
    rw [v.on_rat p] at hconst
    rw [padicNorm.eq_zpow_of_nonzero hq0, Rat.cast_zpow, Rat.cast_natCast] at hconst
    exact hconst
  have heq : ((p.val:ℝ)^(-(e:ℤ)))^k =
      ((p.val:ℝ)^(-padicValRat p.val (f.coeff 0)))^N := by
    rw [← hrpow, hnorm, ← pow_mul, ← pow_mul, Nat.mul_comm N k]
  have hexp : (-(e:ℤ))*(k:ℤ) = -padicValRat p.val (f.coeff 0)*(N:ℤ) := by
    apply (zpow_right_strictMono₀ (by exact_mod_cast p.property.one_lt : 1 < (p.val:ℝ))).injective
    simpa only [zpow_mul, zpow_natCast] using heq
  exact Int.natCast_dvd_natCast.mp ⟨padicValRat p.val (f.coeff 0), by
    push_cast
    linear_combination -hexp⟩

/-- Lemma 3.18's occupation divisibility for an actual rational factor of
the Laguerre polynomial. All local root-packet data are derived from its
coefficients and the Newton endpoint root counts. -/
theorem node_factor_occupation_dvd (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) :
    n-j ∣ (s+j).factorization p.val * factorPacketCount v p f := by
  obtain ⟨r,hr0,hr1,hrpow,hroots,_,_⟩ := node_root_packets v p hnp hs hj hnode hsplit
  have hmap : f.map (algebraMap ℚ E) ∣ H n (s:E) := by
    simpa only [map_H,map_natCast] using Polynomial.map_dvd (algebraMap ℚ E) hdiv
  have hFsplit := hsplit.of_dvd (monic_H n (s:E)).ne_zero hmap
  have hsub : f.aroots E ≤ (H n (s:E)).roots :=
    Polynomial.roots.le_of_dvd (monic_H n (s:E)).ne_zero hmap
  exact factor_packet_occupation_dvd v p hf hFsplit hr0 hr1 hrpow
    (fun a ha => (hroots a (Multiset.mem_of_le hsub ha)).symm)

end Laguerre.Adelic
