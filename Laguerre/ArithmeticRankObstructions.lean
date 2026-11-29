import Laguerre.NearbyQuotientRank
import Laguerre.BakerWustholzConsequences
import Laguerre.BoundedPrimeIrreducibility
import Laguerre.PositiveDiscriminant

/-!
# Prime support and quotient-rank obstructions to uniform arithmetic

A fixed bound on the ranks of the small-radical four-fiber pairs gives
irreducibility and alternating containment in odd degree, and full
symmetric action in degree three modulo four.

Every possible reducible member has a small-radical four-fiber pair
with necessarily growing support among primes below the degree.
Every possible irreducible member without alternating containment has
an actual imaginary quadratic block system and a nearby-node witness
whose nine large logarithms are independent modulo its small logarithms.
These necessary conditions are intermediate results. The unconditional
effective arithmetic theorem is assembled in `Laguerre.TheoremOneOne`.
-/

noncomputable section
namespace Laguerre
open Filter Real Asymptotics Polynomial UniqueFactorizationMonoid
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A prescribed bound on the prime rank of every small-radical
four-fiber pair gives both irreducibility and alternating containment
in odd degree, uniformly in the positive integral parameter. -/
theorem exists_odd_arithmetic_of_bounded_four_fiber_rank (R : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      (∀ i j : ℕ, i < j → j ≤ 3 → radical ((s+i)*(s+j)) < n^6 →
        ((s+i)*(s+j)).primeFactors.card ≤ R) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni,hi⟩ := exists_irreducible_of_bounded_four_fiber_rank R
  obtain ⟨Na,ha⟩ := exists_odd_degree_containsAlternating
  refine ⟨max Ni Na,?_⟩
  intro n s hn ho hs hRank
  have hirr := hi n s (by omega) hs hRank
  exact ⟨hirr,ha n s (by omega) ho hs hirr⟩

/-- In degree three modulo four the same unconditional arithmetic
criterion gives the full symmetric Galois action. -/
theorem exists_symmetric_three_mod_four_of_bounded_four_fiber_rank (R : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → n % 4 = 3 → 0 < s →
      (∀ i j : ℕ, i < j → j ≤ 3 → radical ((s+i)*(s+j)) < n^6 →
        ((s+i)*(s+j)).primeFactors.card ≤ R) →
      Irreducible (H n (s : ℚ)) ∧
        (Polynomial.Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ := by
  obtain ⟨N,hN⟩ := exists_odd_arithmetic_of_bounded_four_fiber_rank R
  refine ⟨N,?_⟩
  intro n s hn hmod hs hRank
  have ho : Odd n := ⟨n/2,by omega⟩
  obtain ⟨hirr,ha⟩ := hN n s hn ho hs hRank
  exact ⟨hirr,galois_image_eq_top_of_mod_four hs (Or.inr hmod) ha⟩

/-- The remaining quadratic-block window eventually lies in the range
of the one-root logarithmic relation obstruction. -/
theorem exists_baker_wustholz_counterexample_window_threshold :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      3 ≤ n ∧ (Real.log (n : ℝ))^6 ≤ n ∧
      (n : ℝ) ≤ (n : ℝ)^2/(128000*(2 : ℝ)^128*(Real.log n)^7) ∧
      1000*(n : ℝ)^6*Real.log n ≤ (n : ℝ)^7 := by
  let D : ℝ := 128000*(2 : ℝ)^128
  have hD : (1000 : ℝ) ≤ D := by norm_num [D]
  have hD0 : 0 < D := by linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlittle : (fun x : ℝ => (Real.log x)^7) =o[atTop]
      (fun x : ℝ => x) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop ((7 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)
  have hslow := (hlittle.bound (show (0 : ℝ) < 1/D by positivity)).filter_mono hcast
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  apply eventually_atTop.mp
  filter_upwards [hslow,hlog,eventually_ge_atTop (3 : ℕ)] with n hh hu hn
  change 1 ≤ Real.log (n : ℝ) at hu
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hup : 0 < Real.log (n : ℝ) := by linarith
  change ‖(Real.log (n : ℝ))^7‖ ≤ (1/D)*‖(n : ℝ)‖ at hh
  rw [Real.norm_of_nonneg (pow_nonneg hu0 _),Real.norm_of_nonneg hn0] at hh
  have hmain := mul_le_mul_of_nonneg_left hh hD0.le
  have hcancel : D*((1/D)*(n : ℝ)) = n := by field_simp
  rw [hcancel] at hmain
  have hpow1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ))^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by norm_num : 1 ≤ 7)
  have hpow6 : (Real.log (n : ℝ))^6 ≤ (Real.log (n : ℝ))^7 :=
    pow_le_pow_right₀ hu (by norm_num : 6 ≤ 7)
  have hsmall : 1000*Real.log (n : ℝ) ≤ n :=
    (mul_le_mul hD hpow1 hu0 hD0.le).trans hmain
  refine ⟨hn,?_,?_,?_⟩
  · exact (hpow6.trans (le_mul_of_one_le_left (pow_nonneg hu0 _)
      (show 1 ≤ D by linarith))).trans hmain
  · change (n : ℝ) ≤ (n : ℝ)^2/(D*(Real.log n)^7)
    apply (le_div_iff₀ (show 0 < D*(Real.log (n : ℝ))^7 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmain hn0]
  · calc
      _ = (n : ℝ)^6*(1000*Real.log n) := by ring
      _ ≤ (n : ℝ)^6*n := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hn0 _)
      _ = _ := by ring

/-- Every surviving root block is imaginary quadratic and supplies
an actual nearby-node witness whose reference logarithm and eight
extracted-root logarithms are independent modulo its cofactor and
exceptional-prime logarithms. No witness or logarithmic estimate is
assumed by the caller. -/
theorem exists_imaginary_two_block_quotient_obstruction :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      ∀ _hf : Irreducible (H n (s : ℚ)), ∀ B : RootBlock (H n (s : ℚ)),
        B.count = 2 ∧ ¬B.HasRealEmbedding ∧
        bakerWustholzLogCutoff n < Real.log s ∧
        Real.log s < 1000*(n : ℝ)^6*Real.log n ∧
        ∃ W : NearbyBlockWitness n s,
          LinearIndependent ℚ (fun i : Fin 9 =>
            W.weightedPowerData.smallLogSpan.mkQ
              (Real.log (W.weightedPowerData.largeLogBase i))) := by
  obtain ⟨Nb,hb⟩ := exists_imaginary_two_block_obstruction
  obtain ⟨Nq,hq⟩ := exists_nearby_large_log_quotient_independent
  obtain ⟨Nw,hw⟩ := exists_nearbyBlockWitness
  obtain ⟨Nh,hh⟩ := exists_baker_wustholz_counterexample_window_threshold
  refine ⟨max Nb (max Nq (max Nw Nh)),?_⟩
  intro n s hn hs hf B
  obtain ⟨htwo,him,hlo,hhi⟩ := hb n s (by omega) hs hf B
  obtain ⟨hn3,hu6,hnQ,hcap⟩ := hh n (by omega)
  change (n : ℝ) ≤ bakerWustholzLogCutoff n at hnQ
  have hLlow : (n : ℝ) ≤ Real.log s := hnQ.trans hlo.le
  have hLupper : Real.log s ≤ (n : ℝ)^7 := hhi.le.trans hcap
  obtain ⟨W⟩ := hw n s (by omega) hs (hu6.trans hLlow) hf B
  exact ⟨htwo,him,hlo,hhi,W,hq n s (by omega) hs hLlow hLupper W.weightedPowerData⟩

/-- A combined unconditional description of every remaining possible
failure of Theorem 1.1. The reducible alternative has growing small-prime
support; the irreducible alternative has an actual imaginary two-block
system and the nine-dimensional quotient independence established above.
A single threshold precedes both the degree and the positive parameter. -/
theorem exists_arithmetic_counterexample_rank_obstructions :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      ¬(Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))) →
      ((((n : ℝ)^(1/(4 : ℝ))*Real.log n/16 < Real.log s ∧
          Real.log s < 2*(n : ℝ)*Real.log n) ∧
        ¬Irreducible (H n (s : ℚ))) ∧
        ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((s+i)*(s+j)) < n^6 ∧
          (((s+i)*(s+j)).primeFactors.filter (n ≤ ·)).card ≤ 5 ∧
          (let q := (((s+i)*(s+j)).primeFactors.filter (· < n)).card
           Real.log n < 4096*((q : ℝ)+7)*Real.log ((q : ℝ)+7))) ∨
      (Irreducible (H n (s : ℚ)) ∧
        ∃ B : RootBlock (H n (s : ℚ)), B.count = 2 ∧ ¬B.HasRealEmbedding ∧
          bakerWustholzLogCutoff n < Real.log s ∧
          Real.log s < 1000*(n : ℝ)^6*Real.log n ∧
          ∃ W : NearbyBlockWitness n s,
            LinearIndependent ℚ (fun i : Fin 9 =>
              W.weightedPowerData.smallLogSpan.mkQ
                (Real.log (W.weightedPowerData.largeLogBase i)))) := by
  obtain ⟨Nw,hw⟩ := exists_arithmetic_counterexample_windows
  obtain ⟨Np,hp⟩ := exists_reducible_four_fiber_small_prime_rank
  obtain ⟨Nb,hb⟩ := exists_imaginary_two_block_quotient_obstruction
  refine ⟨max Nw (max Np Nb),?_⟩
  intro n s hn hs hbad
  rcases hw n s (by omega) hs hbad with hred | ⟨hf,B,hB⟩
  · exact Or.inl ⟨hred,hp n s (by omega) hs hred.2⟩
  · exact Or.inr ⟨hf,B,hb n s (by omega) hs hf B⟩

end Laguerre
