import Laguerre.PacketEnergy
import Laguerre.FactorOccupation
import Laguerre.EnergyProjectors

/-!
# The Farey degree bound for rational Laguerre factors

This file connects the exact packets, rational factor occupations, and
Galois-invariant charge matrix to the proved Farey node argument. The degree
dichotomy is a theorem about the original polynomial, with no energy or
packet hypotheses left to supply.
-/

noncomputable section
namespace Laguerre.Adelic
open Polynomial Finset Energy
open scoped Classical

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The intersection of a factor's root set with the local packet counts
the same roots as the corresponding filtered root multiset. -/
theorem factor_node_intersection_card (v : PrimeNorms E) (p : Nat.Primes)
    {n s : ℕ} (hs : 0 < s) (f : ℚ[X]) (hdiv : f ∣ H n (s:ℚ)) :
    ((factorRootFinset f (H n (s:ℚ)) (monic_H _ _).ne_zero hdiv) ∩
      nodePacket v p n s).card = factorPacketCount v p f := by
  classical
  exact factorRootFinset_inter_card f (H n (s:ℚ)) (monic_H _ _).ne_zero hdiv
    ((laguerre_separable n hs).of_dvd hdiv) (nodePacket v p n s)
    (fun z => v.norm p z < 1) (mem_nodePacket v p n s)

/-- The exact local energy of an actual rational factor, in occupation
coordinates. -/
theorem factor_node_weightedEnergy (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    (f : ℚ[X]) (hdiv : f ∣ H n (s:ℚ)) :
    weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
      (factorChargeMatrix (E:=E) n s f hdiv) p.val =
      (n-j:ℕ) * ((factorPacketCount v p f:ℝ)/(n-j:ℕ) - f.natDegree/(n:ℝ))^2 *
        ((s+j).factorization p.val:ℝ) * Real.log p.val := by
  rw [node_packet_weightedEnergy v p hnp hs hj hnode hsplit]
  unfold factorChargeMatrix
  rw [chargeMatrix_blockMass,factor_node_intersection_card v p hs f hdiv,
    nodePacket_card v p hnp hs hj hnode hsplit]
  have hN : (n-j:ℕ) ≠ 0 := (Nat.sub_pos_of_lt hj).ne'
  have hN' : ((n-j:ℕ):ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp [hN']

/-- Occupation counts as a total function of integer prime indices, matching
the finite sums in the Farey argument. Nonprime indices are irrelevant. -/
def rationalFactorOccupations (v : PrimeNorms E) (f : ℚ[X]) : ℕ → ℕ → ℕ :=
  fun _ p => if hp : p.Prime then factorPacketCount v ⟨p,hp⟩ f else 0

/-- The entire packet sum of a rational factor is bounded by its global
finite-place energy, with each large prime included at most once. -/
theorem factor_packet_sum_le (v : PrimeNorms E) {n s : ℕ} (hs : 0 < s)
    (hsplit : (H n (s:E)).Splits) (f : ℚ[X]) (hdiv : f ∣ H n (s:ℚ))
    (S : Finset ℕ)
    (hnonneg : ∀ p, 0 ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
      (factorChargeMatrix (E:=E) n s f hdiv) p)
    (hout : ∀ p ∉ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
      (factorChargeMatrix (E:=E) n s f hdiv) p = 0) :
    packetEnergySum n s (f.natDegree/(n:ℝ)) (rationalFactorOccupations v f) ≤
      ∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
        (factorChargeMatrix (E:=E) n s f hdiv) p := by
  have heq : packetEnergySum n s (f.natDegree/(n:ℝ)) (rationalFactorOccupations v f) =
      ∑ j ∈ range n, ∑ p ∈ (s+j).primeFactors.filter (n < ·),
        weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
          (factorChargeMatrix (E:=E) n s f hdiv) p := by
    unfold packetEnergySum
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpf,hpn⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    simpa only [rationalFactorOccupations,dif_pos hpr] using
      (factor_node_weightedEnergy v ⟨p,hpr⟩ hpn hs (mem_range.mp hj)
        (Nat.dvd_of_mem_primeFactors hpf) hsplit f hdiv).symm
  rw [heq]
  exact node_prime_sum_le n s _ hnonneg S hout

/-- The Farey dichotomy in any finite Galois splitting field. The energy
upper bound, packet occupation divisibility, and node selection are all
derived from the polynomial and its monic rational divisor. -/
theorem factor_farey_bound [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    (ι : E →ₐ[ℚ] ℂ) (hsplit : (H n (s:E)).Splits)
    (f : ℚ[X]) (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hd : 0 < f.natDegree) (hdhalf : 2*f.natDegree ≤ n) :
    (f.natDegree:ℝ) < 4800 ∨ ((n:ℝ)/4800)^(1/4:ℝ) <
      Real.log ((s:ℝ)+n)/Real.log n := by
  have hn0 : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hns : n ≤ s := by
    have hpow : (n:ℝ) ≤ (n:ℝ)^(5/2:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1:ℝ) ≤ 5/2)
    exact_mod_cast hpow.trans hbig
  have hspl : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits := by
    simpa only [map_H,map_natCast] using hsplit
  obtain ⟨hpos,S,_,hout,hupper⟩ :=
    factor_energy_budget v hn hns hu ι f hdiv hd (by omega) hspl
  apply farey_dichotomy_of_packet_bound hn0 hs hu hbig hd hdhalf
    (rationalFactorOccupations v f)
  · intro j hj p hp hpn
    have hpr := Nat.prime_of_mem_primeFactors hp
    simpa only [rationalFactorOccupations,dif_pos hpr,mul_comm] using
      node_factor_occupation_dvd v ⟨p,hpr⟩ hpn hs hj
        (Nat.dvd_of_mem_primeFactors hp) hsplit hf hdiv
  · exact (factor_packet_sum_le v hs hsplit f hdiv S hpos hout).trans_lt hupper

end Laguerre.Adelic

namespace Laguerre
open Polynomial

/-- Lemma 3.20 for every monic rational factor of the actual specialization.
The choice of a splitting field and all local/global energy data are internal
to the proof. -/
theorem farey_factor_degree {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hd : 0 < f.natDegree) (hdhalf : 2*f.natDegree ≤ n) :
    (f.natDegree:ℝ) < 4800 ∨ ((n:ℝ)/4800)^(1/4:ℝ) <
      Real.log ((s:ℝ)+n)/Real.log n := by
  let E := (H n (s:ℚ)).SplittingField
  have : IsSplittingField ℚ E (H n (s:ℚ)) :=
    Polynomial.IsSplittingField.splittingField (H n (s:ℚ))
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field
    (p := H n (s:ℚ)) (Adelic.laguerre_separable n hs)
  let v := Adelic.PrimeNorms.canonical E
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  exact Adelic.factor_farey_bound v hn hs hu hbig ι hsplit f hf hdiv hd hdhalf

end Laguerre
