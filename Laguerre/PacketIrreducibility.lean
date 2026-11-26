import Laguerre.FactorPacketEnergy
import Laguerre.Uniformity

/-!
# A finite numerical irreducibility criterion

For a putative degree-`d` factor, every large-prime packet has an integer
occupation in an explicitly finite set. The minimum squared discrepancy
over that set gives a local energy lower bound. Summing over any selected
finite set of packet primes and comparing with the proved global budget
certifies irreducibility of the actual generalized Laguerre polynomial.

The occupation sets and their integer minima are finite arithmetic data.
The criterion needs only `n ≥ 2` and `s ≥ n`, and does not use the large
degree threshold in the uniform theorem. It specializes the manuscript's
general numerical energy criterion, with divisibility obtained directly
from the rational constant coefficient of a factor.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset
open scoped Classical

/-- All possible occupations of a packet of size `n-j` by a degree-`d`
rational factor. Natural subtraction implements the lower bound
`max (0, d-j)`. -/
def admissiblePacketOccupations (n d j e : ℕ) : Finset ℕ :=
  (Icc (d-j) (min d (n-j))).filter (fun k => n-j ∣ e*k)

@[simp] theorem mem_admissiblePacketOccupations {n d j e k : ℕ} :
    k ∈ admissiblePacketOccupations n d j e ↔
      d-j ≤ k ∧ k ≤ min d (n-j) ∧ n-j ∣ e*k := by
  simp only [admissiblePacketOccupations, mem_filter, mem_Icc, and_assoc]

/-- The occupation divisibility is exactly divisibility by the reduced
Newton denominator `N / gcd(N,e)`. -/
theorem packet_divisibility_iff {N e k : ℕ} (hN : 0 < N) :
    N ∣ e*k ↔ N / Nat.gcd N e ∣ k := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left N e) (Nat.gcd_pos_of_pos_left e hN)]
  exact dvd_gcd_mul_iff_dvd_mul.symm

/-- The admissible set in the equivalent reduced-denominator formulation
used in the manuscript. -/
theorem mem_admissiblePacketOccupations_iff_reduced {n d j e k : ℕ} (hj : j < n) :
    k ∈ admissiblePacketOccupations n d j e ↔
      d-j ≤ k ∧ k ≤ min d (n-j) ∧ (n-j) / Nat.gcd (n-j) e ∣ k := by
  rw [mem_admissiblePacketOccupations, packet_divisibility_iff (Nat.sub_pos_of_lt hj)]

/-- An integer-valued squared occupation discrepancy. -/
def packetDiscrepancy (n d N k : ℕ) : ℕ :=
  (((n*k:ℕ):ℤ)-((d*N:ℕ):ℤ)).natAbs^2

theorem packetDiscrepancy_cast (n d N k : ℕ) :
    (packetDiscrepancy n d N k : ℝ) = ((n:ℝ)*k-(d:ℝ)*N)^2 := by
  simp only [packetDiscrepancy, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, sq_abs]

/-- The least integer squared discrepancy among admissible occupations.
Its value on an empty set is `0`; emptiness is checked separately in the
irreducibility criterion. -/
def packetMinimum (n d j e : ℕ) : ℕ :=
  if h : (admissiblePacketOccupations n d j e).Nonempty then
    ((admissiblePacketOccupations n d j e).image
      (packetDiscrepancy n d (n-j))).min' (h.image _)
  else 0

theorem packetMinimum_le {n d j e k : ℕ}
    (hk : k ∈ admissiblePacketOccupations n d j e) :
    packetMinimum n d j e ≤ packetDiscrepancy n d (n-j) k := by
  rw [packetMinimum, dif_pos ⟨k,hk⟩]
  exact min'_le _ _ (mem_image_of_mem _ hk)

/-- The local energy guaranteed by a single selected packet prime. -/
def packetEnergyLower (n s d j p : ℕ) : ℝ :=
  ((s+j).factorization p:ℝ) * Real.log p /
    (((n-j:ℕ):ℝ)*(n:ℝ)^2) * packetMinimum n d j ((s+j).factorization p)

/-- The explicit global energy budget per unit trace. The finite correction
sum runs over exactly the primes at most `n`. -/
def packetEnergyBudget (n s : ℕ) : ℝ :=
  Real.log (20*((s:ℝ)+n)/Real.sqrt ((s:ℝ)/n)) +
    ∑ p ∈ n.factorial.primeFactors, Real.log p / ((p:ℝ)-1)

namespace Adelic
open Energy
variable {E : Type*} [Field E] [Algebra ℚ E]

/-- Every actual rational factor occupies each packet in the finite
admissible set, including both the capacity and complement bounds. -/
theorem factor_packet_mem_admissible (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) :
    factorPacketCount v p f ∈
      admissiblePacketOccupations n f.natDegree j ((s+j).factorization p.val) := by
  classical
  let A := factorRootFinset (E:=E) f (H n (s:ℚ)) (monic_H _ _).ne_zero hdiv
  let C := nodePacket v p n s
  have hsplit' : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits := by
    simpa only [map_H,map_natCast] using hsplit
  have hsep := laguerre_separable n hs
  have hfsplit := hsplit'.of_dvd ((monic_H _ _).map (algebraMap ℚ E)).ne_zero
    (Polynomial.map_dvd (algebraMap ℚ E) hdiv)
  have hA : A.card = f.natDegree :=
    factorRootFinset_card f _ _ hdiv (hsep.of_dvd hdiv) hfsplit
  have hC : C.card = n-j := nodePacket_card v p hnp hs hj hnode hsplit
  have hI : (A ∩ C).card = factorPacketCount v p f :=
    factor_node_intersection_card v p hs f hdiv
  have hΩ : Fintype.card ((H n (s:ℚ)).rootSet E) = n := by
    simpa only [natDegree_H] using Polynomial.card_rootSet_eq_natDegree hsep hsplit'
  have hU : (A ∪ C).card ≤ n := by
    simpa only [hΩ] using (card_le_univ (A ∪ C))
  have htotal := card_union_add_card_inter A C
  have hcap := card_le_card (inter_subset_right : A ∩ C ⊆ C)
  rw [hA,hC,hI] at htotal
  rw [hI,hC] at hcap
  exact mem_admissiblePacketOccupations.mpr ⟨by omega,
    le_min (factorPacketCount_le_natDegree v p f) hcap,
    node_factor_occupation_dvd v p hnp hs hj hnode hsplit hf hdiv⟩

/-- A finite arithmetic minimum bounds the actual energy of a factor. -/
theorem packetEnergyLower_le_factor_energy (v : PrimeNorms E) (p : Nat.Primes)
    {n s j : ℕ} (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) (hsplit : (H n (s:E)).Splits)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) :
    packetEnergyLower n s f.natDegree j p.val ≤
      weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n)
        (factorChargeMatrix (E:=E) n s f hdiv) p.val := by
  have hmin := packetMinimum_le
    (factor_packet_mem_admissible v p hnp hs hj hnode hsplit hf hdiv)
  have hmin' : (packetMinimum n f.natDegree j ((s+j).factorization p.val):ℝ) ≤
      ((n:ℝ)*factorPacketCount v p f-(f.natDegree:ℝ)*(n-j:ℕ))^2 := by
    rw [← packetDiscrepancy_cast]
    exact_mod_cast hmin
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN : (0:ℝ) < (n-j:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hcoef : 0 ≤ ((s+j).factorization p.val:ℝ)*Real.log p.val /
      (((n-j:ℕ):ℝ)*(n:ℝ)^2) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hmin' hcoef
  rw [factor_node_weightedEnergy v p hnp hs hj hnode hsplit f hdiv]
  unfold packetEnergyLower
  apply hbound.trans_eq
  field_simp [hn.ne',hN.ne']

/-- The energy of any finite prime selection is bounded by the full,
nonnegative finite-place energy. -/
private theorem selected_sum_le {F : ℕ → ℝ} (hF : ∀ p, 0 ≤ F p)
    (P S : Finset ℕ) (hout : ∀ p ∉ S, F p = 0) :
    ∑ p ∈ P, F p ≤ ∑ p ∈ S, F p := by
  classical
  calc
    _ ≤ ∑ p ∈ P ∪ S, F p :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => hF p)
    _ = ∑ p ∈ S, F p :=
      (sum_subset subset_union_right (fun p _ hp => hout p hp)).symm

/-- A putative rational factor forces the sum of the finite packet minima
below the explicit global budget. -/
theorem factor_packet_minima_le [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (ι : E →ₐ[ℚ] ℂ) (hsplit : (H n (s:E)).Splits)
    (P : Finset ℕ) (j : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ n < p ∧ j p < n ∧ p ∣ s+j p)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) :
    (∑ p ∈ P, packetEnergyLower n s f.natDegree (j p) p) ≤
      ((n:ℝ)*(f.natDegree/(n:ℝ))*(1-f.natDegree/(n:ℝ))) * packetEnergyBudget n s := by
  have hs0 : 0 < s := by omega
  have hsplit' : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits := by
    simpa only [map_H,map_natCast] using hsplit
  obtain ⟨hQ,hrow,hinv,htrace⟩ :=
    factorChargeMatrix_data (by omega : 0 < n) hs0 f hdiv hsplit'
  obtain ⟨hpos,S,_,hout,_,hupper⟩ :=
    laguerre_matrix_energy v hn hs ι (factorChargeMatrix n s f hdiv) hQ hrow hinv
  rw [htrace,laguerreCorrection_sum] at hupper
  change (∑ p ∈ P, _) ≤ _
  apply le_trans _ hupper
  apply le_trans _ (selected_sum_le hpos P S hout)
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hpn,hjn,hnode⟩ := hP p hp
  exact packetEnergyLower_le_factor_energy v ⟨p,hpr⟩ hpn hs0 hjn hnode hsplit hf hdiv

end Adelic

/-- A purely local finite occupation test. If every possible smaller factor
degree is excluded by at least one selected packet, irreducibility follows
for every positive parameter, without an archimedean size hypothesis. -/
theorem irreducible_of_packet_occupations {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (P : Finset ℕ) (j : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ n < p ∧ j p < n ∧ p ∣ s+j p)
    (htest : ∀ d : ℕ, 0 < d → 2*d ≤ n →
      ∃ p ∈ P, admissiblePacketOccupations n d (j p)
        ((s+j p).factorization p) = ∅) :
    Irreducible (H n (s:ℚ)) := by
  classical
  by_contra hr
  obtain ⟨d,hd,hdhalf,f,hf,hdeg,hdiv⟩ := exists_smallFactor n s hn hr
  obtain ⟨p,hp,hempty⟩ := htest d hd hdhalf
  obtain ⟨hpr,hpn,hjn,hnode⟩ := hP p hp
  let E := (H n (s:ℚ)).SplittingField
  let v := Adelic.PrimeNorms.canonical E
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  have hmem := Adelic.factor_packet_mem_admissible
    v ⟨p,hpr⟩ hpn hs hjn hnode hsplit hf hdiv
  rw [hdeg,hempty] at hmem
  exact notMem_empty _ hmem

/-- A finite numerical test for irreducibility of `H n s`. Every prime in
`P` is supplied with a node `j p` that it divides. For each possible smaller
factor degree, either the finite occupation constraints are inconsistent,
or their minimum total energy exceeds the proved global upper bound.

All hypotheses are arithmetic facts about `n`, `s`, and finitely many
primes; no hypothesis refers to unknown factors, roots, or energy data. -/
theorem irreducible_of_packet_minima {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (P : Finset ℕ) (j : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ n < p ∧ j p < n ∧ p ∣ s+j p)
    (htest : ∀ d : ℕ, 0 < d → 2*d ≤ n →
      (∃ p ∈ P, admissiblePacketOccupations n d (j p)
        ((s+j p).factorization p) = ∅) ∨
      ((n:ℝ)*(d/(n:ℝ))*(1-d/(n:ℝ))) * packetEnergyBudget n s <
        ∑ p ∈ P, packetEnergyLower n s d (j p) p) :
    Irreducible (H n (s:ℚ)) := by
  classical
  by_contra hr
  obtain ⟨d,hd,hdhalf,f,hf,hdeg,hdiv⟩ := exists_smallFactor n s (by omega) hr
  have hs0 : 0 < s := by omega
  let E := (H n (s:ℚ)).SplittingField
  have : IsSplittingField ℚ E (H n (s:ℚ)) :=
    Polynomial.IsSplittingField.splittingField (H n (s:ℚ))
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field
    (p := H n (s:ℚ)) (Adelic.laguerre_separable n hs0)
  let v := Adelic.PrimeNorms.canonical E
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  rcases htest d hd hdhalf with hempty | hlarge
  · obtain ⟨p,hp,hempty⟩ := hempty
    obtain ⟨hpr,hpn,hjn,hnode⟩ := hP p hp
    have hmem := Adelic.factor_packet_mem_admissible
      v ⟨p,hpr⟩ hpn hs0 hjn hnode hsplit hf hdiv
    rw [hdeg,hempty] at hmem
    exact notMem_empty _ hmem
  · have hupper := Adelic.factor_packet_minima_le v hn hs ι hsplit P j hP hf hdiv
    rw [hdeg] at hupper
    exact (not_lt_of_ge hupper) hlarge

/-- The normalized local summand in the manuscript's numerical
irreducibility criterion. Its denominator is `n N d (n-d)`, where
`N = n-j` is the packet size. -/
def normalizedPacketEnergyLower (n s d j p : ℕ) : ℝ :=
  ((s+j).factorization p:ℝ) * Real.log p /
    ((n:ℝ)*(n-j:ℕ)*(d:ℝ)*(n-d:ℕ)) * packetMinimum n d j ((s+j).factorization p)

theorem trace_mul_normalizedPacketEnergyLower {n d j : ℕ} (hd : 0 < d)
    (hdn : d < n) (hj : j < n) (s p : ℕ) :
    ((n:ℝ)*(d/(n:ℝ))*(1-d/(n:ℝ))) * normalizedPacketEnergyLower n s d j p =
      packetEnergyLower n s d j p := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN : ((n-j:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hj).ne'
  have hnd : (n:ℝ)-(d:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdn.ne')
  unfold normalizedPacketEnergyLower packetEnergyLower
  rw [Nat.cast_sub hdn.le]
  field_simp [hn,hd',hN,hnd]

/-- The normalized form of the finite numerical criterion: for every
potential factor degree the minimum normalized packet energy must exceed
`packetEnergyBudget`, unless an occupation set is empty. -/
theorem irreducible_of_normalized_packet_minima {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (P : Finset ℕ) (j : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ n < p ∧ j p < n ∧ p ∣ s+j p)
    (htest : ∀ d : ℕ, 0 < d → 2*d ≤ n →
      (∃ p ∈ P, admissiblePacketOccupations n d (j p)
        ((s+j p).factorization p) = ∅) ∨
      packetEnergyBudget n s <
        ∑ p ∈ P, normalizedPacketEnergyLower n s d (j p) p) :
    Irreducible (H n (s:ℚ)) := by
  apply irreducible_of_packet_minima hn hs P j hP
  intro d hd hdhalf
  rcases htest d hd hdhalf with hempty | hlarge
  · exact Or.inl hempty
  · right
    have hdn : d < n := by omega
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hratio : (d:ℝ)/n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hdn)
    have htrace : 0 < (n:ℝ)*(d/(n:ℝ))*(1-d/(n:ℝ)) := by positivity
    have h := mul_lt_mul_of_pos_left hlarge htrace
    rw [mul_sum] at h
    apply h.trans_eq
    apply sum_congr rfl
    intro p hp
    exact trace_mul_normalizedPacketEnergyLower hd hdn (hP p hp).2.2.1 s p

end Laguerre
