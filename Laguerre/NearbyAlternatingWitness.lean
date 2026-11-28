import Laguerre.NearbyBlockWitness
import Laguerre.PrimeWidthAlternating

/-!
# Independent nearby powers forced by absence of alternating containment

The maximal-valuation allocation is purely arithmetic. We apply it to
prime-width nodes leaving at least three fixed roots. If a large-prime
valuation were not divisible by its width, the proved Newton and Jordan
theorems would already give alternating containment.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial Filter Real Asymptotics
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The nine-node allocation uses only the displayed local divisibility
conditions; a block partition is not needed. -/
theorem nearbyPowerWitness_of_budget {n s : ℕ} (I : Finset ℕ)
    (hI : I ⊆ nearbyBlockNodes n)
    (hdiv : ∀ j ∈ I, ∀ p : ℕ, p.Prime → n<p → p∣s+j → n-j∣(s+j).factorization p)
    (hn : 1<n) (hs : 2*n^2<s)
    (hbudget : (5^8:ℕ)+(n.primeCounting:ℝ)/3+
      (n:ℝ)*Real.log n/(1000*(Real.log n)^2)<I.card) :
    Nonempty (NearbyBlockWitness n s) := by
  let K : ℕ→ℕ := fun j=>n-j
  have hs0 : 0<s := by omega
  have hu : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hIne : I.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hzero : I.card=0 := Nat.eq_zero_of_le_zero h
    change (5^8:ℕ)+(n.primeCounting:ℝ)/3+
      (n:ℝ)*Real.log n/(1000*(Real.log n)^2)<(I.card:ℝ) at hbudget
    rw [hzero,Nat.cast_zero] at hbudget
    have hp : (0:ℝ)≤(n.primeCounting:ℝ)/3 := by positivity
    have hw : (0:ℝ)≤(n:ℝ)*Real.log n/(1000*(Real.log n)^2) := by positivity
    norm_num at hbudget
    linarith
  obtain ⟨r,hr,hm,ha,hprod⟩ := exists_maximal_prime_allocation
    (s:=s) I n.primesLE (fun j hj => nearbyBlockNodes_subset n (hI hj)) hIne
    (fun p hp=>Nat.prime_of_mem_primesLE hp) K
  let a : ℕ→ℕ := fun j=>(assignedNodePrimes n.primesLE r j).card
  let d : ℕ→ℕ := unassignedResiduePart n.primesLE r s K
  have hdpos (j:ℕ) : 0<d j := unassignedResiduePart_pos _ _ _ _ _
    (fun p hp=>Nat.prime_of_mem_primesLE hp)
  have hw (j:ℕ) : 0≤Real.log (d j) := Real.log_nonneg (by exact_mod_cast hdpos j)
  have ha' : (∑j∈I,(a j:ℝ))≤n.primeCounting := by
    rw [←Nat.cast_sum]
    dsimp only [a]
    rw [ha,Nat.primesLE_card_eq_primeCounting]
  have hW := sum_log_unassignedResiduePart_le (by omega : 0<n) I n.primesLE r K
    (fun p hp=>Nat.prime_of_mem_primesLE hp) hprod
  obtain ⟨J,hJI,hJcard,hJgood⟩ := exists_many_two_budget_indices I a (fun j=>Real.log (d j)) 2
    (K:=((5^8:ℕ):ℝ))
    (by positivity : 0<1000*(Real.log (n:ℝ))^2) (fun j _=>hw j) ha' hW
    (by simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using hbudget)
  let Z := J.image (fun j=>s+j)
  have hZcard : 5^(9-1)<Z.card := by
    have hJ : 5^8<J.card := by exact_mod_cast hJcard
    have hadd : Function.Injective (fun j:ℕ=>s+j) := fun _ _ h=>Nat.add_left_cancel h
    dsimp only [Z]
    rw [card_image_of_injective _ hadd]
    exact hJ
  have hZ (z:ℕ) (hz:z∈Z) : s≤z ∧ z≤s+n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hjn := mem_range.mp (nearbyBlockNodes_subset n (hI (hJI hj)))
    omega
  obtain ⟨z,hz,hzinj,hzind⟩ := independent_nearby_nodes (by omega : 0<n) hs Z hZ hZcard
  choose j hj hjz using fun i=>mem_image.mp (hz i)
  have hjI (i:Fin 9) : j i∈nearbyBlockNodes n := hI (hJI (hj i))
  have hjn (i:Fin 9) : j i<n := (mem_nearbyBlockNodes.mp (hjI i)).1
  have hP (i:Fin 9) : (n-j i).Prime := (mem_nearbyBlockNodes.mp (hjI i)).2.1
  have hdivnode (i:Fin 9) (p:ℕ) (hp:p.Prime) (hnp:n<p) (hnode:p∣s+j i) :
      K (j i)∣(s+j i).factorization p :=
    hdiv (j i) (hJI (hj i)) p hp hnp hnode
  refine ⟨{
    node := z
    node_lower := fun i=>(hZ _ (hz i)).1
    node_upper := fun i=>(hZ _ (hz i)).2
    node_injective := hzinj
    independent := hzind
    width := fun i=>n-j i
    width_prime := hP
    width_lower := fun i=>(mem_nearbyBlockNodes.mp (hjI i)).2.2
    width_upper := fun i=>Nat.sub_le _ _
    node_width := fun i=>by rw [Nat.sub_sub_self (hjn i).le]; exact (hjz i).symm
    cofactor := fun i=>d (j i)
    root := fun i=>powerRootPart (s+j i) (n-j i)
    cofactor_pos := fun i=>hdpos _
    root_pos := fun i=>powerRootPart_pos _ _
    primes := fun i=>assignedNodePrimes n.primesLE r (j i)
    prime_count := fun i=>(hJgood _ (hj i)).1
    primes_prime := fun i p hp=>Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    primes_small := fun i p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    exponent := fun i p=>(s+j i).factorization p%(n-j i)
    exponent_lt := fun i p _=>Nat.mod_lt _ (hP i).pos
    factorization := ?_
    cofactor_height := fun i=>(hJgood _ (hj i)).2 }⟩
  intro i
  have hsplit := powerFreePart_eq_unassigned_mul_assigned r K (hdivnode i)
  have heq := eq_powerFreePart_mul_powerRootPart (by omega : 0<s+j i) (n-j i)
  rw [show n-j i=K (j i) from rfl,hsplit] at heq
  rw [←hjz i]
  calc
    s+j i = (d (j i)*∏p∈assignedNodePrimes n.primesLE r (j i),
      p^((s+j i).factorization p%K (j i)))*powerRootPart (s+j i) (K (j i))^K (j i) := heq
    _ = _ := by dsimp only [K]; ring


/-- Prime-width node labels whose cycle leaves at least three fixed roots. -/
def alternatingNearbyNodes (n : ℕ) : Finset ℕ := nearbyBlockNodes n \ range 3

theorem alternatingNearbyNodes_card_loss (n : ℕ) :
    (nearbyBlockNodes n).card ≤ (alternatingNearbyNodes n).card+3 := by
  have h := card_sdiff_add_card_inter (nearbyBlockNodes n) (range 3)
  have hi := card_le_card (inter_subset_right :
    nearbyBlockNodes n ∩ range 3 ⊆ range 3)
  rw [card_range] at hi
  change (alternatingNearbyNodes n).card+_=(nearbyBlockNodes n).card at h
  omega

/-- A failed alternating conclusion forces prime-width divisibility at
all the retained nodes. The Newton denominator and the proved Jordan
theorem are applied to the actual Galois action. -/
theorem prime_dvd_alternatingNearby_node_of_not_containsAlternating {n s j p : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (hnot : ¬ContainsAlternating (H n (s:ℚ)))
    (hs : 0<s) (hj : j∈alternatingNearbyNodes n)
    (hp : p.Prime) (hnp : n<p) (hnode : p∣s+j) :
    n-j∣(s+j).factorization p := by
  obtain ⟨hjI,hj3⟩ := mem_sdiff.mp hj
  have hjlower : 3≤j := by simpa only [mem_range,not_lt] using hj3
  obtain ⟨hjn,hP,hlo⟩ := mem_nearbyBlockNodes.mp hjI
  by_contra hbad
  exact hnot (containsAlternating_of_node_prime_denominator hf hp hnp hs hjn hnode
    hP hlo (by omega) (dvd_refl _) hbad)

theorem eventually_nearbyPowerWitness_budget_with_three :
    ∀ᶠn:ℕ in atTop,(5^8+3:ℕ)+(n.primeCounting:ℝ)/3+
      (n:ℝ)*Real.log n/(1000*(Real.log n)^2)<(nearbyBlockNodes n).card := by
  have hcast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/(20*((5^8+3:ℕ)+1)))).filter_mono hcast
  filter_upwards [hslow,eventually_primeCounting_le_one_add (ε:=1/100) (by norm_num),
    eventually_nearbyBlockNodes_card_lower,eventually_ge_atTop (2:ℕ)] with n hslow hπ hnodes hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  change ‖Real.log (n:ℝ)‖≤(1/(20*((5^8+3:ℕ)+1)):ℝ)*‖(n:ℝ)^(1:ℝ)‖ at hslow
  rw [Real.rpow_one,Real.norm_of_nonneg hu.le,Real.norm_of_nonneg hn0.le] at hslow
  have hK : ((5^8+3:ℕ):ℝ)<(n:ℝ)/(20*Real.log n) := by
    apply (lt_div_iff₀ (by positivity : 0<20*Real.log (n:ℝ))).mpr
    norm_num at hslow ⊢
    linarith
  have hπ' := div_le_div_of_nonneg_right hπ (by norm_num : (0:ℝ)≤3)
  have hratio : (n:ℝ)*Real.log n/(1000*(Real.log n)^2)=(n:ℝ)/(1000*Real.log n) := by
    field_simp
  rw [hratio]
  calc
    ((5^8+3:ℕ):ℝ)+(n.primeCounting:ℝ)/3+(n:ℝ)/(1000*Real.log n)
        < (n:ℝ)/(20*Real.log n)+((1+1/100:ℝ)*(n:ℝ)/Real.log n)/3+
          (n:ℝ)/(1000*Real.log n) := by linarith
    _ = (1163/3000:ℝ)*((n:ℝ)/Real.log n) := by ring
    _ < (2/5:ℝ)*((n:ℝ)/Real.log n) :=
      mul_lt_mul_of_pos_right (by norm_num) (div_pos hn0 hu)
    _ = (2:ℝ)*(n:ℝ)/(5*Real.log n) := by ring
    _ ≤ _ := hnodes

/-- Removing the three forbidden labels costs only a fixed amount in
an eventually growing prime budget. -/
theorem eventually_alternatingNearby_budget :
    ∀ᶠ n:ℕ in atTop, (5^8:ℕ)+(n.primeCounting:ℝ)/3+
      (n:ℝ)*Real.log n/(1000*(Real.log n)^2)<(alternatingNearbyNodes n).card := by
  filter_upwards [eventually_nearbyPowerWitness_budget_with_three] with n hn
  have hcard : ((nearbyBlockNodes n).card:ℝ)≤(alternatingNearbyNodes n).card+3 := by
    exact_mod_cast alternatingNearbyNodes_card_loss n
  push_cast at hn
  linarith

/-- Absence of alternating containment supplies the same independent
arithmetic data as the block argument, without assuming a block exists. -/
theorem exists_nearbyPowerWitness_of_not_containsAlternating :
    ∃ N:ℕ,∀ n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Irreducible (H n (s:ℚ))→¬ContainsAlternating (H n (s:ℚ))→
      Nonempty (NearbyBlockWitness n s) := by
  have hcast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 3
  have hall : ∀ᶠ n:ℕ in atTop,∀ s:ℕ,0<s→(Real.log n)^6≤Real.log s→
      Irreducible (H n (s:ℚ))→¬ContainsAlternating (H n (s:ℚ))→
      Nonempty (NearbyBlockWitness n s) := by
    filter_upwards [eventually_alternatingNearby_budget,hlog,eventually_ge_atTop (2:ℕ)]
      with n hb hu hn
    intro s hs hheight hf hnot
    exact nearbyPowerWitness_of_budget (alternatingNearbyNodes n)
      sdiff_subset (fun j hj p hp hnp hnode=>
        prime_dvd_alternatingNearby_node_of_not_containsAlternating hf hnot hs hj hp hnp hnode)
      (by omega) (twice_degree_sq_lt_of_log_six (by omega) hs hu hheight) hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨N,fun n s hn hs hheight hf hnot=>hN n hn s hs hheight hf hnot⟩

end Laguerre
