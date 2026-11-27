import Laguerre.BlockHeightPrimes
import Laguerre.LogarithmicFormsNodes
import Laguerre.NearbyNodeSelection

/-!
# Actual independent nearby-node data forced by a block partition

Every nontrivial root block forces divisibility of the large-prime
valuations at the widths in `(n/2,n]`. Maximal-valuation allocation
retains nodes with at most two exceptional small primes and a cofactor
of logarithmic height at most `1000 (log n)^2`. The independent-node
lemma then supplies nine multiplicatively independent such integers.

This constructs the actual arithmetic data for the simultaneous
logarithmic-form argument. It does not assert a Loxton lower bound.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial Filter Real Asymptotics
open scoped Classical

/-- Width primes above half the degree. -/
def nearbyBlockPrimes (n : ℕ) : Finset ℕ := n.primesLE\(n/2).primesLE

theorem mem_nearbyBlockPrimes {n P : ℕ} :
    P∈nearbyBlockPrimes n ↔ P.Prime ∧ n<2*P ∧ P≤n := by
  change (P∈n.primesLE \ (n/2).primesLE) ↔ _
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hPn,hP⟩,hnot⟩
    exact ⟨hP,by by_contra! h; exact hnot ⟨by omega,hP⟩,hPn⟩
  · rintro ⟨hP,hlo,hhi⟩
    exact ⟨⟨hhi,hP⟩,fun h=>by omega⟩

/-- The distinct node labels corresponding to the large prime widths. -/
def nearbyBlockNodes (n : ℕ) : Finset ℕ :=
  (nearbyBlockPrimes n).image (fun P=>n-P)

theorem mem_nearbyBlockNodes {n j : ℕ} :
    j∈nearbyBlockNodes n ↔ j<n ∧ (n-j).Prime ∧ n<2*(n-j) := by
  constructor
  · intro hj
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hj
    obtain ⟨hP,hlo,hhi⟩ := mem_nearbyBlockPrimes.mp hP
    rw [Nat.sub_sub_self hhi]
    exact ⟨by have := hP.pos; omega,hP,hlo⟩
  · rintro ⟨hj,hP,hlo⟩
    exact mem_image.mpr ⟨n-j,mem_nearbyBlockPrimes.mpr ⟨hP,hlo,Nat.sub_le _ _⟩,
      Nat.sub_sub_self hj.le⟩

theorem nearbyBlockNodes_subset (n : ℕ) : nearbyBlockNodes n⊆range n :=
  fun _ hj=>mem_range.mpr (mem_nearbyBlockNodes.mp hj).1

theorem nearbyBlockNodes_card (n : ℕ) :
    (nearbyBlockNodes n).card=n.primeCounting-(n/2).primeCounting := by
  rw [nearbyBlockNodes,card_image_iff.mpr]
  · rw [nearbyBlockPrimes,card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    intro p hp
    obtain ⟨hpn,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpn.trans (Nat.div_le_self _ _),hp⟩
  · intro P hP Q hQ he
    have hp := (mem_nearbyBlockPrimes.mp hP).2.2
    have hq := (mem_nearbyBlockPrimes.mp hQ).2.2
    change n-P=n-Q at he
    omega

/-- No prime above the degree has an inadmissible valuation at any of
these nodes if the actual Galois action preserves a root block. -/
theorem RootBlock.prime_dvd_nearby_node_factorization {n s j p : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hs : 0<s) (hj : j∈nearbyBlockNodes n)
    (hp : p.Prime) (hnp : n<p) (hnode : p∣s+j) :
    n-j∣(s+j).factorization p := by
  obtain ⟨hjn,hP,hlo⟩ := mem_nearbyBlockNodes.mp hj
  have hsize : 2*B.size≤n := by
    have h := Nat.mul_le_mul_left B.size (B.count_ge_two hf)
    simpa only [B.size_mul_count hf,natDegree_H,Nat.mul_comm B.size 2] using h
  exact B.prime_dvd_node_factorization_of_short_multiple (ℓ:=1) hf hp hnp hs hjn
    hnode hP (by omega) (by decide) B.size_ge_two (by simp)

/-- The complete finite data needed for eight independent small
logarithmic forms, with two exceptional prime bases per node. -/
structure NearbyBlockWitness (n s : ℕ) where
  node : Fin 9→ℕ
  node_lower : ∀i,s≤node i
  node_upper : ∀i,node i≤s+n
  node_injective : Function.Injective node
  independent : ∀c d:Fin 9→ℕ,(∏i,node i^c i)=(∏i,node i^d i)→c=d
  width : Fin 9→ℕ
  width_prime : ∀i,(width i).Prime
  width_lower : ∀i,n<2*width i
  width_upper : ∀i,width i≤n
  node_width : ∀i,node i=s+(n-width i)
  cofactor : Fin 9→ℕ
  root : Fin 9→ℕ
  cofactor_pos : ∀i,0<cofactor i
  root_pos : ∀i,0<root i
  primes : Fin 9→Finset ℕ
  prime_count : ∀i,(primes i).card≤2
  primes_prime : ∀i p,p∈primes i→p.Prime
  primes_small : ∀i p,p∈primes i→p≤n
  exponent : Fin 9→ℕ→ℕ
  exponent_lt : ∀i p,p∈primes i→exponent i p<width i
  factorization : ∀i,node i=cofactor i*root i^width i*∏p∈primes i,p^exponent i p
  cofactor_height : ∀i,Real.log (cofactor i)≤1000*(Real.log n)^2

/-- A concrete prime budget and separation bound produce the actual
nine-node witness for every root block. -/
theorem RootBlock.nearbyBlockWitness_of_budget {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hn : 1<n) (hs : 2*n^2<s)
    (hbudget : (5^8:ℕ)+(n.primeCounting:ℝ)/3+
      (n:ℝ)*Real.log n/(1000*(Real.log n)^2)<(nearbyBlockNodes n).card) :
    Nonempty (NearbyBlockWitness n s) := by
  let I := nearbyBlockNodes n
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
    (s:=s) I n.primesLE (nearbyBlockNodes_subset n) hIne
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
    (by simpa only [I,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using hbudget)
  let Z := J.image (fun j=>s+j)
  have hZcard : 5^(9-1)<Z.card := by
    have hJ : 5^8<J.card := by exact_mod_cast hJcard
    have hadd : Function.Injective (fun j:ℕ=>s+j) := fun _ _ h=>Nat.add_left_cancel h
    dsimp only [Z]
    rw [card_image_of_injective _ hadd]
    exact hJ
  have hZ (z:ℕ) (hz:z∈Z) : s≤z ∧ z≤s+n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hjn := mem_range.mp (nearbyBlockNodes_subset n (hJI hj))
    omega
  obtain ⟨z,hz,hzinj,hzind⟩ := independent_nearby_nodes (by omega : 0<n) hs Z hZ hZcard
  choose j hj hjz using fun i=>mem_image.mp (hz i)
  have hjI (i:Fin 9) : j i∈nearbyBlockNodes n := hJI (hj i)
  have hjn (i:Fin 9) : j i<n := (mem_nearbyBlockNodes.mp (hjI i)).1
  have hP (i:Fin 9) : (n-j i).Prime := (mem_nearbyBlockNodes.mp (hjI i)).2.1
  have hdiv (i:Fin 9) (p:ℕ) (hp:p.Prime) (hnp:n<p) (hnode:p∣s+j i) :
      K (j i)∣(s+j i).factorization p :=
    B.prime_dvd_nearby_node_factorization hf hs0 (hjI i) hp hnp hnode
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
  have hsplit := powerFreePart_eq_unassigned_mul_assigned r K (hdiv i)
  have heq := eq_powerFreePart_mul_powerRootPart (by omega : 0<s+j i) (n-j i)
  rw [show n-j i=K (j i) from rfl,hsplit] at heq
  rw [←hjz i]
  calc
    s+j i = (d (j i)*∏p∈assignedNodePrimes n.primesLE r (j i),
      p^((s+j i).factorization p%K (j i)))*powerRootPart (s+j i) (K (j i))^K (j i) := heq
    _ = _ := by dsimp only [K]; ring

/-- The actual node set has at least `2n/(5 log n)` elements eventually. -/
theorem eventually_nearbyBlockNodes_card_lower :
    ∀ᶠn:ℕ in atTop,(2:ℝ)*(n:ℝ)/(5*Real.log n)≤(nearbyBlockNodes n).card := by
  have hcast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfull := hcast.eventually (eventually_theta_error_le_mul (ε:=1/1000) (by norm_num))
  have hhalf := (hcast.comp (Nat.tendsto_div_const_atTop (by decide : (2:ℕ)≠0))).eventually
    (eventually_theta_error_le_mul (ε:=1/1000) (by norm_num))
  filter_upwards [hfull,hhalf,eventually_ge_atTop (2:ℕ)] with n hn hm hn2
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hhalf' : ((n/2:ℕ):ℝ)≤(n:ℝ)/2 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (m:=n) (n:=2) (α:=ℝ))
  have hθn : |Chebyshev.theta n-(n:ℝ)|≤(n:ℝ)/1000 := by
    simpa only [mul_one_div,one_div_mul_eq_div] using hn
  have hθm : |Chebyshev.theta (n/2:ℕ)-((n/2:ℕ):ℝ)|≤((n/2:ℕ):ℝ)/1000 := by
    simpa only [Function.comp_apply,mul_one_div,one_div_mul_eq_div] using hm
  have htheta : (2:ℝ)*(n:ℝ)/5≤Chebyshev.theta n-Chebyshev.theta (n/2:ℕ) := by
    have h₁ := (abs_le.mp hθn).1
    have h₂ := (abs_le.mp hθm).2
    linarith
  have hcount := theta_sub_le_primeCounting_sub_mul_log (Nat.div_le_self n 2)
  rw [←nearbyBlockNodes_card] at hcount
  apply (div_le_iff₀ (show 0<5*Real.log (n:ℝ) by positivity)).mpr
  nlinarith

/-- Both allocation budgets leave more than the number of nodes needed
by the strengthened nine-node independence lemma. -/
theorem eventually_nearbyBlockWitness_budget :
    ∀ᶠn:ℕ in atTop,(5^8:ℕ)+(n.primeCounting:ℝ)/3+
      (n:ℝ)*Real.log n/(1000*(Real.log n)^2)<(nearbyBlockNodes n).card := by
  have hcast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/(20*((5^8:ℕ)+1)))).filter_mono hcast
  filter_upwards [hslow,eventually_primeCounting_le_one_add (ε:=1/100) (by norm_num),
    eventually_nearbyBlockNodes_card_lower,eventually_ge_atTop (2:ℕ)] with n hslow hπ hnodes hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hu : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  change ‖Real.log (n:ℝ)‖≤(1/(20*((5^8:ℕ)+1)):ℝ)*‖(n:ℝ)^(1:ℝ)‖ at hslow
  rw [Real.rpow_one,Real.norm_of_nonneg hu.le,Real.norm_of_nonneg hn0.le] at hslow
  have hK : ((5^8:ℕ):ℝ)<(n:ℝ)/(20*Real.log n) := by
    apply (lt_div_iff₀ (by positivity : 0<20*Real.log (n:ℝ))).mpr
    norm_num at hslow ⊢
    linarith
  have hπ' := div_le_div_of_nonneg_right hπ (by norm_num : (0:ℝ)≤3)
  have hratio : (n:ℝ)*Real.log n/(1000*(Real.log n)^2)=(n:ℝ)/(1000*Real.log n) := by
    field_simp
  rw [hratio]
  calc
    ((5^8:ℕ):ℝ)+(n.primeCounting:ℝ)/3+(n:ℝ)/(1000*Real.log n)
        < (n:ℝ)/(20*Real.log n)+((1+1/100:ℝ)*(n:ℝ)/Real.log n)/3+
          (n:ℝ)/(1000*Real.log n) := by linarith
    _ = (1163/3000:ℝ)*((n:ℝ)/Real.log n) := by ring
    _ < (2/5:ℝ)*((n:ℝ)/Real.log n) :=
      mul_lt_mul_of_pos_right (by norm_num) (div_pos hn0 hu)
    _ = (2:ℝ)*(n:ℝ)/(5*Real.log n) := by ring
    _ ≤ _ := hnodes

/-- The lower logarithmic window already separates the nearby integers
far enough for the independent-node construction. -/
theorem twice_degree_sq_lt_of_log_six {n s : ℕ} (hn : 0<n) (hs : 0<s)
    (hu : 3≤Real.log (n:ℝ)) (hheight : (Real.log n)^6≤Real.log s) :
    2*n^2<s := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hs0 : (0:ℝ)<s := by exact_mod_cast hs
  have hpow : (Real.log (n:ℝ))^2≤(Real.log n)^6 :=
    pow_le_pow_right₀ (by linarith : (1:ℝ)≤Real.log n) (by decide : 2≤6)
  have hlogtwo : Real.log (2:ℝ)≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlt : Real.log ((2:ℝ)*(n:ℝ)^2)<Real.log (s:ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [mul_nonneg (by linarith : (0:ℝ)≤Real.log n)
      (by linarith : (0:ℝ)≤Real.log n-3)]
  have hreal := (Real.log_lt_log_iff (by positivity : (0:ℝ)<2*(n:ℝ)^2) hs0).mp hlt
  exact_mod_cast hreal

/-- Uniform actual arithmetic witnesses for every nontrivial root
block throughout the lower logarithmic window. No logarithmic-form
lower bound, height upper bound, or group classification is assumed. -/
theorem exists_nearbyBlockWitness :
    ∃ N:ℕ,∀n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Irreducible (H n (s:ℚ))→∀_B:RootBlock (H n (s:ℚ)),
      Nonempty (NearbyBlockWitness n s) := by
  have hcast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 3
  have hall : ∀ᶠn:ℕ in atTop,∀s:ℕ,0<s→(Real.log n)^6≤Real.log s→
      Irreducible (H n (s:ℚ))→∀B:RootBlock (H n (s:ℚ)),
      Nonempty (NearbyBlockWitness n s) := by
    filter_upwards [eventually_nearbyBlockWitness_budget,hlog,eventually_ge_atTop (2:ℕ)]
      with n hb hu hn
    intro s hs hheight hf B
    exact B.nearbyBlockWitness_of_budget hf (by omega)
      (twice_degree_sq_lt_of_log_six (by omega) hs hu hheight) hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨N,fun n s hn hs hheight hf B=>hN n hn s hs hheight hf B⟩

end Laguerre
