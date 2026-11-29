import Laguerre.RationalDensityEnergy
import Mathlib.Data.Finset.Max

/-!
# Weighted Farey exclusion for factor packets

The reciprocal denominators of reduced fractions in an interval of length
`2η`, with denominators at most `A`, sum to at most `1/2 + 2ηA` when the
interval lies in `(0,1)`. Consecutive fractions pay for their reciprocal
weights through the determinant gap. Deleting all corresponding multiples
therefore leaves many widths even for a gap of order `1/A`.
-/

noncomputable section
namespace Laguerre
open Finset Real

private theorem ordered_weight_sum_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v w : ι → ℝ) {A lo hi W : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hlohi : lo ≤ hi)
    (hrange : ∀ i ∈ S, lo ≤ v i ∧ v i ≤ hi)
    (hweight : ∀ i ∈ S, w i ≤ W)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ v j →
      w i ≤ A * (v j - v i)) :
    ∑ i ∈ S, w i ≤ A * (hi-lo) + W := by
  have haux : ∀ T : Finset ι, T ⊆ S → T.Nonempty →
      ∃ j ∈ T, ∑ i ∈ T, w i ≤ A * (v j-lo) + w j := by
    intro T
    induction T using Finset.induction_on_max_value v with
    | empty => simp
    | insert j T hj hmax ih =>
      intro hsub hne
      have hjS : j ∈ S := hsub (mem_insert_self _ _)
      have hTS : T ⊆ S := fun i hi => hsub (mem_insert_of_mem hi)
      refine ⟨j,mem_insert_self _ _,?_⟩
      rw [sum_insert hj]
      rcases T.eq_empty_or_nonempty with rfl | hT
      · simp only [sum_empty,add_zero]
        have hh := mul_nonneg hA (sub_nonneg.mpr (hrange j hjS).1)
        linarith
      · obtain ⟨i,hi,hbound⟩ := ih hTS hT
        have hneij : i ≠ j := by intro h; subst i; exact hj hi
        have hg := hgap i (hTS hi) j hjS hneij (hmax i hi)
        nlinarith
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using add_nonneg (mul_nonneg hA (sub_nonneg.mpr hlohi)) hW
  · obtain ⟨j,hj,hbound⟩ := haux S (Subset.refl _) hS
    have hu := mul_le_mul_of_nonneg_left (sub_le_sub_right (hrange j hj).2 lo) hA
    linarith [hweight j hj]

private theorem reduced_fraction_pair_injective {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hab : a.Coprime b) (hcd : c.Coprime d)
    (h : (a:ℝ)/b = (c:ℝ)/d) : (a,b) = (c,d) := by
  have hcross : a*d=c*b := by
    exact_mod_cast (div_eq_div_iff
      (by exact_mod_cast hb.ne') (by exact_mod_cast hd.ne')).mp h
  have hbd : b ∣ d := hab.symm.dvd_of_dvd_mul_left
    (show b ∣ a*d by rw [hcross]; exact dvd_mul_left _ _)
  have hdb : d ∣ b := hcd.symm.dvd_of_dvd_mul_left
    (show d ∣ c*b by rw [←hcross]; exact dvd_mul_left _ _)
  have heq : b=d := Nat.dvd_antisymm hbd hdb
  subst d
  have hac : a=c := Nat.eq_of_mul_eq_mul_right hb hcross
  simp [hac]

/-- Reciprocal-denominator mass in a short interval. Reduction and the
denominator floor of two are the only endpoint conditions needed here. -/
theorem weighted_farey_reciprocal_sum (S : Finset (ℕ × ℕ)) {A x η : ℝ}
    (hA : 0 < A) (hη : 0 ≤ η)
    (hS : ∀ q ∈ S, 2 ≤ q.2 ∧ (q.2:ℝ) ≤ A ∧ q.1.Coprime q.2 ∧
      |(q.1:ℝ)/q.2-x| < η) :
    ∑ q ∈ S, 1/(q.2:ℝ) ≤ 1/2 + 2*A*η := by
  have hbound := ordered_weight_sum_bound S (fun q => (q.1:ℝ)/q.2)
    (fun q => 1/(q.2:ℝ)) (lo:=x-η) (hi:=x+η) (W:=1/2) hA.le
    (by norm_num) (by linarith) ?_ ?_ ?_
  · nlinarith
  · intro q hq
    have hh := abs_lt.mp (hS q hq).2.2.2
    constructor <;> linarith
  · intro q hq
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    exact_mod_cast (hS q hq).1
  · intro q hq t ht hne horder
    obtain ⟨hq2,hqA,hqcop,hqclose⟩ := hS q hq
    obtain ⟨ht2,htA,htcop,htclose⟩ := hS t ht
    have hqpos : 0<q.2 := by omega
    have htpos : 0<t.2 := by omega
    have hqpos' : (0:ℝ)<q.2 := by exact_mod_cast hqpos
    have htpos' : (0:ℝ)<t.2 := by exact_mod_cast htpos
    have hneq : (q.1:ℝ)/q.2 ≠ (t.1:ℝ)/t.2 := by
      intro heq
      exact hne (reduced_fraction_pair_injective hqpos htpos hqcop htcop heq)
    have hsep := fraction_separation_product hqpos htpos hneq
    rw [abs_of_nonpos (sub_nonpos.mpr horder)] at hsep
    have hmul := mul_le_mul_of_nonneg_left hsep htpos'.le
    have heq : (t.2:ℝ) * (1/((q.2:ℝ)*t.2)) = 1/(q.2:ℝ) := by
      field_simp
    rw [heq] at hmul
    have hmono := mul_le_mul_of_nonneg_right htA (sub_nonneg.mpr horder)
    nlinarith

/-- Many packet widths avoid every reduced fraction close to `x` at the
stronger radius `min (x/2) (1/(64A))`. -/
theorem exists_weighted_farey_nodes (n : ℕ) {A x : ℝ} (hA : 0 < A)
    (hx : 0 < x) (hxhalf : x ≤ 1/2) :
    let η := min (x/2) (1/(64*A))
    ∃ I : Finset ℕ, I ⊆ range n ∧
      7*(n:ℝ)/16-2 < I.card ∧
      ∀ j ∈ I, (n:ℝ)/32 ≤ (n-j:ℕ) ∧
        ∀ k e : ℕ, 0<e → (e:ℝ)≤A → n-j∣k*e →
          η ≤ |(k:ℝ)/(n-j:ℕ)-x| := by
  let η := min (x/2) (1/(64*A))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηx : η ≤ x/2 := min_le_left _ _
  have hηA : η ≤ 1/(64*A) := min_le_right _ _
  let S := ((range (⌊A⌋₊+1)).product (range (⌊A⌋₊+1))).filter
    (fun q : ℕ×ℕ => 0<q.2 ∧ q.1.Coprime q.2 ∧ |(q.1:ℝ)/q.2-x|<η)
  have hS (q : ℕ×ℕ) (hq : q ∈ S) :
      2≤q.2 ∧ (q.2:ℝ)≤A ∧ q.1.Coprime q.2 ∧ |(q.1:ℝ)/q.2-x|<η := by
    obtain ⟨hmem,hpos,hcop,hclose⟩ := mem_filter.mp hq
    have hqfloor : q.2≤⌊A⌋₊ := by
      have := mem_range.mp (mem_product.mp hmem).2
      omega
    have hqA : (q.2:ℝ)≤A :=
      (show (q.2:ℝ)≤(⌊A⌋₊:ℕ) by exact_mod_cast hqfloor).trans (Nat.floor_le hA.le)
    refine ⟨?_,hqA,hcop,hclose⟩
    by_contra! h
    have hq1 : q.2=1 := by omega
    rw [hq1,Nat.cast_one,div_one] at hclose
    have hh := abs_lt.mp hclose
    have hpos' : (0:ℝ)<q.1 := by linarith
    have hlt : (q.1:ℝ)<1 := by linarith
    have : 0<q.1 ∧ q.1<1 := by exact_mod_cast And.intro hpos' hlt
    omega
  have hsum := weighted_farey_reciprocal_sum S hA hη.le hS
  have hsmall : ∑ q ∈ S, 1/(q.2:ℝ) ≤ 17/32 := by
    have hm := (le_div_iff₀ (show 0<64*A by positivity)).mp hηA
    nlinarith
  let B := S.biUnion (fun q => (Ioc 0 n).filter (q.2 ∣ ·))
  have hB : (B.card:ℝ) ≤ 17*(n:ℝ)/32 := by
    have hcard : B.card ≤ ∑ q ∈ S, n/q.2 := by
      simpa only [B,Nat.Ioc_filter_dvd_card_eq_div] using
        (card_biUnion_le (s:=S) (t:=fun q : ℕ×ℕ => (Ioc 0 n).filter (q.2∣·)))
    have hcast : (B.card:ℝ) ≤ ∑ q ∈ S, ((n/q.2:ℕ):ℝ) := by exact_mod_cast hcard
    have hpoint : ∀ q ∈ S, ((n/q.2:ℕ):ℝ) ≤ (n:ℝ)*(1/(q.2:ℝ)) := by
      intro q hq
      have hqpos : (0:ℝ)<q.2 := by exact_mod_cast (show 0<q.2 from by have := (hS q hq).1; omega)
      rw [←div_eq_mul_one_div]
      apply (le_div_iff₀ hqpos).mpr
      exact_mod_cast Nat.div_mul_le_self n q.2
    have hs := (sum_le_sum hpoint)
    rw [←mul_sum] at hs
    have hm := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n)
    nlinarith
  let K := Ioc (n/32) n \ B
  have hK (w : ℕ) (hw : w∈K) : 0<w ∧ w≤n ∧ n<32*w ∧ w∉B := by
    obtain ⟨hw,hnot⟩ := mem_sdiff.mp hw
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hw
    exact ⟨by omega,hhi,by omega,hnot⟩
  have hKcard : 7*(n:ℝ)/16 ≤ K.card := by
    have hc := card_sdiff_add_card (Ioc (n/32) n) B
    have hc' : (n-n/32:ℕ) ≤ K.card+B.card := by
      have hh := card_le_card (subset_union_left (s₁:=Ioc (n/32) n) (s₂:=B))
      rw [←hc] at hh
      simpa only [Nat.card_Ioc,K] using hh
    have hcR : ((n-n/32:ℕ):ℝ) ≤ K.card+B.card := by exact_mod_cast hc'
    have hsub : n-n/32+n/32=n := Nat.sub_add_cancel (Nat.div_le_self _ _)
    have hsubR : ((n-n/32:ℕ):ℝ)+(n/32:ℕ)=n := by exact_mod_cast hsub
    have hdivR : (32:ℝ)*(n/32:ℕ)≤n := by
      exact_mod_cast (show 32*(n/32)≤n by omega)
    nlinarith
  let I := K.image (fun w => n-w)
  have hIcard : I.card=K.card := by
    apply card_image_iff.mpr
    intro w hw z hz h
    have hw' := hK w hw
    have hz' := hK z hz
    dsimp only at h
    omega
  refine ⟨I,?_,?_,?_⟩
  · intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (by have := hK w hw; omega)
  · rw [hIcard]
    linarith
  · intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    obtain ⟨hwpos,hwn,hwn32,hwB⟩ := hK w hw
    rw [Nat.sub_sub_self hwn]
    refine ⟨?_,?_⟩
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<32)).mpr
      have hh : (n:ℝ)<32*w := by exact_mod_cast hwn32
      linarith
    · intro k e he heA hwe
      obtain ⟨a,b,hb,hcop,hbe,heq⟩ := reduced_packet_occupation hwpos he hwe
      have hbA : (b:ℝ)≤A := (by exact_mod_cast hbe : (b:ℝ)≤e).trans heA
      by_contra! hclose
      have hclose' : |(a:ℝ)/b-x|<η := by rwa [←heq]
      have hab : a<b := by
        have hh := (abs_lt.mp hclose').2
        have hb' : (0:ℝ)<b := by exact_mod_cast hb
        have hlt : (a:ℝ)/b<1 := by linarith
        have := (div_lt_one hb').mp hlt
        exact_mod_cast this
      have hmem : (a,b)∈S := by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,hb,hcop,hclose'⟩
        · exact Nat.lt_succ_of_le (hab.le.trans (Nat.le_floor hbA))
        · exact Nat.lt_succ_of_le (Nat.le_floor hbA)
      have hcross : a*w=k*b := by
        exact_mod_cast (div_eq_div_iff
          (by exact_mod_cast hb.ne') (by exact_mod_cast hwpos.ne')).mp heq.symm
      have hbw : b∣w := hcop.symm.dvd_of_dvd_mul_left
        (show b∣a*w by rw [hcross]; exact dvd_mul_left _ _)
      exact hwB (mem_biUnion.mpr ⟨(a,b),hmem,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hwpos,hwn⟩,hbw⟩⟩)

/-- Unconditional node selection, maximal-valuation deletion, and rough-part
mass in the Farey argument. The remaining analytic input is the relation
between packet occupations and the global energy of the factor. -/
theorem exists_weighted_farey_rough_nodes {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {x : ℝ} (hx : 0 < x) (hxhalf : x ≤ 1/2) :
    let A := Real.log ((s : ℝ)+n) / Real.log n
    let η := min (x/2) (1/(64*A))
    ∃ J : Finset ℕ, J ⊆ range n ∧
      (n : ℝ)/50*Real.log s < ∑ j ∈ J, roughNodeLog n (s+j) ∧
      ∀ j ∈ J, (n : ℝ)/32 ≤ (n-j : ℕ) ∧
        ∀ k e : ℕ, 0 < e → (e : ℝ) ≤ A → n-j ∣ k*e →
          η ≤ |(k : ℝ)/(n-j : ℕ)-x| := by
  let A := Real.log ((s : ℝ)+n) / Real.log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := (Real.log_pos_iff hn'.le).mp (by linarith)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hA : 0 < A := div_pos (Real.log_pos (by linarith)) (by linarith)
  obtain ⟨I,hI,hcard,hgap⟩ := exists_weighted_farey_nodes n hA hx hxhalf
  obtain ⟨J,hJI,hdel,hdiv⟩ := exists_smooth_node_deletion I n.primesLE hI
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hprime := prime_count_lt_hundredth hn hu
  have hnlarge : (400 : ℝ) ≤ n := by
    have hlog := Real.log_le_sub_one_of_pos hn'
    linarith
  have hcardJ : (21/50 : ℝ)*n < J.card := by
    have hdel' : (I.card : ℝ) ≤ J.card + n.primesLE.card := by exact_mod_cast hdel
    linarith
  refine ⟨J,hJI.trans hI,rough_node_log_mass hn hs hu hbig J hcardJ hdiv,?_⟩
  intro j hj
  exact hgap j (hJI hj)

/-- The analytic lower bound at the end of the Farey argument follows
from the proved width selection and logarithmic mass. The occupation
divisibility is the precise remaining local arithmetic input. -/
theorem weighted_farey_packet_energy_lower {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {x : ℝ} (hx : 0 < x) (hxhalf : x ≤ 1/2) (k : ℕ → ℕ → ℕ)
    (hocc : ∀ j < n, ∀ p ∈ (s+j).primeFactors, n < p →
      n-j ∣ k j p * (s+j).factorization p) :
    let A := Real.log ((s : ℝ)+n) / Real.log n
    let η := min (x/2) (1/(64*A))
    (n : ℝ)^2 * η^2 / 1600 * Real.log s < packetEnergySum n s x k := by
  let A := Real.log ((s : ℝ)+n) / Real.log n
  let η := min (x/2) (1/(64*A))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : 1 < n := by
    have hlog := Real.log_pos_iff hn'.le
    exact_mod_cast hlog.mp (show 0 < Real.log (n : ℝ) by linarith)
  have hA : 0 < A := div_pos (Real.log_pos (by
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
    linarith)) (by linarith)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨J,hJ,hmass,hgap⟩ := exists_weighted_farey_rough_nodes hn hs hu hbig hx hxhalf
  let t := fun j p : ℕ => (n-j : ℕ) * ((k j p : ℝ)/(n-j : ℕ)-x)^2 *
    ((s+j).factorization p : ℝ) * Real.log p
  have ht (j p : ℕ) (hp : p ∈ (s+j).primeFactors) : 0 ≤ t j p := by
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    dsimp [t]
    positivity
  have hterm (j : ℕ) (hj : j ∈ J) (p : ℕ)
      (hp : p ∈ (s+j).primeFactors.filter (n < ·)) :
      ((n : ℝ)/32*η^2) * (((s+j).factorization p : ℝ)*Real.log p) ≤ t j p := by
    obtain ⟨hpf,hpn⟩ := mem_filter.mp hp
    have hjn := mem_range.mp (hJ hj)
    have he : 0 < (s+j).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpf)
    have heA := large_prime_exponent_lt hn1 hs hjn hpn
    have hg := (hgap j hj).2 (k j p) ((s+j).factorization p) he heA.le
      (hocc j hjn p hpf hpn)
    have hsq : η^2 ≤ ((k j p : ℝ)/(n-j : ℕ)-x)^2 := by
      nlinarith [sq_abs ((k j p : ℝ)/(n-j : ℕ)-x)]
    have hw := (hgap j hj).1
    have hbase := mul_le_mul hw hsq (sq_nonneg η) (by positivity : (0 : ℝ) ≤ (n-j : ℕ))
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).one_le)
    have hmul := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ ((s+j).factorization p : ℝ)*Real.log p by positivity)
    simpa only [t,mul_assoc] using hmul
  have hsum := sum_le_sum (s := J) (fun j hj =>
    sum_le_sum (s := (s+j).primeFactors.filter (n < ·)) (fun p hp => hterm j hj p hp))
  simp only [← mul_sum] at hsum
  change ((n : ℝ)/32*η^2) * (∑ j ∈ J, roughNodeLog n (s+j)) ≤ _ at hsum
  have hall : (∑ j ∈ J, ∑ p ∈ (s+j).primeFactors.filter (n < ·), t j p) ≤
      packetEnergySum n s x k := by
    apply sum_le_sum_of_subset_of_nonneg hJ
    intro j _ _
    exact sum_nonneg (fun p hp => ht j p (mem_filter.mp hp).1)
  have hstrict := mul_lt_mul_of_pos_left hmass
    (show 0 < (n : ℝ)/32*η^2 by positivity)
  have heq : ((n : ℝ)/32*η^2) * ((n : ℝ)/50*Real.log s) =
      (n : ℝ)^2*η^2/1600*Real.log s := by ring
  rw [heq] at hstrict
  exact hstrict.trans_le (hsum.trans hall)

/-- The weighted exclusion strengthens the factor-degree alternative to a
square-root height threshold. Both packet hypotheses are exact and quantitative. -/
theorem weighted_farey_dichotomy_of_packet_bound {n s d : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ)) (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    (hd : 0 < d) (hdhalf : 2*d ≤ n) (k : ℕ → ℕ → ℕ)
    (hocc : ∀ j < n, ∀ p ∈ (s+j).primeFactors, n < p →
      n-j ∣ k j p * (s+j).factorization p)
    (henergy : packetEnergySum n s ((d : ℝ)/n) k <
      3*(n : ℝ)*((d : ℝ)/n)*(1-(d : ℝ)/n)*Real.log s) :
    (d : ℝ) < 19200 ∨ (n : ℝ) < 4915200 *
      (Real.log ((s : ℝ)+n) / Real.log n)^2 := by
  let x := (d : ℝ)/n
  let A := Real.log ((s : ℝ)+n) / Real.log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 < x := div_pos (by exact_mod_cast hd) hn'
  have hxhalf : x ≤ 1/2 := by
    apply (div_le_iff₀ hn').mpr
    have h := (show 2*(d : ℝ) ≤ n by exact_mod_cast hdhalf)
    linarith
  have hA : 0 < A := div_pos (Real.log_pos (by
    have hn1 : (1 : ℝ) < n := (Real.log_pos_iff hn'.le).mp (by linarith)
    linarith)) (by linarith)
  have hlo := weighted_farey_packet_energy_lower hn hs hu hbig hx hxhalf k hocc
  have hls : 0 < Real.log (s : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hbig
    rw [Real.log_rpow hn'] at h
    linarith
  have hcombined := hlo.trans henergy
  have hnumeric : (n : ℝ) * (min (x/2) (1/(64*A)))^2 < 4800*x*(1-x) := by
    have hcancel := (mul_lt_mul_iff_left₀ hls).mp hcombined
    change (n : ℝ)^2 * (min (x/2) (1/(64*A)))^2 / 1600 < 3*n*x*(1-x) at hcancel
    apply (mul_lt_mul_iff_left₀ hn').mp
    nlinarith
  rcases le_total (x/2) (1/(64*A)) with h₁ | h₂
  · rw [min_eq_left h₁] at hnumeric
    left
    have hdreal : (n:ℝ)*x = d := by dsimp [x]; field_simp
    have hbound : (n:ℝ)*x<19200 := by
      apply lt_of_mul_lt_mul_right (a:=x)
      · nlinarith [sq_nonneg x]
      · exact hx.le
    rwa [hdreal] at hbound
  · rw [min_eq_right h₂] at hnumeric
    right
    have hb : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    have hc : (n:ℝ)*(1/(64*A))^2 < 1200 := by nlinarith
    have hmul := (div_lt_iff₀ (show (0:ℝ)<(64*A)^2 by positivity)).mp
      (show (n:ℝ)/(64*A)^2<1200 by simpa only [one_div_pow,mul_one_div] using hc)
    nlinarith

end Laguerre
