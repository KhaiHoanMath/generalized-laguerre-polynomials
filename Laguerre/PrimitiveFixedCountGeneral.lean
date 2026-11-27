import Laguerre.PairBlockExclusion
import Laguerre.PrimitiveInertiaFixed

/-!
# General sparse-set avoidance for inertia common fixed counts

The dense cubic progression theorem produces a Newton packet whose
complementary node label avoids any sufficiently small prescribed set.
The whole inertia subgroup realizes that label as its exact common fixed
count. The argument requires neither a cyclic generator nor a divisor
distribution estimate.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter Real Asymptotics Equiv Finset
open scoped Topology

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- In the high parameter range, a subgroup has a proper common fixed
set containing at least `(q-1)/q` of the roots, with cardinality outside
any set of at most `B*n/q^2` exceptions. The numerical margin
`4000*B≤q` ensures the required density of eligible progression indices. -/
theorem eventually_subgroup_fixed_count_avoids_sparse_set_general (q B : ℕ)
    (hq : 0<q) (hroom : 4000*B≤q) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      (n:ℝ)^3/(10*Real.log n)<s → Irreducible (H n (s:ℚ)) →
      ∀ E : Finset ℕ, q^2*E.card≤B*n →
      ∃ I : Subgroup (H n (s:ℚ)).Gal,
        (q-1)*n≤q*(MulAction.fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard ∧
        (MulAction.fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard<n ∧
        (MulAction.fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard∉E := by
  let m := 3*q
  have hm : 0<m := by dsimp [m]; positivity
  obtain ⟨K,hK⟩ := exists_rough_prime_non_cube_on_dense_set_bounded_steps 3 (m+1) (by omega)
  filter_upwards [eventually_cubic_over_log_ge_six_rpow,
    eventually_ge_atTop (m*(max K m+1))] with n hgrowth hn
  let k := n/m
  have hbig : max K m+1≤k := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    simpa only [Nat.mul_comm] using hn
  have hk : 0<k := by omega
  have hkK : K≤k := by have := le_max_left K m; omega
  have hmk : m≤k := by have := le_max_right K m; omega
  have hmkn : m*k≤n := Nat.mul_div_le n m
  have hnC : n≤(m+1)*k := by
    have hrem := Nat.mod_lt n hm
    have hsplit := Nat.mod_add_div n m
    change n%m+m*k=n at hsplit
    nlinarith only [hrem,hsplit,hmk]
  have hq1 : 1≤q := hq
  have h3kn : 3*k≤n := by dsimp [m] at hmkn; nlinarith only [hmkn,hq1,Nat.zero_le k]
  have hn3 : 3≤n := by omega
  intro s hs hslarge hf E hEcard
  let bad := (range k).filter (fun j=>n-3*(k-j)∈E)
  let good := (range k)\bad
  have hbad : bad⊆range k := filter_subset _ _
  have hgood : good⊆range k := sdiff_subset
  have hinj : Set.InjOn (fun j=>n-3*(k-j)) (bad : Set ℕ) := by
    intro i hi j hj hij
    change n-3*(k-i)=n-3*(k-j) at hij
    have hi' := mem_range.mp (hbad hi)
    have hj' := mem_range.mp (hbad hj)
    omega
  have hbadcard : bad.card≤E.card := by
    rw [←card_image_iff.mpr hinj]
    apply card_le_card
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hj).2
  have htotal : good.card+bad.card=k := by
    simpa only [good,card_range] using card_sdiff_add_card_eq_card hbad
  have hcoefficient : 1000*B*(3*q+1)≤q^2 := by
    have h₁ := Nat.mul_le_mul_right q hroom
    have h₂ := Nat.mul_le_mul_left (1000*B) (show 3*q+1≤4*q by omega)
    nlinarith only [h₁,h₂]
  have hEsmall : 1000*E.card≤k := by
    apply Nat.le_of_mul_le_mul_left (c := q^2) _ (pow_pos hq _)
    calc
      q^2*(1000*E.card) = 1000*(q^2*E.card) := by ring
      _ ≤ 1000*(B*n) := Nat.mul_le_mul_left _ hEcard
      _ ≤ 1000*(B*((m+1)*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left B hnC)
      _ = (1000*B*(3*q+1))*k := by dsimp [m]; ring
      _ ≤ q^2*k := Nat.mul_le_mul_right _ hcoefficient
  have hdense : (999/1000:ℝ)*k≤good.card := by
    have hbsmall := (Nat.mul_le_mul_left 1000 hbadcard).trans hEsmall
    have hgsmall : 999*k≤1000*good.card := by omega
    have hgcast : (999:ℝ)*k≤1000*(good.card:ℝ) := by exact_mod_cast hgsmall
    linarith only [hgcast]
  let A := s+(n-3*k)
  have hA : 0<A := by dsimp [A]; omega
  have hsA : s≤A := by dsimp [A]; omega
  let g := A.gcd 3
  let d := 3/g
  let A' := A/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right A (by decide)
  have hg3 : g≤3 := Nat.gcd_le_right A (by decide)
  have hgA : g∣A := Nat.gcd_dvd_left A 3
  have hgdiv3 : g∣3 := Nat.gcd_dvd_right A 3
  have hd : 0<d := Nat.div_pos hg3 hg
  have hd3 : d≤3 := Nat.div_le_self 3 g
  have hA' : 0<A' := Nat.div_pos (Nat.le_of_dvd hA hgA) hg
  have hAd : A'.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hgA' : g*A'=A := Nat.mul_div_cancel' hgA
  have hgd : g*d=3 := Nat.mul_div_cancel' hgdiv3
  have hAscale : (k:ℝ)^(5/2:ℝ)≤A' := by
    have h3A : s≤3*A' := by
      have hh := Nat.mul_le_mul_right A' hg3
      rw [hgA'] at hh
      omega
    have h3A' : (s:ℝ)≤3*(A':ℝ) := by exact_mod_cast h3A
    have hkN : (k:ℝ)≤n := by exact_mod_cast Nat.div_le_self n m
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) k) hkN (by norm_num : (0:ℝ)≤5/2)
    have hp0 := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (5/2:ℝ)
    linarith
  obtain ⟨j,hjgood,p,hp,hpC,hpnode,hpbad⟩ := hK k hkK d
    (Finset.mem_Icc.mpr ⟨hd,hd3⟩) A' hAscale hAd good hgood hdense
  have hjk := mem_range.mp (hgood hjgood)
  have hnp : n<p := hnC.trans_lt hpC
  let N := 3*(k-j)
  have hNpos : 0<N := by dsimp [N]; omega
  have hNbound : N≤3*k := by dsimp [N]; omega
  have hNn : N≤n := hNbound.trans h3kn
  have hjnode : n-N<n := by omega
  have hwidth : n-(n-N)=N := Nat.sub_sub_self hNn
  have hnodeeq : s+(n-N)=g*(A'+d*j) := by
    calc
      _ = A+3*j := by dsimp [A,N]; omega
      _ = g*A'+(g*d)*j := by rw [hgA',hgd]
      _ = _ := by ring
  have hpnode' : p∣s+(n-N) := by rw [hnodeeq]; exact dvd_mul_of_dvd_right hpnode g
  have hval : (s+(n-N)).factorization p=(A'+d*j).factorization p := by
    rw [hnodeeq,Nat.factorization_mul hg.ne' (by omega : A'+d*j≠0),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt (hg3.trans_lt (by omega : 3<p)),zero_add]
  have hbad : ¬3∣(s+(n-N)).factorization p := by rwa [hval]
  have hthree : 3∣n-(n-N) := by rw [hwidth]; exact dvd_mul_right _ _
  obtain ⟨I,hI⟩ := exists_subgroup_fixedPoints_card_of_node hf hp hnp hs hjnode
    hpnode' (by decide : Nat.Prime 3) hthree hbad
  refine ⟨I,?_,?_,?_⟩
  · rw [hI]
    have hsplit := Nat.sub_add_cancel hNn
    have hscaled := Nat.mul_le_mul_left q hNbound
    have hsplit' := congrArg (fun z:ℕ=>q*z) hsplit
    have hqsplit := congrArg (fun z:ℕ=>z*n) (Nat.sub_add_cancel hq)
    change 3*q*k≤n at hmkn
    nlinarith only [hsplit',hqsplit,hscaled,hmkn]
  · rwa [hI]
  · rw [hI]
    intro hmem
    have hjnot := (mem_sdiff.mp hjgood).2
    apply hjnot
    exact mem_filter.mpr ⟨mem_range.mpr hjk,hmem⟩

/-- Threshold form of the subgroup common-fixed-count obstruction. -/
theorem exists_subgroup_fixed_count_avoids_sparse_set_general (q B : ℕ)
    (hq : 0<q) (hroom : 4000*B≤q) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n:ℝ)^3/(10*Real.log n)<s → Irreducible (H n (s:ℚ)) →
      ∀ E : Finset ℕ, q^2*E.card≤B*n →
      ∃ I : Subgroup (H n (s:ℚ)).Gal,
        (q-1)*n≤q*(MulAction.fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard ∧
        (MulAction.fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard<n ∧
        (MulAction.fixedPoints I ((H n (s:ℚ)).rootSet ℂ)).ncard∉E := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_subgroup_fixed_count_avoids_sparse_set_general q B hq hroom)
  exact ⟨N,fun n s hn hs hlarge hf=>hN n hn s hs hlarge hf⟩

end Laguerre
