import Laguerre.PairBlockExclusion
import Laguerre.PrimitiveSmallSupportLocal

/-!
# Arbitrarily small relative support above the cubic range

Use a short progression of triple-width nodes. The cubic progression
theorem supplies a noncubic large-prime valuation at one node, and actual
inertia supplies a nonidentity root permutation supported on its packet.
No exact cycle decomposition of a tame inertia generator is needed.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter Real Asymptotics Equiv
open scoped Topology

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- For every fixed reciprocal proportion, the actual Galois group has
a nonidentity element moving at most that proportion of the roots,
uniformly above the cubic parameter boundary. -/
theorem eventually_exists_smallSupport (c : ℕ) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0<s →
      (n:ℝ)^3/(10*Real.log n)<s →
      Irreducible (H n (s:ℚ)) →
      ∃ σ : (H n (s:ℚ)).Gal, σ≠1 ∧
        c*(MulAction.toPerm σ : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n := by
  let m := 3*c
  have hm : 0<m := by dsimp [m]; positivity
  obtain ⟨K,hK⟩ := exists_rough_prime_non_cube_bounded_steps 3 (m+1) (by omega)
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
  have hc1 : 1≤c := hc
  have h3kn : 3*k≤n := by dsimp [m] at hmkn; nlinarith only [hmkn,hc1,Nat.zero_le k]
  have hn3 : 3≤n := by omega
  intro s hs hslarge hf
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
  obtain ⟨j,hjk,p,hp,hpC,hpnode,hpbad⟩ := hK k hkK d
    (Finset.mem_Icc.mpr ⟨hd,hd3⟩) A' hAscale hAd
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
  obtain ⟨σ,hσ,hsupp⟩ := exists_nonidentity_smallSupport_of_node hf hp hnp hs hjnode
    hpnode' (by decide : Nat.Prime 3) hthree hbad
  refine ⟨σ,hσ,?_⟩
  rw [hwidth] at hsupp
  calc
    c*(MulAction.toPerm σ : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card ≤ c*(3*k) :=
      Nat.mul_le_mul_left c (hsupp.trans hNbound)
    _ = m*k := by dsimp [m]; ring
    _ ≤ n := hmkn

/-- Existential-threshold form of the small-support theorem. -/
theorem exists_smallSupport (c : ℕ) (hc : 0<c) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n:ℝ)^3/(10*Real.log n)<s →
      Irreducible (H n (s:ℚ)) →
      ∃ σ : (H n (s:ℚ)).Gal, σ≠1 ∧
        c*(MulAction.toPerm σ : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exists_smallSupport c hc)
  exact ⟨N,fun n s hn hs hlarge hf=>hN n hn s hs hlarge hf⟩

end Laguerre
