import Laguerre.PairBlockExclusion

/-!
# Odd inertia widths in the quartic parameter range

A short progression of odd triple widths supplies a large prime whose
node valuation is not a multiple of three. Below the quartic boundary
that valuation is one or two. It is therefore coprime to the odd packet
width. The theorem is purely arithmetic and has no Galois-group premise.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter Real Asymptotics
open scoped Topology

/-- For every fixed reciprocal proportion there is an odd packet width
of at least three, at most that proportion of the degree, whose rough
prime valuation is one or two. All thresholds are parameter-independent. -/
theorem eventually_exists_quartic_odd_node (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (n:ℝ)^3/(10*Real.log n) < s → s+n ≤ n^4 →
      ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
        3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
        ((s+j).factorization p=1 ∨ (s+j).factorization p=2) ∧
        Nat.Coprime (n-j) ((s+j).factorization p) := by
  let m := 6*c
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨K,hK⟩ := exists_rough_prime_non_cube_bounded_steps 6 (m+1) (by omega)
  filter_upwards [eventually_cubic_over_log_ge_six_rpow,
    eventually_ge_atTop (m*(max K m+1))] with n hgrowth hn
  let k := n/m
  have hbig : max K m+1 ≤ k := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    simpa only [Nat.mul_comm] using hn
  have hk : 0 < k := by omega
  have hkK : K ≤ k := by have := le_max_left K m; omega
  have hmk : m ≤ k := by have := le_max_right K m; omega
  have hmkn : m*k ≤ n := Nat.mul_div_le n m
  have hnC : n ≤ (m+1)*k := by
    have hrem := Nat.mod_lt n hm
    have hsplit := Nat.mod_add_div n m
    change n%m+m*k=n at hsplit
    nlinarith only [hrem,hsplit,hmk]
  have hc1 : 1 ≤ c := hc
  have h6kn : 6*k ≤ n := by
    dsimp [m] at hmkn
    nlinarith only [hmkn,hc1,Nat.zero_le k]
  have hn6 : 6 ≤ n := by omega
  intro s hs hslarge hquartic
  let A := s+(n+3-6*k)
  have hA : 0 < A := by dsimp [A]; omega
  have hsA : s < A := by dsimp [A]; omega
  let g := A.gcd 6
  let d := 6/g
  let A' := A/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right A (by decide)
  have hg6 : g ≤ 6 := Nat.gcd_le_right A (by decide)
  have hgA : g ∣ A := Nat.gcd_dvd_left A 6
  have hgdiv6 : g ∣ 6 := Nat.gcd_dvd_right A 6
  have hd : 0 < d := Nat.div_pos hg6 hg
  have hd6 : d ≤ 6 := Nat.div_le_self 6 g
  have hA' : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA hgA) hg
  have hAd : A'.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hgA' : g*A'=A := Nat.mul_div_cancel' hgA
  have hgd : g*d=6 := Nat.mul_div_cancel' hgdiv6
  have hAscale : (k:ℝ)^(5/2:ℝ) ≤ A' := by
    have h6A : s < 6*A' := by
      have hh := Nat.mul_le_mul_right A' hg6
      rw [hgA'] at hh
      omega
    have h6A' : (s:ℝ) < 6*(A':ℝ) := by exact_mod_cast h6A
    have hkN : (k:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) k) hkN
      (by norm_num : (0:ℝ) ≤ 5/2)
    linarith
  obtain ⟨r,hrk,p,hp,hpC,hpnode,hpbad⟩ := hK k hkK d
    (Finset.mem_Icc.mpr ⟨hd,hd6⟩) A' hAscale hAd
  have hnp : n < p := hnC.trans_lt hpC
  let t := k-1-r
  let N := 3*(1+2*t)
  have ht : t < k := by dsimp [t]; omega
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  have hNbound : N ≤ 6*k := by dsimp [N]; omega
  have hNn : N ≤ n := hNbound.trans h6kn
  have hj : n-N < n := by omega
  have hwidth : n-(n-N)=N := Nat.sub_sub_self hNn
  have hodd : Odd N := by
    refine ⟨3*t+1,?_⟩
    dsimp [N]
    ring
  have hnodeeq : s+(n-N)=g*(A'+d*r) := by
    calc
      _ = A+6*r := by dsimp [A,N,t]; omega
      _ = g*A'+(g*d)*r := by rw [hgA',hgd]
      _ = _ := by ring
  have hnode : p ∣ s+(n-N) := by
    rw [hnodeeq]
    exact dvd_mul_of_dvd_right hpnode g
  have hval : (s+(n-N)).factorization p=(A'+d*r).factorization p := by
    rw [hnodeeq,Nat.factorization_mul hg.ne' (by omega : A'+d*r ≠ 0),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_lt
        (hg6.trans_lt (by omega : 6 < p)),zero_add]
  have hbad : ¬3 ∣ (s+(n-N)).factorization p := by rwa [hval]
  have hnodepos : 0 < s+(n-N) := by omega
  have hexppos := hp.factorization_pos_of_dvd hnodepos.ne' hnode
  have hnodeupper : s+(n-N) < p^4 :=
    (show s+(n-N) ≤ s+n by omega).trans_lt
      (hquartic.trans_lt (Nat.pow_lt_pow_left hnp (by decide : (4:ℕ) ≠ 0)))
  have hexplt : (s+(n-N)).factorization p < 4 :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      ((Nat.ordProj_le p hnodepos.ne').trans_lt hnodeupper)
  have hexp3 : (s+(n-N)).factorization p ≠ 3 := by
    intro he
    apply hbad
    rw [he]
  have hexp : (s+(n-N)).factorization p=1 ∨ (s+(n-N)).factorization p=2 := by
    omega
  refine ⟨p,n-N,hp,hnp,hj,hnode,?_,?_,?_,hexp,?_⟩
  · rwa [hwidth]
  · rwa [hwidth]
  · rw [hwidth]
    calc
      c*N ≤ c*(6*k) := Nat.mul_le_mul_left c hNbound
      _ = m*k := by dsimp [m]; ring
      _ ≤ n := hmkn
  · rw [hwidth]
    rcases hexp with he | he
    · simp [he]
    · rw [he]
      exact Nat.coprime_two_right.mpr hodd

/-- Existential-threshold form of the odd-node theorem. -/
theorem exists_quartic_odd_node (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n:ℝ)^3/(10*Real.log n) < s → s+n ≤ n^4 →
      ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
        3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
        ((s+j).factorization p=1 ∨ (s+j).factorization p=2) ∧
        Nat.Coprime (n-j) ((s+j).factorization p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exists_quartic_odd_node c hc)
  exact ⟨N,fun n s hn hs hlarge hsmall=>hN n hn s hs hlarge hsmall⟩

end Laguerre
