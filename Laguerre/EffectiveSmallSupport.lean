import Laguerre.EffectiveCubeProgressions
import Laguerre.EffectiveCubicGalois
import Laguerre.PrimitivePrimeOrder
import Laguerre.PrimitiveDoubleTransitiveLaguerre
import Laguerre.DoublePrimePacketAlternating

/-! Explicit small-support and elementary Galois cutoffs. The progression
part is unconditional; the cubic window uses only the stated numerical
theta estimate. -/

namespace Laguerre.EffectiveCutoff
open Polynomial Finset Real Equiv MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The elementary comparison required by cubic progression allocations. -/
theorem cubic_over_log_ge_six_rpow_explicit {n : ℕ} (hn : 3^481≤n) :
    6*(n : ℝ)^(5/2 : ℝ)≤(n : ℝ)^3/(10*Real.log n) := by
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hn
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hlog := log_ge_of_three_pow hn
  have hu : 0<Real.log n := by norm_num at hlog; linarith
  have hslow := log_comparison_of_three_pow (K:=60) (m:=1) (d:=2)
    (by decide) (by norm_num : 60*(1+1).factorial*2^(1+1)+1≤481) hn
  have hslow' : 60*Real.log n≤Real.sqrt n := by
    simpa only [Nat.cast_ofNat,pow_one,Real.sqrt_eq_rpow] using hslow.le
  have hm := mul_le_mul_of_nonneg_left hslow' (Real.rpow_nonneg hnr.le (5/2 : ℝ))
  rw [rpow_five_halves_mul_sqrt hnr.le] at hm
  apply (le_div_iff₀ (by positivity : 0<10*Real.log n)).mpr
  nlinarith

/-- A completely explicit cutoff for reciprocal support `1/c` above
the cubic parameter boundary. -/
def smallSupportCutoff (c : ℕ) : ℕ :=
  max (3^481) ((3*c)*(max (roughCubeCutoff 3 (3*c+1)) (3*c)+1))

/-- Unconditional small support above the cubic boundary. -/
theorem smallSupport_above_cubic_explicit {c n s : ℕ} (hc : 0<c)
    (hN : smallSupportCutoff c≤n) (hs : 0<s)
    (hslarge : (n : ℝ)^3/(10*Real.log n)<s) (hf : Irreducible (H n (s : ℚ))) :
    ∃ σ : (H n (s : ℚ)).Gal, σ≠1 ∧
      c*(MulAction.toPerm σ : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card≤n := by
  let m := 3*c
  let K := roughCubeCutoff 3 (m+1)
  have hm : 0<m := by dsimp [m]; positivity
  have hgrowth := cubic_over_log_ge_six_rpow_explicit ((le_max_left _ _).trans hN)
  have hn : m*(max K m+1)≤n := (le_max_right _ _).trans hN
  have hK (k : ℕ) (hk : K≤k) (d : ℕ) (hd : d∈Icc 1 3) (A : ℕ)
      (hA : (k : ℝ)^(5/2 : ℝ)≤A) (hAd : A.Coprime d) :
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ (m+1)*k<p ∧ p∣A+d*j ∧ ¬3∣(A+d*j).factorization p :=
    rough_prime_non_cube_explicit (by omega) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hk hA hAd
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

/-- The all-parameter small-support cutoff. -/
def allSmallSupportCutoff (T c : ℕ) : ℕ :=
  max (smallSupportCutoff c) (max (cubicArithmeticCutoff T) (3*c))

/-- Uniform small support for every positive parameter, conditional only
on the explicit theta estimate used in the cubic range. -/
theorem smallSupport_all_parameters_explicit {T c n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hc : 0<c) (hn : allSmallSupportCutoff T c≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ))) :
    ∃ g : (H n (s : ℚ)).Gal, g≠1 ∧
      c*(MulAction.toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card≤n := by
  have hlarge : smallSupportCutoff c≤n := (le_max_left _ _).trans hn
  have hcubic : cubicArithmeticCutoff T≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hcn : 3*c≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  by_cases hsc : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n)
  · obtain ⟨g,hg,hgs⟩ := exists_galois_three_cycle hf.separable
      (by rw [natDegree_H]; omega) (cubic_containsAlternating_explicit hθ hcubic hs hsc hf)
    exact ⟨g,hg,by rw [hgs]; omega⟩
  · exact smallSupport_above_cubic_explicit hc hlarge hs (lt_of_not_ge hsc) hf

/-- Explicit alternating containment from actual double transitivity. -/
def twoTransitiveAlternatingCutoff (T : ℕ) : ℕ :=
  max (smallSupportCutoff 10) (cubicArithmeticCutoff T)

theorem two_pretransitive_containsAlternating_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : twoTransitiveAlternatingCutoff T≤n)
    (hs : 0<s) (hf : Irreducible (H n (s : ℚ)))
    (htwo : IsMultiplyPretransitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) 2) :
    ContainsAlternating (H n (s : ℚ)) := by
  by_cases hsmall : (s : ℝ)≤(n : ℝ)^3/(10*Real.log n)
  · exact cubic_containsAlternating_explicit hθ ((le_max_right _ _).trans hn) hs hsmall hf
  obtain ⟨g,hgne,hgsupport⟩ := smallSupport_above_cubic_explicit (by decide : 0<10)
    ((le_max_left _ _).trans hn) hs (lt_of_not_ge hsmall) hf
  have hperm : (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ))≠1 := by
    intro h
    apply hgne
    apply Gal.galActionHom_injective (H n (s : ℚ)) ℂ
    rw [map_one]
    exact h
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _),natDegree_H]
  exact Primitive.alternatingGroup_le_range_of_two_pretransitive_small_support
    htwo g hperm (by simpa only [hcard] using hgsupport)

/-- The explicit degree threshold for prime-width or double-prime-width
nodes to force alternating containment in a primitive root action. -/
def oneOrTwoPrimeNodeCutoff (T : ℕ) : ℕ :=
  max (allSmallSupportCutoff T 100) (max (twoTransitiveAlternatingCutoff T) 10)

theorem containsAlternating_of_one_or_two_prime_width_node_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : oneOrTwoPrimeNodeCutoff T≤n) (hs : 0<s)
    (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ))
    (p P ℓ : ℕ) (hp : p.Prime) (hnp : n<p) (hP : P.Prime)
    (hlo : n<3*P) (hhi : 100*P≤49*n) (hℓ : ℓ=1 ∨ ℓ=2)
    (hnode : p∣s+(n-ℓ*P)) (hval : ¬P∣(s+(n-ℓ*P)).factorization p) :
    ContainsAlternating (H n (s : ℚ)) := by
  have hNs : allSmallSupportCutoff T 100≤n := (le_max_left _ _).trans hn
  have hNa : twoTransitiveAlternatingCutoff T≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn10 : 10≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have h2P : 2*P≤n := by omega
  rcases hℓ with rfl | rfl
  · apply containsAlternating_of_primitive_prime_width_node (j:=n-P) hf hprim hp hnp hs
      (by have := hP.pos; omega) (by simpa only [one_mul] using hnode)
      hP (by omega) (by simpa only [one_mul] using hval) (by omega)
  · obtain ⟨u,hu,hus⟩ := smallSupport_all_parameters_explicit hθ (by decide : 0<100) hNs hs hf
    apply two_pretransitive_containsAlternating_explicit hθ hNa hs hf
    apply two_pretransitive_of_double_prime_width_node (j:=n-2*P) hf hprim hp hnp hs
      (by have := hP.pos; omega) hnode hP (by omega) hval u hu le_rfl
    · omega
    · omega

end Laguerre.EffectiveCutoff
