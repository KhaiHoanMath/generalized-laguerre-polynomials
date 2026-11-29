import Laguerre.EffectiveSmallSupport
import Laguerre.PolynomialOddNodes

/-! A natural cutoff for coprime odd inertia widths in fixed polynomial
parameter ranges. The progression supply is completely unconditional. -/

namespace Laguerre.EffectiveCutoff
open Polynomial Finset Real

/-- Fixed factorial-step allocation cutoff. -/
def polynomialOddNodeCutoff (a c : ℕ) : ℕ :=
  let δ := 6*a.factorial
  let m := δ*c
  max (3^481) (m*(max (roughCubeCutoff δ (m+1)) m+1))

/-- Explicit coprime odd packets with arbitrarily small fixed relative
width, uniformly over the entire stated polynomial range. -/
theorem polynomial_odd_node_explicit {a c n s : ℕ} (ha : 0<a) (hc : 0<c)
    (hN : polynomialOddNodeCutoff a c≤n) (hs : 0<s)
    (hslarge : (n : ℝ)^3/(10*Real.log n)<s) (hupper : s+n≤n^a) :
    ∃ p j : ℕ, p.Prime ∧ n<p ∧ j<n ∧ p∣s+j ∧
      3≤n-j ∧ Odd (n-j) ∧ c*(n-j)≤n ∧
      0<(s+j).factorization p ∧ (s+j).factorization p<a ∧
      Nat.Coprime (n-j) ((s+j).factorization p) := by
  let δ := 6*a.factorial
  let m := δ*c
  let K := roughCubeCutoff δ (m+1)
  have hδ6 : 6≤δ := by
    have hfac : 1≤a.factorial := Nat.factorial_pos a
    dsimp [δ]
    omega
  have hδ : 0<δ := by omega
  have hm : 0<m := by dsimp [m]; positivity
  have hgrowth := cubic_over_log_ge_six_rpow_explicit ((le_max_left _ _).trans hN)
  have hn : m*(max K m+1)≤n := (le_max_right _ _).trans hN
  have hK (k : ℕ) (hk : K≤k) (d : ℕ) (hd : d∈Icc 1 δ) (A : ℕ)
      (hA : (k : ℝ)^(5/2 : ℝ)≤A) (hAd : A.Coprime d) :
      ∃ j<k, ∃ p : ℕ, p.Prime ∧ (m+1)*k<p ∧ p∣A+d*j ∧ ¬3∣(A+d*j).factorization p :=
    rough_prime_non_cube_explicit (by omega) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hk hA hAd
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
  have hδm : δ ≤ m := by dsimp [m]; exact Nat.le_mul_of_pos_right δ hc
  have hδkn : δ*k ≤ n := (Nat.mul_le_mul_right k hδm).trans hmkn
  have hδn : δ ≤ n := (Nat.le_mul_of_pos_right δ hk).trans hδkn
  let L := 3+δ*(k-1)
  have hLbound : L ≤ δ*k := by
    have he : δ*k=δ*(k-1)+δ := by
      calc
        δ*k=δ*((k-1)+1) := by congr 1; omega
        _=δ*(k-1)+δ := by ring
    dsimp [L]
    omega
  have hLn : L ≤ n := hLbound.trans hδkn
  let A := s+(n-L)
  have hA : 0 < A := by dsimp [A]; omega
  have hsA : s ≤ A := by dsimp [A]; omega
  let g := A.gcd δ
  let d := δ/g
  let A' := A/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right A hδ
  have hgδ : g ≤ δ := Nat.gcd_le_right A hδ
  have hgA : g ∣ A := Nat.gcd_dvd_left A δ
  have hgdivδ : g ∣ δ := Nat.gcd_dvd_right A δ
  have hd : 0 < d := Nat.div_pos hgδ hg
  have hdδ : d ≤ δ := Nat.div_le_self δ g
  have hA' : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA hgA) hg
  have hAd : A'.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hgA' : g*A'=A := Nat.mul_div_cancel' hgA
  have hgd : g*d=δ := Nat.mul_div_cancel' hgdivδ
  have hAscale : (k:ℝ)^(5/2:ℝ) ≤ A' := by
    have hδA : s ≤ δ*A' := by
      have hh := Nat.mul_le_mul_right A' hgδ
      rw [hgA'] at hh
      omega
    have hδA' : (s:ℝ) ≤ (δ:ℝ)*(A':ℝ) := by exact_mod_cast hδA
    have hδR : (0:ℝ) < δ := by exact_mod_cast hδ
    have hδ1 : (1:ℝ) ≤ δ := by exact_mod_cast (show 1 ≤ δ by omega)
    have hδpow : (δ:ℝ) ≤ (δ:ℝ)^(5/2:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hδ1 (by norm_num : (1:ℝ) ≤ 5/2)
    have hδkpow : (δ:ℝ)*(k:ℝ)^(5/2:ℝ) ≤ (n:ℝ)^(5/2:ℝ) := by
      calc
        _ ≤ (δ:ℝ)^(5/2:ℝ)*(k:ℝ)^(5/2:ℝ) :=
          mul_le_mul_of_nonneg_right hδpow (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ = ((δ:ℝ)*k)^(5/2:ℝ) :=
          (Real.mul_rpow (Nat.cast_nonneg δ) (Nat.cast_nonneg k)).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hδkn) (by norm_num)
    apply le_of_mul_le_mul_left (a := (δ:ℝ)) _ hδR
    have hnPow := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (5/2:ℝ)
    linarith
  obtain ⟨r,hrk,p,hp,hpC,hpnode,hpbad⟩ := hK k hkK d
    (Finset.mem_Icc.mpr ⟨hd,hdδ⟩) A' hAscale hAd
  have hnp : n < p := hnC.trans_lt hpC
  let t := k-1-r
  let N := 3+δ*t
  have htr : t+r=k-1 := by dsimp [t]; omega
  have ht : t ≤ k-1 := by dsimp [t]; omega
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  have hNL : N ≤ L := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_left δ ht) 3
  have hNbound : N ≤ δ*k := hNL.trans hLbound
  have hNn : N ≤ n := hNL.trans hLn
  have hj : n-N < n := by omega
  have hwidth : n-(n-N)=N := Nat.sub_sub_self hNn
  have hodd : Odd N := by
    refine ⟨1+3*a.factorial*t,?_⟩
    dsimp [N,δ]
    ring
  have hNsum : N+δ*r=L := by
    calc
      _=3+δ*(t+r) := by dsimp [N]; ring
      _=L := by rw [htr]
  have hnodeeq : s+(n-N)=g*(A'+d*r) := by
    calc
      _=A+δ*r := by dsimp [A]; omega
      _=g*A'+(g*d)*r := by rw [hgA',hgd]
      _=_ := by ring
  have hnode : p ∣ s+(n-N) := by
    rw [hnodeeq]
    exact dvd_mul_of_dvd_right hpnode g
  have hval : (s+(n-N)).factorization p=(A'+d*r).factorization p := by
    rw [hnodeeq,Nat.factorization_mul hg.ne' (by omega : A'+d*r ≠ 0),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_lt
        (hgδ.trans_lt (hδn.trans_lt hnp)),zero_add]
  have hbad : ¬3 ∣ (s+(n-N)).factorization p := by rwa [hval]
  have hnodepos : 0 < s+(n-N) := by omega
  have hexppos := hp.factorization_pos_of_dvd hnodepos.ne' hnode
  have hnodeupper : s+(n-N) < p^a :=
    (show s+(n-N) ≤ s+n by omega).trans_lt
      (hupper.trans_lt (Nat.pow_lt_pow_left hnp ha.ne'))
  have hexplt : (s+(n-N)).factorization p < a :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      ((Nat.ordProj_le p hnodepos.ne').trans_lt hnodeupper)
  have heδ : (s+(n-N)).factorization p ∣ δ :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hexppos hexplt.le) 6
  refine ⟨p,n-N,hp,hnp,hj,hnode,?_,?_,?_,hexppos,hexplt,?_⟩
  · rwa [hwidth]
  · rwa [hwidth]
  · rw [hwidth]
    calc
      c*N ≤ c*(δ*k) := Nat.mul_le_mul_left c hNbound
      _=m*k := by dsimp [m]; ring
      _≤n := hmkn
  · rw [hwidth]
    change Nat.Coprime (3+δ*t) ((s+(n-N)).factorization p)
    rw [Nat.add_coprime_iff_left (dvd_mul_of_dvd_left heδ t)]
    exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hbad

end Laguerre.EffectiveCutoff
