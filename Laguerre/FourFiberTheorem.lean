import Laguerre.FiberCases
import Laguerre.Irreducibility
import Laguerre.SquareFiberSupport

/-! # The four-fiber prime-support bound for rational parameters -/
namespace Laguerre
open Polynomial UniqueFactorizationMonoid

/-- The pair of labels asserted by Theorem 2.15. -/
def SmallFiberPair (n a b : ℕ) : Prop :=
  ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((a+i*b)*(a+j*b)) < b^3*n^6

private theorem fourth_case (a b : ℕ) (hb : 0<b) (hab : Nat.Coprime a b) {f : ℤ[X]}
    (hf : f.Monic) (hd : f ∣ scaledH 4 (a:ℤ) b) (hdeg : f.natDegree=2)
    (hA : scaledCenteredTrace f a = (b:ℤ)*(-2)) : SmallFiberPair 4 a b := by
  have hle := bound_from_fiber_support (i:=0) (j:=3) (by decide) (by decide) (by decide)
    (by decide) hab hf hd (-2) (-2048) hA (by decide) (fun p hp hh => by
      rw [hdeg] at hh
      norm_num [fiberAnnihilator] at hh
      rcases hh with h|h
      · exact h.trans (by decide)
      · simpa using h)
  refine ⟨0,3,by decide,by decide,hle.trans_lt ?_⟩
  norm_num
  exact (by decide : 2048 < 4096).trans_le (Nat.le_mul_of_pos_left _ (pow_pos hb _))

/-- Reduction of the exceptional traces to the two square-degree substitutions. -/
theorem four_fiber_factor_cases {n a b : ℕ} (hn : 3≤n) (ha : 0<a) (hb : 0<b)
    (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (hd0 : 0<f.natDegree) (hhalf : 2*f.natDegree ≤ n)
    (squareFirst : ∀ m : ℕ, 2≤m → n=m^2 → 2*(f.natDegree:ℤ)=(m:ℤ)^2-m →
      scaledCenteredTrace f a=0 → SmallFiberPair n a b)
    (squareSecond : ∀ m : ℕ, 2≤m → n=m^2 → f.natDegree=m →
      scaledCenteredTrace f a=(b:ℤ)*((n:ℤ)-f.natDegree) → SmallFiberPair n a b) :
    SmallFiberPair n a b := by
  let D : ℤ := f.natDegree
  let N : ℤ := n
  let A := scaledCenteredTrace f a
  have hD : 0<D := by dsimp [D]; exact_mod_cast hd0
  have hh : 2*D ≤ N := by dsimp [D,N]; exact_mod_cast hhalf
  have hN : 3≤N := by dsimp [N]; exact_mod_cast hn
  have step (u : ℤ) (i : ℕ) (hi : i≤1) (hz : A=(b:ℤ)*u)
      (hw : 0≤u+2*D) (hw' : u+2*D≤2*N)
      (hdiv : fiberAnnihilator N (u+(i:ℤ)*D) i ∣ fiberAnnihilator N (u+2*D) 2)
      (hne : fiberAnnihilator N (u+2*D) 2 ≠ 0) : SmallFiberPair n a b := by
    exact ⟨i,2,by omega,by decide,quadratic_pair_bound (by omega) hb hi hab hf hd u hz hw hw' hdiv hne⟩
  by_cases h₁ : A=(b:ℤ)*(-D)
  · by_cases he : (D-N)^2 = N
    · have hh' : N-D ≤ 2 := by
        by_contra! hg
        nlinarith [mul_nonneg (show 0≤N-D-3 by omega) (show 0≤N-D by omega)]
      have hd' : D=2 := by
        have ht : N-D=2 := by omega
        nlinarith
      have hN4 : N=4 := by omega
      have hn' : n=4 := by dsimp [N] at hN4; exact_mod_cast hN4
      have hd'' : f.natDegree=2 := by dsimp [D] at hd'; exact_mod_cast hd'
      subst n
      exact fourth_case a b hb hab hf hd hd'' (by simpa [hd'] using h₁)
    · apply step (-D) 0 (by decide) h₁ (by omega) (by omega)
      · convert (exceptional_trace_rows N D).1 using 1 <;> congr 1 <;> ring
      · have hne : D*(D-2*N)*((D-N)^2-N) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hD.ne' (by omega)) (sub_ne_zero.mpr he)
        convert hne using 1; dsimp [fiberAnnihilator]; ring
  by_cases h₂ : A=0
  · by_cases he : (2*D-N)^2=N
    · let m := n-2*f.natDegree
      have hm : (m:ℤ)=N-2*D := by simp [m,N,D,Nat.cast_sub hhalf]
      have hns : n=m^2 := by
        apply Int.natCast_inj.mp
        push_cast
        change N=_
        rw [hm]; nlinarith
      have hm2 : 2≤m := by
        by_contra! hl
        have : m=0 ∨ m=1 := by omega
        rcases this with h|h <;> simp [h] at hns <;> omega
      exact squareFirst m hm2 hns (by change 2*D=_; rw [hm]; nlinarith) h₂
    · apply step 0 1 (by decide) (by simpa using h₂) (by omega) (by omega)
      · simpa using (exceptional_trace_rows N D).2.1
      · have hx : 2*D*(2*D-2*N)*((2*D-N)^2-N) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by omega) (by omega)) (sub_ne_zero.mpr he)
        simpa [fiberAnnihilator] using hx
  by_cases h₃ : A=(b:ℤ)*(N-D)
  · by_cases he : D^2=N
    · have hn' : n=f.natDegree^2 := by dsimp [D,N] at he; exact_mod_cast he.symm
      have h2 : 2≤f.natDegree := by
        by_contra! hl
        have : f.natDegree=1 := by omega
        simp [this] at hn'; omega
      exact squareSecond _ h2 hn' rfl h₃
    · apply step (N-D) 0 (by decide) h₃ (by omega) (by omega)
      · convert (exceptional_trace_rows N D).2.2 using 1 <;> congr 1 <;> ring
      · have hx : (N+D)*(D-N)*(D^2-N) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by omega) (by omega)) (sub_ne_zero.mpr he)
        convert hx using 1; dsimp [fiberAnnihilator]; ring
  refine ⟨0,1,by decide,by decide,?_⟩
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
  apply ordinary_four_fiber_bound ha hb hab hf hd hd0 (by omega) h₂
  · change A+(b:ℤ)*D ≠ 0
    intro h
    apply h₁
    linear_combination h
  · change A+(b:ℤ)*D-b*N ≠ 0
    intro h
    apply h₃
    linear_combination h


/-- The four-fiber bound in degree at least three for a factor on the
smaller side, including both infinite square-degree exceptions. -/
theorem four_fiber_bound_for_factor {n a b : ℕ} (hn : 3≤n) (ha : 0<a) (hb : 0<b)
    (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (hd0 : 0<f.natDegree) (hhalf : 2*f.natDegree ≤ n) : SmallFiberPair n a b := by
  have hbpow : n^6 ≤ b^3*n^6 := Nat.le_mul_of_pos_left _ (pow_pos hb _)
  apply four_fiber_factor_cases hn ha hb hab hf hd hd0 hhalf
  · intro m hm hn hd' hA
    refine ⟨1,3,by decide,by decide,?_⟩
    simpa only [Nat.one_mul] using
      (square_first_fiber_bound hm hn hab hf hd hd' hA).trans_le hbpow
  · intro m hm hn hd' hA
    refine ⟨0,3,by decide,by decide,?_⟩
    simpa only [Nat.zero_mul, Nat.add_zero] using
      (square_second_fiber_bound hm hn hab hf hd hd' hA).trans_le hbpow

private theorem scaled_degree {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (a b : R) :
    (scaledH n a b).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; simp [Nat.choose_eq_zero_of_lt hj]
  · simp [progressionProduct]

private theorem scaled_monic {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (a b : R) :
    (scaledH n a b).Monic := by simp [Monic, leadingCoeff, scaled_degree, progressionProduct]

/-- Theorem 2.15 for the integral normalization of the rational parameter
a/b. The returned fiber labels and strict bound are exactly those in the paper. -/
theorem four_fiber_prime_support {n a b : ℕ} (hn : 2≤n) (ha : 0<a) (hb : 0<b)
    (hab : Nat.Coprime a b) (hred : ¬Irreducible (scaledH n (a:ℚ) b)) : SmallFiberPair n a b := by
  have hZ : ¬Irreducible (scaledH n (a:ℤ) b) := by
    intro hir
    apply hred
    simpa using ((scaled_monic n (a:ℤ) b).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp hir
  have hne : scaledH n (a:ℤ) b ≠ 1 := by
    intro h; have hdeg := congrArg natDegree h; simp [scaled_degree] at hdeg; omega
  rw [(scaled_monic n (a:ℤ) b).irreducible_iff_lt_natDegree_lt hne] at hZ
  push Not at hZ
  obtain ⟨f,hf,hdf,hdiv⟩ := hZ
  simp only [Finset.mem_Ioc, scaled_degree] at hdf
  by_cases hn3 : 3≤n
  · exact four_fiber_bound_for_factor hn3 ha hb hab hf hdiv hdf.1 (by omega)
  have h2 : n=2 := by omega
  subst n
  exfalso
  let φ := Int.castRingHom ℚ
  let s : ℚ := (a:ℚ)/b
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have ha' : (a:ℚ)=s*b := by dsimp [s]; field_simp
  have hdiv' := map_dvd φ hdiv
  rw [map_scaledH] at hdiv'
  change f.map φ ∣ scaledH 2 (a:ℚ) b at hdiv'
  rw [ha',scaledH_mul] at hdiv'
  have hd := scaleRoots_dvd _ _ (r := (b:ℚ)⁻¹) hdiv'
  rw [← scaleRoots_mul,mul_inv_cancel₀ hb',scaleRoots_one] at hd
  have hn1 : H 2 s ≠ 1 := by
    intro h; have hdeg := congrArg natDegree h; simp at hdeg
  apply ((monic_H 2 s).irreducible_iff_lt_natDegree_lt hn1).mp
    (quadratic_irreducible s (by dsimp [s]; positivity)) _
    ((monic_scaleRoots_iff _).mpr (hf.map φ)) _ hd
  simpa [hf.natDegree_map] using (show f.natDegree = 1 by omega)


/-- Integral-parameter specialization of the prime-support estimate. -/
theorem four_fiber_integral {n s : ℕ} (hn : 2≤n) (hs : 0<s)
    (hr : ¬Irreducible (H n (s:ℚ))) :
    ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((s+i)*(s+j)) < n^6 := by
  have he : scaledH n (s:ℚ) 1 = H n (s:ℚ) := by simpa using scaledH_mul n (s:ℚ) 1
  have hh := four_fiber_prime_support (a:=s) (b:=1) hn hs (by decide)
    (by simp) (by simpa only [Nat.cast_one, he] using hr)
  simpa [SmallFiberPair] using hh

end Laguerre
