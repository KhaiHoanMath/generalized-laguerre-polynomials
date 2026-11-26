import Laguerre.ProgressionCubeMass

/-!
# A finite obstruction to a dense part of a progression of smooth-coefficient cubes

All analytic and counting losses are displayed as explicit numerical
tests. In particular, no dense-power statement is assumed here.
-/

namespace Laguerre
open Finset Real
open scoped Classical

/-- Explicit finite tests exclude a subset of density at least `999/1000`
in a primitive progression of cubes
times `M`-smooth coefficients. This is the cubic specialization needed
for pair blocks; its asymptotic parameter selection is separate. -/
theorem not_all_smooth_cubes_on_dense_set_of_estimates {k A d M U P : ℕ}
    (hA : 0 < A) (hd : 0 < d) (hP : 0 < P) (hU : 0 < U)
    (hAd : A.Coprime d) (hshort : d*k ≤ A) (hlarge : U*k < A)
    (hspacing : (d*k)^2 < 4*A)
    (hcut : 64*(d*k)^3*U^4 < A*P^6)
    (hlog : 1000 ≤ Real.log k)
    (hlogP : Real.log P ≤ (9/10:ℝ)*Real.log k)
    (hlogU : (11/10:ℝ)*Real.log k ≤ Real.log U)
    (hcount : (M.primeCounting:ℝ) ≤ (k:ℝ)/1000)
    (herr : (((U/P)^2*(k/P):ℕ):ℝ)*((k:ℝ)/P) ≤ (k:ℝ)/1000)
    (I : Finset ℕ) (hI : I⊆range k)
    (hIdense : (999/1000:ℝ)*k≤I.card) :
    ¬∀ j∈I, ∀ p : ℕ, p.Prime → M<p → p∣A+d*j →
      3∣(A+d*j).factorization p := by
  intro hall
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k=0 := by omega
    simp only [hk0,Nat.cast_zero,Real.log_zero] at hlog
    norm_num at hlog
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hlogpos : 0 < Real.log k := by linarith
  let a : ℕ→ℕ := fun j => powerFreePart (A+d*j) 3
  let x : ℕ→ℕ := fun j => powerRootPart (A+d*j) 3
  have ha (j : ℕ) : 0<a j := powerFreePart_pos _ _
  have hx (j : ℕ) : 0<x j := powerRootPart_pos _ _
  have heq (j : ℕ) : A+d*j=a j*(x j)^3 :=
    eq_powerFreePart_mul_powerRootPart (by omega) 3
  obtain ⟨J,hJ,hcard,hprod⟩ := exists_powerFree_progression_deletion (fun _=>3)
    hA hAd I hI hall
  change (∏ j∈J, a j) ∣ (k-1).factorial at hprod
  have hprodk : (∏ j∈J, a j) ∣ k.factorial :=
    hprod.trans (Nat.factorial_dvd_factorial (by omega))
  have hinj := cube_cofactors_distinct hA hd hspacing J (hJ.trans hI) a x
    (fun j _=>ha j) (fun j _=>hx j) (fun j _=>heq j)
  let S := J.filter (fun j=>a j≤U)
  let W := J\S
  have hSJ : S⊆J := filter_subset _ _
  have hWJ : W⊆J := sdiff_subset
  have hSW : Disjoint S W := sdiff_disjoint.symm
  have hSWJ : S∪W=J := union_sdiff_of_subset hSJ
  have hSWcard : S.card+W.card=J.card := by
    rw [← card_union_of_disjoint hSW,hSWJ]
  have hSWsum : (∑ j∈S, Real.log (a j))+(∑ j∈W, Real.log (a j)) =
      ∑ j∈J, Real.log (a j) := by rw [←sum_union hSW,hSWJ]
  let E := k.primesLE.filter (fun p=>P<p ∧
    ∃i∈S,∃j∈S,i<j ∧ p∣a i ∧ p∣a j)
  have hE : E⊆k.primesLE := filter_subset _ _
  have hEcard : E.card≤(U/P)^2*(k/P) := by
    apply card_shared_cube_factors_le hA hAd hP hshort hlarge hcut S E
      (hSJ.trans (hJ.trans hI)) a x (fun j _=>ha j) (fun j _=>hx j)
      (fun j hj=>(mem_filter.mp hj).2) (fun j _=>heq j)
    · exact fun p hp=>(mem_filter.mp hp).2.1.le
    · exact fun p hp=>(mem_filter.mp hp).2.2
  have hSEprod : (∏ j∈S,a j)∣k.factorial :=
    (prod_dvd_prod_of_subset _ _ a hSJ).trans hprodk
  have hSupper := cube_cofactor_log_mass_upper hk hP S E a (fun j _=>ha j)
    (fun j _ p=>by
      have h := factorization_powerFreePart_lt (A+d*j) (by decide : 0<3) p
      change (a j).factorization p<3 at h
      omega) hSEprod hE (by
      intro p hp hPp hshared
      apply mem_filter.mpr
      refine ⟨?_,hPp,hshared⟩
      obtain ⟨i,hi,j,hj,_,hpi,_⟩ := hshared
      have hdiv : p∣k.factorial := (hpi.trans (dvd_prod_of_mem a hi)).trans hSEprod
      exact Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp hdiv,hp⟩)
  have hSlower := log_mass_lower_of_injective hk S a (fun j _=>ha j)
    (hinj.mono hSJ)
  have hEcast : (E.card:ℝ)≤(((U/P)^2*(k/P):ℕ):ℝ) := by exact_mod_cast hEcard
  have hEerr : (E.card:ℝ)*((k:ℝ)/P)*Real.log k ≤ (k:ℝ)/1000*Real.log k := by
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hEcast (by positivity)).trans herr) hlogpos.le
  have hscaledP := mul_le_mul_of_nonneg_left hlogP hk'.le
  have h9 : 9*(k:ℝ) ≤ (9/1000:ℝ)*k*Real.log k := by
    have hm := mul_le_mul_of_nonneg_left hlog (show 0≤(9/1000:ℝ)*k by positivity)
    nlinarith only [hm]
  have hScard : (S.card:ℝ) ≤ (91/100:ℝ)*k := by
    apply le_of_mul_le_mul_right (a:=Real.log k) _ hlogpos
    nlinarith only [hSlower,hSupper,hEerr,hscaledP,h9]
  have hJcard : (998/1000:ℝ)*k ≤ J.card := by
    have hc : (I.card:ℝ)≤J.card+M.primeCounting := by exact_mod_cast hcard
    linarith
  have hcardreal : (S.card:ℝ)+(W.card:ℝ)=(J.card:ℝ) := by exact_mod_cast hSWcard
  have hWcard : (88/1000:ℝ)*k ≤ W.card := by linarith
  have hWlower : (W.card:ℝ)*Real.log U ≤ ∑ j∈W, Real.log (a j) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro j hj
    have hjJ := hWJ hj
    have hnot := (mem_sdiff.mp hj).2
    have hUa : U<a j := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hjJ,by omega⟩)
    exact Real.log_le_log (by exact_mod_cast hU) (by exact_mod_cast hUa.le)
  have hJupper : (∑j∈J,Real.log (a j))≤(k:ℝ)*Real.log k := by
    have hp : (∏j∈J,a j)≤k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hprodk
    have hfac := Nat.factorial_le_pow k
    have hp' : ((∏j∈J,a j : ℕ):ℝ)≤(k:ℝ)^k := by exact_mod_cast hp.trans hfac
    have hpos' : (0:ℝ)<((∏j∈J,a j : ℕ):ℝ) := by
      exact_mod_cast prod_pos (fun j _=>ha j)
    have hl := Real.log_le_log hpos' hp'
    rw [Real.log_pow,Nat.cast_prod,Real.log_prod (fun j hj=>by exact_mod_cast (ha j).ne')] at hl
    exact hl
  have hgap : (1/10:ℝ)*Real.log k ≤ Real.log U-Real.log k := by linarith
  have hgap0 : 0≤Real.log U-Real.log k := by linarith
  have hWgap := mul_le_mul hWcard hgap (show 0≤(1/10:ℝ)*Real.log k by positivity)
    (Nat.cast_nonneg (α:=ℝ) W.card)
  have hJlog := mul_le_mul_of_nonneg_right hJcard hlogpos.le
  have hklog := mul_le_mul_of_nonneg_left hlog hk'.le
  nlinarith only [hWgap,hJlog,hklog,hcardreal,hSlower,hWlower,hSWsum,hJupper,hk']

/-- The full progression specialization of the dense-set obstruction. -/
theorem not_all_smooth_cubes_of_estimates {k A d M U P : ℕ}
    (hA : 0 < A) (hd : 0 < d) (hP : 0 < P) (hU : 0 < U)
    (hAd : A.Coprime d) (hshort : d*k ≤ A) (hlarge : U*k < A)
    (hspacing : (d*k)^2 < 4*A)
    (hcut : 64*(d*k)^3*U^4 < A*P^6)
    (hlog : 1000 ≤ Real.log k)
    (hlogP : Real.log P ≤ (9/10:ℝ)*Real.log k)
    (hlogU : (11/10:ℝ)*Real.log k ≤ Real.log U)
    (hcount : (M.primeCounting:ℝ) ≤ (k:ℝ)/1000)
    (herr : (((U/P)^2*(k/P):ℕ):ℝ)*((k:ℝ)/P) ≤ (k:ℝ)/1000) :
    ¬∀ j<k, ∀ p : ℕ, p.Prime → M<p → p∣A+d*j →
      3∣(A+d*j).factorization p := by
  intro hall
  apply not_all_smooth_cubes_on_dense_set_of_estimates hA hd hP hU hAd hshort hlarge hspacing hcut hlog hlogP hlogU hcount herr (range k) subset_rfl
    (by simp only [card_range]; nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  exact fun j hj=>hall j (mem_range.mp hj)

end Laguerre
