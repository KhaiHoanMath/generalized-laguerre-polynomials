import Laguerre.JetTraceDuality
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Reciprocal-derivative moments of formal roots

For a monic degree-`n` polynomial with simple formal roots, the moments
`∑ tᵢ^m/P'(tᵢ)` vanish below `n-1` and equal one at `n-1`.
If the coefficient of `T^j` has scaling degree at most `n-j`, the
`m`th moment has scaling degree at most `m-n+1`.  This is a finite
coefficient argument using the root recurrence, not a residue theorem.
-/

noncomputable section
namespace Laguerre.JetDuality
open Polynomial Finset
open scoped PowerSeries

/-- A complete simple root family identifies a monic polynomial with
its nodal product. -/
theorem monic_eq_nodal {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (P : R[X]) (hP : P.Monic) (hdeg : P.natDegree=n)
    (t : Fin n→R) (ht : Function.Injective t)
    (hroot : ∀i,P.eval (t i)=0) : P=Lagrange.nodal univ t := by
  apply Polynomial.eq_of_degree_le_of_eval_index_eq univ ht.injOn
  · simp [Polynomial.degree_eq_natDegree hP.ne_zero,hdeg]
  · simp [Polynomial.degree_eq_natDegree hP.ne_zero,hdeg]
  · rw [hP,Lagrange.nodal_monic]
  · intro i hi
    rw [hroot i,Lagrange.eval_nodal_at_node hi]

/-- Euler's interpolation identity holds in an integral domain as soon
as the indicated derivative inverses belong to that domain. -/
theorem root_moment_low {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0<n) (P : R[X]) (hP : P.Monic) (hdeg : P.natDegree=n)
    (t u : Fin n→R) (ht : Function.Injective t)
    (hroot : ∀i,P.eval (t i)=0)
    (hu : ∀i,P.derivative.eval (t i)*u i=1)
    {m : ℕ} (hm : m<n) :
    ∑i,t i^m*u i=if m=n-1 then 1 else 0 := by
  let K := FractionRing R
  let φ : R→+*K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have hnodal := monic_eq_nodal P hP hdeg t ht hroot
  have hmap : P.map φ=Lagrange.nodal univ (fun i=>φ (t i)) := by
    rw [hnodal]
    simp only [Lagrange.nodal,Polynomial.map_prod,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C]
  have hu' (i : Fin n) : φ (u i)=
      ((Lagrange.nodal univ (fun i=>φ (t i))).derivative.eval (φ (t i)))⁻¹ := by
    have he := congrArg φ (hu i)
    simp only [map_mul,map_one] at he
    apply eq_inv_of_mul_eq_one_right
    rw [←hmap,Polynomial.derivative_map,Polynomial.eval_map_apply]
    exact he
  apply hφ
  rw [map_sum]
  simp only [map_mul,map_pow,hu']
  have he := sum_eval_div_nodal_derivative hn (fun i=>φ (t i)) (hφ.comp ht)
    ((Polynomial.X:K[X])^m) (by simpa using hm)
  simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.coeff_X_pow,div_eq_mul_inv] at he
  simpa only [apply_ite,map_one,map_zero,eq_comm] using he

/-- The root equation gives the complete recurrence for all higher
reciprocal-derivative moments. -/
theorem root_moment_recurrence {R : Type*} [CommRing R]
    {n : ℕ} (P : R[X]) (hP : P.Monic) (hdeg : P.natDegree=n)
    (t u : Fin n→R) (hroot : ∀i,P.eval (t i)=0)
    {m : ℕ} (hm : n≤m) :
    (∑i,t i^m*u i) =
      -(∑j∈range n,P.coeff j*(∑i,t i^(m-n+j)*u i)) := by
  have he (i : Fin n) :
      t i^m*u i=-(∑j∈range n,P.coeff j*(t i^(m-n+j)*u i)) := by
    have hr := hroot i
    rw [Polynomial.eval_eq_sum_range,hdeg,Finset.sum_range_succ,
      ←hdeg,hP.coeff_natDegree,hdeg,one_mul] at hr
    have hp : t i^n=-(∑j∈range n,P.coeff j*t i^j) := eq_neg_of_add_eq_zero_right hr
    calc
      t i^m*u i=(t i^n)*(t i^(m-n)*u i) := by rw [←mul_assoc,←pow_add]; congr 2; omega
      _ = -(∑j∈range n,P.coeff j*(t i^(m-n+j)*u i)) := by
        rw [hp,neg_mul,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [pow_add]
        ring
  simp_rw [he]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]

/-- A recurrence with the triangular coefficient support of a monic
total-degree-`n` polynomial has bounded reciprocal-derivative moments. -/
theorem moment_coefficient_eq_zero_of_support
    {K : Type*} [CommRing K] {n : ℕ} (hn : 0<n)
    (a : ℕ→K⟦X⟧) (M : ℕ→K⟦X⟧)
    (hlow : ∀m<n,M m=if m=n-1 then 1 else 0)
    (hrec : ∀m,n≤m→M m=-(∑j∈range n,a j*M (m-n+j)))
    (hsupport : ∀j k,n<j+k→PowerSeries.coeff k (a j)=0)
    (m k : ℕ) (hk : m+1<n+k) : PowerSeries.coeff k (M m)=0 := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases hm : m<n
    · rw [hlow m hm]
      split_ifs with he
      · have hk₀ : k≠0 := by omega
        simp [hk₀]
      · simp
    · rw [hrec m (by omega),map_neg,map_sum]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro j hj
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro ab hab
      have hab' := Finset.mem_antidiagonal.mp hab
      have hj' := Finset.mem_range.mp hj
      by_cases ha : n<j+ab.1
      · rw [hsupport j ab.1 ha,zero_mul]
      · rw [ih (m-n+j) (by omega) ab.2 (by omega),mul_zero]

/-- The concrete reciprocal-derivative moment bound used by finite jet
duality. All hypotheses are directly checkable identities of the monic
polynomial and its actual formal roots. -/
theorem root_moment_coefficient_eq_zero
    {K : Type*} [Field K] {n : ℕ} (hn : 0<n)
    (P : (K⟦X⟧)[X]) (hP : P.Monic) (hdeg : P.natDegree=n)
    (t u : Fin n→K⟦X⟧) (ht : Function.Injective t)
    (hroot : ∀i,P.eval (t i)=0)
    (hu : ∀i,P.derivative.eval (t i)*u i=1)
    (hsupport : ∀j k,n<j+k→PowerSeries.coeff k (P.coeff j)=0)
    (m k : ℕ) (hk : m+1<n+k) :
    PowerSeries.coeff k (∑i,t i^m*u i)=0 := by
  apply moment_coefficient_eq_zero_of_support hn P.coeff
    (fun m=>∑i,t i^m*u i) _ _ hsupport m k hk
  · intro m hm
    exact root_moment_low hn P hP hdeg t u ht hroot hu hm
  · intro m hm
    exact root_moment_recurrence P hP hdeg t u hroot hm

end Laguerre.JetDuality
