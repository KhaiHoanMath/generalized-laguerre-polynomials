import Laguerre.AppellConvolutionFamily
import Laguerre.AppellFibers

/-!
# Integral factor traces at the Appell fibers

The fiber values here are evaluations of integral polynomials and commute
with arbitrary coefficient homomorphisms.  Reducing a monic factor
modulo a prime therefore gives divisibility of an actual integer trace
value, including primes where the residual polynomial has repeated roots.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset

theorem residualFamily_monic_degree {A : Type*} [CommRing A] [Nontrivial A]
    (N : A) (m : ℕ) (c : A) :
    (residualFamily N m c).Monic ∧ (residualFamily N m c).natDegree = 2*m := by
  have hlead : (residualFamily N m c).coeff (2*m) = 1 := by
    simp only [residualFamily, finsetSum_coeff]
    rw [sum_eq_single 0]
    · rw [sum_eq_single 0]
      · simp [falling]
      · intro j hj hj0
        have hjm : j ≤ m := by simpa using hj
        rw [coeff_C_mul_X_pow]
        simp [show 2*m ≠ 2*m-j by omega]
      · simp
    · intro i hi hi0
      have him : i ≤ m := by simpa using hi
      apply sum_eq_zero
      intro j hj
      have hjm : j ≤ m := by simpa using hj
      rw [coeff_C_mul_X_pow]
      simp [show 2*m ≠ 2*m-(i+j) by omega]
    · simp
  have hle := residualFamily_natDegree_le N m c
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hlead,
    natDegree_eq_of_le_of_coeff_ne_zero hle (hlead.trans_ne one_ne_zero)⟩

private theorem integralSubsetTrace_zero_one {A : Type*} [CommRing A] :
    integralSubsetTrace 0 (1 : A[X]) = X := by
  simpa [subsetTracePoly] using integralSubsetTrace_multiset (0 : Multiset A)

/-- A uniform integral formula for all the finite-fiber values, including
the zeroth fiber. -/
def finiteFiberValue {A : Type*} [CommRing A] (N c z d : A) (m : ℕ) : A :=
  (integralSubsetTrace (2*m) (residualFamily N m c)).eval (z+m*(1+c)*d)

@[simp] theorem finiteFiberValue_zero {A : Type*} [CommRing A] (N c z d : A) :
    finiteFiberValue N c z d 0 = z := by
  simp [finiteFiberValue, residualFamily, falling, integralSubsetTrace_zero_one]

/-- Formation of the fiber value commutes with reduction and specialization. -/
theorem map_finiteFiberValue {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (N c z d : A) (m : ℕ) :
    φ (finiteFiberValue N c z d m) = finiteFiberValue (φ N) (φ c) (φ z) (φ d) m := by
  unfold finiteFiberValue
  rw [← eval_map_apply, map_integralSubsetTrace, map_residualFamily]
  simp only [map_add, map_mul, map_natCast, map_one]

/-- The rational separation polynomial is the specialization of the same
integral formula used for prime divisibility. -/
theorem fiberValue_eq_finiteFiberValue (N c z d : ℚ) (m : ℕ) :
    fiberValue N c z d m = finiteFiberValue N c z d m := by
  by_cases hm : m = 0
  · subst m
    simp [fiberValue]
  · simp [fiberValue, hm, finiteFiberValue]

/-- The factor trace centered at `-(1+c)s`. -/
def familyCenteredTrace (f : ℤ[X]) (s c : ℤ) : ℤ :=
  -f.nextCoeff + (f.natDegree : ℤ)*(1+c)*s

/-- Every prime dividing a parameter difference divides the corresponding
integral subset-trace value of a monic factor. -/
theorem prime_dvd_finiteFiberValue {n s m p : ℕ} (hm : 2*m ≤ n) (hp : p.Prime)
    (hpm : p ∣ s+m) (c : ℤ) {f : ℤ[X]} (hf : f.Monic)
    (hd : f ∣ family n (s : ℤ) c) :
    (p : ℤ) ∣ finiteFiberValue (n : ℤ) c (familyCenteredTrace f s c) f.natDegree m := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let φ : ℤ →+* K := Int.castRingHom K
  have hmod : (s : ZMod p) + (m : ZMod p) = 0 := by
    norm_cast
    exact (ZMod.natCast_eq_zero_iff (s+m) p).mpr hpm
  have hparam : (s : K) = -(m : K) := by
    have h := congrArg (algebraMap (ZMod p) K) hmod
    simp only [map_add, map_natCast, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdiv := map_dvd φ hd
  rw [map_family] at hdiv
  simp only [map_natCast] at hdiv
  change f.map φ ∣ family n (s : K) (c : K) at hdiv
  rw [hparam, family_negative_fiber n m (c : K) hm] at hdiv
  obtain ⟨hmon, hdegree⟩ := residualFamily_monic_degree (n : K) m (c : K)
  have htr := residual_subset_trace (n-2*m) hmon (IsAlgClosed.splits _) (hf.map φ) hdiv
  have hU := integralSubsetTrace_eq_roots (residualFamily (n : K) m (c : K)) hmon
    (IsAlgClosed.splits _)
  rw [hdegree] at hU
  rw [← hU, nextCoeff_map_of_monic φ hf] at htr
  have harg : φ (familyCenteredTrace f s c) + (m : K)*(1+(c : K))*(f.natDegree : K) =
      -φ f.nextCoeff := by
    simp only [familyCenteredTrace, map_add, map_neg, map_mul, map_natCast, map_one]
    change -(f.nextCoeff : K) + (f.natDegree : K)*(1+(c : K))*(s : K) +
      (m : K)*(1+(c : K))*(f.natDegree : K) = -(f.nextCoeff : K)
    rw [hparam]
    ring
  have hvalue : φ (finiteFiberValue (n : ℤ) c (familyCenteredTrace f s c) f.natDegree m) = 0 := by
    rw [map_finiteFiberValue]
    simp only [map_natCast]
    change (integralSubsetTrace (2*m) (residualFamily (n : K) m (c : K))).eval
      (φ (familyCenteredTrace f s c) + (m : K)*(1+(c : K))*(f.natDegree : K)) = 0
    rw [harg]
    exact htr.eq_zero
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  apply (algebraMap (ZMod p) K).injective
  simpa [φ] using hvalue

end Laguerre.Appell
