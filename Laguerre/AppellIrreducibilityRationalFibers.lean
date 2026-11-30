import Laguerre.AppellIrreducibilityRationalFamily
import Laguerre.AppellIrreducibilityFibers

/-!
# Homogeneous trace values for rational Appell parameters

Scaling the integral subset-trace polynomial by the denominator removes
all divisions.  The resulting values are integral, specialize correctly,
and detect the same nonvanishing condition over the rationals.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial

private theorem fiberTrace_monic_degree {R : Type*} [CommRing R] [IsDomain R]
    (N c : R) (m : ℕ) :
    (integralSubsetTrace (2*m) (residualFamily N m c)).Monic ∧
      (integralSubsetTrace (2*m) (residualFamily N m c)).natDegree = 2^(2*m) := by
  obtain ⟨hm, hd⟩ := residualFamily_monic_degree N m c
  simpa [hd] using integralSubsetTrace_monic_degree (residualFamily N m c) hm

/-- The denominator-cleared value of the finite-fiber trace polynomial. -/
def scaledFiniteFiberValue {R : Type*} [CommRing R] (N c z d b : R) (m : ℕ) : R :=
  ((integralSubsetTrace (2*m) (residualFamily N m c)).scaleRoots b).eval
    (z+m*(1+c)*d*b)

/-- Homogeneous fiber values commute with all coefficient homomorphisms
between integral domains, including reduction modulo a prime. -/
theorem map_scaledFiniteFiberValue {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (φ : R →+* S) (N c z d b : R) (m : ℕ) :
    φ (scaledFiniteFiberValue N c z d b m) =
      scaledFiniteFiberValue (φ N) (φ c) (φ z) (φ d) (φ b) m := by
  unfold scaledFiniteFiberValue
  have hlead := (fiberTrace_monic_degree N c m).1.leadingCoeff
  rw [← eval_map_apply, map_scaleRoots _ _ φ (by rw [hlead]; simp),
    map_integralSubsetTrace, map_residualFamily]
  simp only [map_add, map_mul, map_natCast, map_one]

/-- Over a field, the homogeneous value differs from the rational fiber
value by the nonzero power of the denominator dictated by its degree. -/
theorem scaledFiniteFiberValue_eq {K : Type*} [Field K]
    (N c z d b : K) (m : ℕ) (hb : b ≠ 0) :
    scaledFiniteFiberValue N c z d b m = b^(2^(2*m))*finiteFiberValue N c (z/b) d m := by
  have harg : z+(m : K)*(1+c)*d*b = b*(z/b+(m : K)*(1+c)*d) := by field_simp
  rw [scaledFiniteFiberValue, harg, scaleRoots_eval_mul, (fiberTrace_monic_degree N c m).2]
  rfl

/-- Every prime in a rational parameter difference divides the integral
homogeneous trace value.  Coprimality is precisely what makes the
denominator invertible in the residue field. -/
theorem prime_dvd_scaledFiniteFiberValue {n a b m p : ℕ} (hm : 2*m ≤ n)
    (hab : a.Coprime b) (hp : p.Prime) (hpm : p ∣ a+m*b) (c : ℤ)
    {f : ℤ[X]} (hf : f.Monic) (hdiv : f ∣ scaledFamily n (a : ℤ) b c) :
    (p : ℤ) ∣ scaledFiniteFiberValue (n : ℤ) c (scaledFamilyCenteredTrace f a c)
      f.natDegree b m := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let φ : ℤ →+* K := Int.castRingHom K
  have hpb : ¬p ∣ b := by
    intro hpb
    have hpa : p ∣ a := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpb m)).mpr hpm
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
  have hbmod : (b : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hpb
  have hbK : (b : K) ≠ 0 := by
    intro hb0
    apply hbmod
    apply (algebraMap (ZMod p) K).injective
    simpa using hb0
  have hemod : (a : ZMod p)+(m : ZMod p)*(b : ZMod p) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (a+m*b) p).mpr hpm
  have hparam : (a : K) = (-(m : K))*(b : K) := by
    have h := congrArg (algebraMap (ZMod p) K) hemod
    simp only [map_add, map_mul, map_natCast, map_zero] at h
    linear_combination h
  have hdivK := map_dvd φ hdiv
  rw [map_scaledFamily] at hdivK
  simp only [map_natCast] at hdivK
  change f.map φ ∣ scaledFamily n (a : K) b c at hdivK
  rw [hparam, scaledFamily_mul] at hdivK
  have hdiv' := scaleRoots_dvd _ _ (r := (b : K)⁻¹) hdivK
  rw [← scaleRoots_mul, mul_inv_cancel₀ hbK, scaleRoots_one,
    family_negative_fiber n m (c : K) hm] at hdiv'
  have hmon := (monic_scaleRoots_iff (b : K)⁻¹).mpr (hf.map φ)
  obtain ⟨hR, hRdeg⟩ := residualFamily_monic_degree (n : K) m (c : K)
  have htr := residual_subset_trace (n-2*m) hR (IsAlgClosed.splits _) hmon hdiv'
  have hU := integralSubsetTrace_eq_roots (residualFamily (n : K) m (c : K)) hR
    (IsAlgClosed.splits _)
  rw [hRdeg] at hU
  rw [← hU, nextCoeff_scaleRoots, nextCoeff_map_of_monic φ hf] at htr
  have harg : φ (scaledFamilyCenteredTrace f a c)/(b : K) +
      (m : K)*(1+(c : K))*(f.natDegree : K) = -(φ f.nextCoeff*(b : K)⁻¹) := by
    simp only [scaledFamilyCenteredTrace, map_add, map_neg, map_mul, map_natCast, map_one]
    change (-(f.nextCoeff : K)+(f.natDegree : K)*(1+(c : K))*(a : K))/(b : K) +
      (m : K)*(1+(c : K))*(f.natDegree : K) = -((f.nextCoeff : K)*(b : K)⁻¹)
    rw [hparam]
    simp only [div_eq_mul_inv, add_mul, mul_assoc, mul_inv_cancel₀ hbK, mul_one]
    ring
  have hzero : finiteFiberValue (n : K) c (φ (scaledFamilyCenteredTrace f a c)/(b : K))
      f.natDegree m = 0 := by
    rw [finiteFiberValue, harg]
    exact htr.eq_zero
  have hvalue : φ (scaledFiniteFiberValue (n : ℤ) c (scaledFamilyCenteredTrace f a c)
      f.natDegree b m) = 0 := by
    rw [map_scaledFiniteFiberValue]
    simp only [map_natCast]
    change scaledFiniteFiberValue (n : K) (c : K) (φ (scaledFamilyCenteredTrace f a c))
      f.natDegree b m = 0
    rw [scaledFiniteFiberValue_eq _ _ _ _ _ _ hbK, hzero, mul_zero]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  apply (algebraMap (ZMod p) K).injective
  simpa [φ] using hvalue

end Laguerre.Appell
