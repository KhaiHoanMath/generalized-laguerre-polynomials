import Laguerre.FourFibers
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Rational parameters and the four congruences -/
namespace Laguerre
open Polynomial Finset

/-- Product of the first k terms of a progression with step b. -/
def progressionProduct {R : Type*} [CommSemiring R] (a b : R) : ℕ → R
  | 0 => 1
  | k+1 => progressionProduct a b k * (a + k*b)

/-- The integral monic normalization of the rational specialization a/b. -/
noncomputable def scaledH {R : Type*} [CommSemiring R] (n : ℕ) (a b : R) : R[X] :=
  ∑ j ∈ range (n+1), monomial j ((n.choose j : R)*progressionProduct a b (n-j))

@[simp] theorem coeff_scaledH {R : Type*} [CommSemiring R] (n j : ℕ) (a b : R) :
    (scaledH n a b).coeff j = (n.choose j : R)*progressionProduct a b (n-j) := by
  classical
  by_cases hj : j < n+1
  · simp [scaledH, coeff_monomial, mem_range.mpr hj]
  · simp [scaledH, coeff_monomial, hj, Nat.choose_eq_zero_of_lt (show n<j by omega)]

theorem map_progressionProduct {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a b : R) (k : ℕ) :
    φ (progressionProduct a b k) = progressionProduct (φ a) (φ b) k := by
  induction k with
  | zero => simp [progressionProduct]
  | succ k ih => simp [progressionProduct, ih]

@[simp] theorem map_scaledH {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) (a b : R) :
    (scaledH n a b).map φ = scaledH n (φ a) (φ b) := by
  ext; simp [coeff_map, map_progressionProduct]

private theorem progressionProduct_mul {R : Type*} [CommSemiring R] (s b : R) (k : ℕ) :
    progressionProduct (s*b) b k = rising s k * b^k := by
  induction k with
  | zero => simp [progressionProduct]
  | succ k ih => rw [progressionProduct, ih, rising_succ, pow_succ]; ring

/-- Clearing the rational denominator is the usual scaling of the roots. -/
theorem scaledH_mul {R : Type*} [CommSemiring R] [Nontrivial R] (n : ℕ) (s b : R) :
    scaledH n (s*b) b = (H n s).scaleRoots b := by
  ext; simp [coeff_scaleRoots, progressionProduct_mul, mul_assoc]

theorem nextCoeff_scaleRoots {R : Type*} [CommRing R] (f : R[X]) (b : R) :
    (f.scaleRoots b).nextCoeff = f.nextCoeff*b := by
  by_cases h : f.natDegree = 0
  · simp [nextCoeff, h]
  · simp [nextCoeff, h, coeff_scaleRoots, show f.natDegree-(f.natDegree-1)=1 by omega]

/-- If b remains a unit, specialization at the i-th degenerate fiber
annihilates the normalized factor trace. This statement also allows
reduction at a prime where residual roots collide. -/
theorem scaled_four_fiber_trace {K : Type*} [Field K] (φ : ℤ →+* K)
    (n i : ℕ) (hin : i ≤ n) (hi : i ≤ 3) (a b : ℤ)
    (hb : φ b ≠ 0) (he : φ a + (i : K)*φ b = 0)
    {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n a b) :
    let A : ℤ := -f.nextCoeff+f.natDegree*a
    fiberAnnihilator (n : K) (φ A / φ b + i*f.natDegree) i = 0 := by
  have he' : φ a = (-(i:K))*φ b := by linear_combination he
  have hdiv := map_dvd φ hd
  rw [map_scaledH, he', scaledH_mul] at hdiv
  have hdiv' := scaleRoots_dvd _ _ (r := (φ b)⁻¹) hdiv
  rw [← scaleRoots_mul, mul_inv_cancel₀ hb, scaleRoots_one] at hdiv'
  have hm := (monic_scaleRoots_iff (φ b)⁻¹).mpr (hf.map φ)
  have hz := four_fiber_trace_zero n i hin hi hm hdiv'
  rw [nextCoeff_scaleRoots, nextCoeff_map_of_monic φ hf] at hz
  dsimp
  convert hz using 2
  simp only [map_add, map_neg, map_mul, map_natCast, he']
  field_simp
  ring


theorem map_fiberAnnihilator {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n z : R) (i : ℕ) :
    φ (fiberAnnihilator n z i) = fiberAnnihilator (φ n) (φ z) i := by
  match i with
  | 0 | 1 | 2 | k+3 => simp [fiberAnnihilator, map_ofNat]

/-- The congruence from any of the four fibers, written in its residue field. -/
theorem mod_four_fiber_trace (n i a b p : ℕ) (hi : i ≤ 3) (hin : i ≤ n)
    (hab : Nat.Coprime a b) (hp : p.Prime) (hpu : p ∣ a+i*b)
    {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b) :
    let A : ℤ := -f.nextCoeff + f.natDegree*a
    letI : Fact p.Prime := ⟨hp⟩
    fiberAnnihilator (n : ZMod p) ((A : ZMod p)/b + i*f.natDegree) i = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ b := by
    intro hpb
    have hpa : p ∣ a := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpb i)).mpr hpu
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
  have hb' : (b : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hb
  have he : (a : ZMod p)+i*b = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (a+i*b) p).mpr hpu
  simpa using scaled_four_fiber_trace (Int.castRingHom (ZMod p)) n i hin hi
    (a : ℤ) b (by simpa using hb') (by simpa using he) hf hd

/-- For integral normalized trace, all powers of the denominator can be
removed from each of the four divisibilities. -/
theorem prime_dvd_four_fiber_integral_trace (n i a b p : ℕ) (hi : i ≤ 3) (hin : i ≤ n)
    (hab : Nat.Coprime a b) (hp : p.Prime) (hpu : p ∣ a+i*b)
    {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (v : ℤ) (hA : -f.nextCoeff + (f.natDegree : ℤ)*a = (b : ℤ)*v) :
    (p : ℤ) ∣ fiberAnnihilator (n : ℤ) (v + (i:ℤ)*f.natDegree) i := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hpb
    have hpa : p ∣ a := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpb i)).mpr hpu
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
  have hz := mod_four_fiber_trace n i a b p hi hin hab hp hpu hf hd
  dsimp only at hz
  rw [hA] at hz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) _ = 0
  rw [map_fiberAnnihilator]
  simpa [mul_div_cancel_left₀ _ hb] using hz

end Laguerre
