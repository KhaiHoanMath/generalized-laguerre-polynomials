import Laguerre.AppellConvolutionStrip
import Laguerre.ScaledFibers

/-!
# Clearing denominators in the two-scale Appell family

Replacing each rising factorial by its homogeneous progression product
gives an integral monic polynomial.  Over a field it is exactly the
original rational specialization with its roots multiplied by the
denominator.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset

/-- The integral normalization of the Appell specialization at `a/b`. -/
def scaledFamily {R : Type*} [CommRing R] (n : ℕ) (a b c : R) : R[X] :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    C ((n.choose i : R)*((n-i).choose j : R)*
      progressionProduct a b i*progressionProduct a b j*c^j) * X^(n-(i+j))

@[simp] theorem map_scaledFamily {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (a b c : R) :
    (scaledFamily n a b c).map φ = scaledFamily n (φ a) (φ b) (φ c) := by
  simp only [scaledFamily, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [map_mul φ, map_pow φ, map_progressionProduct φ, map_natCast φ]

private theorem progressionProduct_mul_scale {R : Type*} [CommRing R]
    (s b : R) (k : ℕ) : progressionProduct (s*b) b k = rising s k*b^k := by
  induction k with
  | zero => simp [progressionProduct]
  | succ k ih => rw [progressionProduct, ih, rising_succ, pow_succ]; ring

/-- The homogeneous integral formula is the scaling of the original roots. -/
theorem scaledFamily_mul {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (s b c : R) :
    scaledFamily n (s*b) b c = (family n s c).scaleRoots b := by
  ext k
  rw [coeff_scaleRoots, natDegree_family]
  simp only [scaledFamily, family, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa using hi
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  by_cases hij : i+j ≤ n
  · by_cases hk : k = n-(i+j)
    · subst k
      simp only [ite_true, progressionProduct_mul_scale, Nat.sub_sub_self hij, pow_add]
      ring
    · simp [hk]
  · have hjgt : n-i < j := by omega
    simp [Nat.choose_eq_zero_of_lt hjgt]

@[simp] theorem coeff_scaledFamily_self {R : Type*} [CommRing R]
    (n : ℕ) (a b c : R) : (scaledFamily n a b c).coeff n = 1 := by
  simp only [scaledFamily, finsetSum_coeff]
  rw [sum_eq_single 0]
  · rw [sum_eq_single 0]
    · simp [progressionProduct]
    · intro j hj hj0
      have hjn : j ≤ n := by simpa using hj
      rw [coeff_C_mul_X_pow]
      simp [show n ≠ n-j by omega]
    · simp
  · intro i hi hi0
    have hin : i ≤ n := by simpa using hi
    apply sum_eq_zero
    intro j hj
    rw [coeff_C_mul_X_pow]
    simp [show n ≠ n-(i+j) by omega]
  · simp

@[simp] theorem natDegree_scaledFamily {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a b c : R) : (scaledFamily n a b c).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · simp

@[simp] theorem monic_scaledFamily {R : Type*} [CommRing R]
    (n : ℕ) (a b c : R) : (scaledFamily n a b c).Monic := by
  nontriviality R
  simp [Monic, leadingCoeff]

/-- The centered trace after multiplying every root by the denominator. -/
def scaledFamilyCenteredTrace (f : ℤ[X]) (a c : ℤ) : ℤ :=
  -f.nextCoeff+(f.natDegree : ℤ)*(1+c)*a

/-- The denominator-cleared factor trace has a polynomial bound uniform
in the numerator. -/
theorem scaledFamilyCenteredTrace_bound {n a b : ℕ} (hn : 2 ≤ n)
    (ha : 0 < a) (hb : 0 < b) {c : ℤ} (hc : 0 < c) {f : ℤ[X]}
    (hf : f.Monic) (hdiv : f ∣ scaledFamily n (a : ℤ) b c) :
    |scaledFamilyCenteredTrace f a c| ≤
      (b : ℤ)*(f.natDegree : ℤ)*(1+c)*((n : ℤ)-1) := by
  let φ := Int.castRingHom ℚ
  let s : ℚ := (a : ℚ)/b
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hab : (a : ℚ) = s*b := by dsimp [s]; field_simp
  have hdivQ := map_dvd φ hdiv
  rw [map_scaledFamily] at hdivQ
  change f.map φ ∣ scaledFamily n (a : ℚ) b c at hdivQ
  rw [hab, scaledFamily_mul] at hdivQ
  have hdiv' := scaleRoots_dvd _ _ (r := (b : ℚ)⁻¹) hdivQ
  rw [← scaleRoots_mul, mul_inv_cancel₀ hb0, scaleRoots_one] at hdiv'
  have hm := (monic_scaleRoots_iff (b : ℚ)⁻¹).mpr (hf.map φ)
  have hh := family_centered_factor_trace_rat n hn s (c : ℚ)
    (by dsimp [s]; positivity) (by exact_mod_cast hc) hm hdiv'
  rw [natDegree_scaleRoots, hf.natDegree_map, nextCoeff_scaleRoots,
    nextCoeff_map_of_monic φ hf] at hh
  have harg : -((f.nextCoeff : ℚ)*(b : ℚ)⁻¹)+(f.natDegree : ℚ)*(1+c)*s =
      (scaledFamilyCenteredTrace f a c : ℚ)/b := by
    simp [s, scaledFamilyCenteredTrace, div_eq_mul_inv]
    ring
  change |-((f.nextCoeff : ℚ)*(b : ℚ)⁻¹)+(f.natDegree : ℚ)*(1+c)*s| ≤ _ at hh
  rw [harg, abs_div, abs_of_pos (show (0 : ℚ) < b by positivity)] at hh
  have hbound := (div_le_iff₀ (show (0 : ℚ) < b by positivity)).mp hh
  apply (Int.cast_le (R := ℚ)).mp
  push_cast
  nlinarith

end Laguerre.Appell
