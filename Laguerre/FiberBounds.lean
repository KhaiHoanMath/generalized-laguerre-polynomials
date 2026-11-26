import Laguerre.ExceptionalTraces
import Laguerre.ScaledFibers
import Laguerre.Specialization
import Laguerre.Traces

/-! # From the factor-trace strip to bounds on prime support -/
namespace Laguerre

open Polynomial UniqueFactorizationMonoid

/-- The integral trace after clearing the denominator and centering at −a. -/
def scaledCenteredTrace (f : ℤ[X]) (a : ℕ) : ℤ := -f.nextCoeff+(f.natDegree : ℤ)*a

/-- Equation (2.26) for an arbitrary proper integral factor at a positive
rational parameter. -/
theorem scaled_factor_trace_strip {n a b : ℕ} (ha : 0<a) (hb : 0<b) {f : ℤ[X]}
    (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (h0 : 0<f.natDegree) (hn : f.natDegree<n) :
    |scaledCenteredTrace f a| < (b:ℤ)*f.natDegree*(n-f.natDegree : ℤ) := by
  let φ := Int.castRingHom ℚ
  let s : ℚ := (a:ℚ)/b
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have ha' : (a:ℚ) = s*b := by dsimp [s]; field_simp
  have hd' := map_dvd φ hd
  rw [map_scaledH] at hd'
  change f.map φ ∣ scaledH n (a:ℚ) b at hd'
  rw [ha', scaledH_mul] at hd'
  have hf' := scaleRoots_dvd _ _ (r := (b:ℚ)⁻¹) hd'
  rw [← scaleRoots_mul, mul_inv_cancel₀ hb', scaleRoots_one] at hf'
  have hm := (monic_scaleRoots_iff (b:ℚ)⁻¹).mpr (hf.map φ)
  have hg := centered_factor_trace_rat n s (by dsimp [s]; positivity) hm hf'
    (by simpa [hf.natDegree_map] using h0) (by simpa [hf.natDegree_map] using hn)
  rw [natDegree_scaleRoots, hf.natDegree_map, nextCoeff_scaleRoots, nextCoeff_map_of_monic φ hf] at hg
  change |-((f.nextCoeff:ℚ)*(b:ℚ)⁻¹) + (f.natDegree:ℚ)*s| < _ at hg
  have hz : -((f.nextCoeff:ℚ)*(b:ℚ)⁻¹) + (f.natDegree:ℚ)*s = (scaledCenteredTrace f a : ℚ)/b := by
    simp [s, scaledCenteredTrace, div_eq_mul_inv]; ring
  rw [hz, abs_div, abs_of_pos (by positivity : (0:ℚ)<b)] at hg
  have := (div_lt_iff₀ (by positivity : (0:ℚ)<b)).mp hg
  apply (Int.cast_lt (R := ℚ)).mp
  push_cast
  nlinarith

private theorem nat_radical_dvd_of_primes {k : ℕ} (v : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ k → (p:ℤ) ∣ v) : radical k ∣ v.natAbs := by
  by_cases hz : v.natAbs = 0
  · rw [hz]; exact dvd_zero _
  apply (Nat.radical_dvd_iff hz).mpr
  intro p hp
  obtain ⟨hp,hk,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp (h p hp hk), hz⟩

/-- If the scaled trace is an integer multiple of b, each local
annihilator already contains the radical of the corresponding parameter. -/
theorem radical_dvd_four_fiber_integral_trace (n i a b : ℕ) (hi : i ≤ 3) (hin : i ≤ n)
    (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (v : ℤ) (he : scaledCenteredTrace f a = (b:ℤ)*v) :
    radical (a+i*b) ∣ (fiberAnnihilator (n:ℤ) (v+(i:ℤ)*f.natDegree) i).natAbs :=
  nat_radical_dvd_of_primes _ (fun p hp hu =>
    prime_dvd_four_fiber_integral_trace n i a b p hi hin hab hp hu hf hd v he)


/-- Outside the three exceptional trace values, the first two fibers alone
imply the bound in Theorem 2.15 for every reduced positive rational parameter. -/
theorem ordinary_four_fiber_bound {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (h0 : 0<f.natDegree) (hn : f.natDegree<n)
    (hA : scaledCenteredTrace f a ≠ 0)
    (hB : scaledCenteredTrace f a + (b:ℤ)*f.natDegree ≠ 0)
    (hC : scaledCenteredTrace f a + (b:ℤ)*f.natDegree - b*n ≠ 0) :
    radical (a*(a+b)) < b^3*n^6 := by
  let A := scaledCenteredTrace f a
  let d : ℤ := f.natDegree
  let v := A*(A+b*d)*(A+b*d-b*n)
  have hsize : |v| < (b:ℤ)^3*n^6 :=
    first_pair_size (by exact_mod_cast hb) (by dsimp [d]; exact_mod_cast h0) (by dsimp [d]; exact_mod_cast hn)
      (scaled_factor_trace_strip ha hb hf hd h0 hn)
  have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hr : radical (a*(a+b)) ∣ v.natAbs := by
    apply nat_radical_dvd_of_primes
    intro p hp hu
    let : Fact p.Prime := ⟨hp⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change ((A*(A+b*d)*(A+b*d-b*n) : ℤ) : ZMod p) = 0
    push_cast
    rcases hp.dvd_mul.mp hu with hp0|hp1
    · have hz := mod_four_fiber_trace n 0 a b p (by decide) (by omega) hab hp (by simpa using hp0) hf hd
      have hb' : (b:ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hpB
        exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab hp0 hpB)
      change ((A:ZMod p)/b + (0:ℕ)*(f.natDegree:ZMod p)) = 0 at hz
      simp [div_eq_zero_iff, hb'] at hz
      simp [hz]
    · have hz := mod_four_fiber_trace n 1 a b p (by decide) (by omega) hab hp (by simpa using hp1) hf hd
      have hb' : (b:ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hpB
        exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab ((Nat.dvd_add_iff_left hpB).mpr hp1) hpB)
      change ((A:ZMod p)/b + (1:ℕ)*(f.natDegree:ZMod p)) *
        ((A:ZMod p)/b + (1:ℕ)*(f.natDegree:ZMod p)-n) = 0 at hz
      simp only [Nat.cast_one, one_mul] at hz
      field_simp at hz
      simp only [d, Int.cast_natCast]
      change (A:ZMod p)*((A:ZMod p)+b*(f.natDegree:ZMod p))*
        ((A:ZMod p)+b*(f.natDegree:ZMod p)-b*n) = 0
      linear_combination (A:ZMod p)*hz
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hr
  have hz' : v.natAbs < b^3*n^6 := by
    apply (Nat.cast_lt (α := ℤ)).mp
    simpa [Int.natCast_natAbs] using hsize
  exact hle.trans_lt hz'


/-- Compare a pair of fiber radicals with any nonzero integer containing
the prime divisors of both annihilator values. -/
theorem bound_from_fiber_support {n a b i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    (hin : i ≤ n) (hjn : j ≤ n) (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic)
    (hd : f ∣ scaledH n (a:ℤ) b) (v N : ℤ) (hA : scaledCenteredTrace f a = (b:ℤ)*v)
    (hN : N ≠ 0)
    (hit : ∀ p : ℕ, p.Prime →
      ((p:ℤ) ∣ fiberAnnihilator (n:ℤ) (v+(i:ℤ)*f.natDegree) i ∨
       (p:ℤ) ∣ fiberAnnihilator (n:ℤ) (v+(j:ℤ)*f.natDegree) j) → (p:ℤ) ∣ N) :
    radical ((a+i*b)*(a+j*b)) ≤ N.natAbs := by
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hN)
  apply nat_radical_dvd_of_primes
  intro p hp hu
  apply hit p hp
  rcases hp.dvd_mul.mp hu with hp'|hp'
  · exact Or.inl (prime_dvd_four_fiber_integral_trace n i a b p hi hin hab hp hp' hf hd v hA)
  · exact Or.inr (prime_dvd_four_fiber_integral_trace n j a b p hj hjn hab hp hp' hf hd v hA)

end Laguerre
