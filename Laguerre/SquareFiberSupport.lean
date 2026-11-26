import Laguerre.ExceptionalTraces
import Laguerre.FiberBounds

/-!
# The two square-degree exceptions

Clearing the denominators of the two exceptional fiber values introduces
no new prime in either required support. The resulting supports have
absolute value strictly below the sixth power of the polynomial degree.
-/

namespace Laguerre

open Polynomial UniqueFactorizationMonoid

/-- Prime-support inclusion for fibers 1 and 3 at zero centered trace. -/
theorem square_first_prime_support {p : ℕ} (hp : p.Prime) {m d : ℤ} (hd : 2*d = m^2-m)
    (h : (p:ℤ) ∣ fiberAnnihilator (m^2) d 1 ∨ (p:ℤ) ∣ fiberAnnihilator (m^2) (3*d) 3) :
    (p:ℤ) ∣ 3*m*(m^2-1)*(m^2-9*m+16)*(m^2+9*m+16) := by
  have prime := Nat.prime_iff_prime_int.mp hp
  obtain ⟨h1,h3⟩ := square_degree_first_pair m d hd
  rcases h with h | h
  · have hh := dvd_mul_of_dvd_right h (4 : ℤ)
    rw [h1] at hh
    simp only [prime.dvd_mul, dvd_neg, prime.dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at hh ⊢
    tauto
  · have hh := dvd_mul_of_dvd_right h (256 : ℤ)
    rw [h3] at hh
    have h9 : (p:ℤ) ∣ 9 ↔ (p:ℤ) ∣ 3 := by
      exact prime.dvd_pow_iff_dvd (a := (3:ℤ)) (by decide : 2 ≠ 0)
    simp only [prime.dvd_mul, prime.dvd_pow_iff_dvd (by decide : 6 ≠ 0),
      prime.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h9] at hh ⊢
    exact hh

/-- Prime-support inclusion for fibers 0 and 3 when the factor degree equals
the square root of the polynomial degree. -/
theorem square_second_prime_support {p : ℕ} (hp : p.Prime) (m : ℤ)
    (h : (p:ℤ) ∣ (m^2-m) ∨ (p:ℤ) ∣ fiberAnnihilator (m^2) (m^2+2*m) 3) :
    (p:ℤ) ∣ 2*m*(m-1)*(m+2)*traceJ m := by
  have prime := Nat.prime_iff_prime_int.mp hp
  rcases h with h | h
  · rw [show m^2-m=m*(m-1) by ring, prime.dvd_mul] at h
    simp only [prime.dvd_mul]
    tauto
  · rw [square_degree_second_pair] at h
    have h4 : (p:ℤ) ∣ 4 ↔ (p:ℤ) ∣ 2 :=
      prime.dvd_pow_iff_dvd (a := (2:ℤ)) (by decide : 2 ≠ 0)
    simp only [prime.dvd_mul, prime.dvd_pow_iff_dvd (by decide : 6 ≠ 0),
      prime.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h4] at h ⊢
    exact h

private theorem square_abs_bound {n m : ℕ} (hn : n=m^2) {N : ℤ} (hN : |N| < (m:ℤ)^12) :
    N.natAbs < n^6 := by
  apply (Nat.cast_lt (α := ℤ)).mp
  rw [Int.natCast_natAbs, hn, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
  exact hN

/-- The first exceptional square degree uses the pair (1,3). -/
theorem square_first_fiber_bound {n a b m : ℕ} (hm : 2 ≤ m) (hn : n=m^2)
    (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (hdeg : 2*(f.natDegree:ℤ)=(m:ℤ)^2-m) (hA : scaledCenteredTrace f a=0) :
    radical ((a+b)*(a+3*b)) < n^6 := by
  have hm' : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hn' : (n:ℤ)=(m:ℤ)^2 := by exact_mod_cast hn
  have hn3 : 3 ≤ n := by nlinarith [Nat.pow_le_pow_left hm 2]
  let N : ℤ := 3*(m:ℤ)*(m^2-1)*(m^2-9*m+16)*(m^2+9*m+16)
  have hrad := bound_from_fiber_support (i:=1) (j:=3) (by decide) (by decide) (by omega)
    hn3 hab hf hd 0 N (by simpa using hA) (square_degree_supports_ne _ hm').1 (by
      intro p hp hh
      apply square_first_prime_support hp hdeg
      simpa only [hn', Nat.cast_one, Nat.cast_ofNat, one_mul, zero_add] using hh)
  exact (by simpa only [one_mul] using hrad : radical ((a+b)*(a+3*b)) ≤ N.natAbs).trans_lt
    (square_abs_bound hn (square_degree_support_sizes hm').1)

/-- The second exceptional square degree uses the pair (0,3). -/
theorem square_second_fiber_bound {n a b m : ℕ} (hm : 2 ≤ m) (hn : n=m^2)
    (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (hdeg : f.natDegree=m) (hA : scaledCenteredTrace f a=(b:ℤ)*((n:ℤ)-f.natDegree)) :
    radical (a*(a+3*b)) < n^6 := by
  have hm' : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hn' : (n:ℤ)=(m:ℤ)^2 := by exact_mod_cast hn
  have hn3 : 3 ≤ n := by nlinarith [Nat.pow_le_pow_left hm 2]
  let N : ℤ := 2*(m:ℤ)*(m-1)*(m+2)*traceJ m
  have hrad := bound_from_fiber_support (i:=0) (j:=3) (by decide) (by decide) (by omega)
    hn3 hab hf hd ((n:ℤ)-f.natDegree) N hA (square_degree_supports_ne _ hm').2 (by
      intro p hp hh
      apply square_second_prime_support hp
      simpa only [hn',hdeg,Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero,fiberAnnihilator,
        show (m:ℤ)^2-m+3*m=m^2+2*m by ring] using hh)
  exact (by simpa only [zero_mul,add_zero] using hrad : radical (a*(a+3*b)) ≤ N.natAbs).trans_lt
    (square_abs_bound hn (square_degree_support_sizes hm').2)

end Laguerre
