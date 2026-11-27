import Laguerre.HermiteTaylorIntegral

/-!
# A single explicit denominator for the full Hermite jet range

All powers of every actual Hermite branch, through order `2*n^2+1`,
admit common integral polynomial representatives after multiplication by
`(n!)^(4*n^2+2)`. The logarithm of this denominator is at most
`5*n^3*log n`. This supplies an unconditional, coarser substitute for the
sharp factorial denominator in the manuscript's jet construction.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex

variable {ι : Type*} {n : ℕ} {z : ι→ℂ}

theorem exists_integral_hermite_power_coefficient_common (hn : 0<n)
    (hz : ∀i,Hermite.hermiteValue (z i) n=0)
    (f : ∀i,HermiteDiskBranch n (z i)) (j : ℕ) {k K : ℕ} (hk : k≤K) :
    ∃P : ℤ[X],P.natDegree<n ∧ ∀i,aeval (z i) P=
      (n.factorial:ℂ)^(2*K)*(f i).powerCoefficient j k := by
  obtain ⟨P,hdeg,hP⟩ := exists_integral_hermite_power_coefficient_remainder hn hz f j k
  refine ⟨Polynomial.C ((n.factorial:ℤ)^(2*(K-k)))*P,
    (Polynomial.natDegree_C_mul_le _ _).trans_lt hdeg,?_⟩
  intro i
  rw [map_mul,Polynomial.aeval_C,hP]
  simp only [map_pow,map_natCast]
  change (n.factorial:ℂ)^(2*(K-k))*((n.factorial:ℂ)^(2*k)*(f i).powerCoefficient j k)=_
  rw [←mul_assoc,←pow_add]
  congr 2
  omega

/-- Uniform natural-number denominator for the complete jet range. -/
def hermiteJetDenominator (n : ℕ) : ℕ := n.factorial^(4*n^2+2)

theorem hermiteJetDenominator_pos (n : ℕ) : 0<hermiteJetDenominator n := by
  unfold hermiteJetDenominator
  positivity

theorem hermiteJetDenominator_le_exp {n : ℕ} (hn : 2≤n) :
    (hermiteJetDenominator n:ℝ)≤Real.exp (5*(n:ℝ)^3*Real.log n) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hfac : (n.factorial:ℝ)≤(n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have he : n*(4*n^2+2)≤5*n^3 := by
    have hs : 2≤n^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left n hs]
  calc
    (hermiteJetDenominator n:ℝ) = (n.factorial:ℝ)^(4*n^2+2) := by
      simp only [hermiteJetDenominator,Nat.cast_pow]
    _ ≤ ((n:ℝ)^n)^(4*n^2+2) := pow_le_pow_left₀ (by positivity) hfac _
    _ = (n:ℝ)^(n*(4*n^2+2)) := (pow_mul _ _ _).symm
    _ ≤ (n:ℝ)^(5*n^3) := pow_le_pow_right₀ hn1 he
    _ = Real.exp (5*(n:ℝ)^3*Real.log n) := by
      rw [show 5*(n:ℝ)^3=((5*n^3:ℕ):ℝ) by push_cast; ring,
        Real.exp_nat_mul,Real.exp_log hn0]

/-- A simultaneous array of integral polynomial representatives for all
monomial columns and every required Taylor order. -/
theorem exists_integral_hermite_jet_representatives (hn : 0<n)
    (hz : ∀i,Hermite.hermiteValue (z i) n=0)
    (f : ∀i,HermiteDiskBranch n (z i)) :
    ∃P : Fin n→Fin (2*n^2+2)→ℤ[X],
      (∀j k,(P j k).natDegree<n) ∧ ∀j k i,
      aeval (z i) (P j k)=(hermiteJetDenominator n:ℂ)*(f i).powerCoefficient j.val k.val := by
  choose P hdeg hP using fun (j : Fin n) (k : Fin (2*n^2+2)) =>
    exists_integral_hermite_power_coefficient_common hn hz f j.val
      (K := 2*n^2+1) (k := k.val) (by omega)
  refine ⟨P,hdeg,?_⟩
  intro j k i
  have hh := hP j k i
  simpa only [hermiteJetDenominator,Nat.cast_pow,show 2*(2*n^2+1)=4*n^2+2 by ring] using hh

end Laguerre
