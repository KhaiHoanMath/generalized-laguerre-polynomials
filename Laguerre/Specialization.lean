import Laguerre.IntegralTraces
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Radical.NatInt

/-!
# Integral trace divisibility at a degenerate fiber

The statements use the actual integral polynomial of subset sums.
Its reduction commutes with base change through fields of any
characteristic, including primes at which residual roots coincide.
-/
namespace Laguerre

open Polynomial UniqueFactorizationMonoid

/-- The shifted integral trace to be evaluated on the residual fiber. -/
def fiberTraceArgument (c f : ℤ[X]) (t u : ℤ) : ℤ :=
  -f.nextCoeff - (f.natDegree : ℤ)*c.eval t + (f.natDegree : ℤ)*c.eval u

/-- The prime-by-prime divisibility of Proposition 2.11. -/
theorem prime_dvd_trace_evaluation (P : ℤ[X][X]) (c : ℤ[X]) (t u : ℤ)
    (k : ℕ) {f R : ℤ[X]} (hf : f.Monic) (hR : R.Monic)
    (hfactor : f ∣ P.map (evalRingHom t)) (hfiber : P.map (evalRingHom u) = X^k * R)
    (p : ℕ) (hp : p.Prime) (hpu : (p : ℤ) ∣ t-u) :
    (p : ℤ) ∣ (integralSubsetTrace R.natDegree R).eval (fiberTraceArgument c f t u) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let ψ := algebraMap (ZMod p) K
  let φ := ψ.comp (Int.castRingHom (ZMod p))
  have htu : φ t = φ u :=
    congrArg ψ ((ZMod.intCast_eq_intCast_iff_dvd_sub u t p).mpr hpu).symm
  have hs := IsAlgClosed.splits (R.map φ)
  have hroot := trace_at_special_fiber P c φ htu k hf hR hfactor hfiber hs
  have hid : (integralSubsetTrace R.natDegree R).map φ = subsetTracePoly (R.map φ).roots := by
    rw [map_integralSubsetTrace, ← hR.natDegree_map φ]
    exact integralSubsetTrace_eq_roots _ (hR.map φ) hs
  change (subsetTracePoly (R.map φ).roots).eval (φ (fiberTraceArgument c f t u)) = 0 at hroot
  rw [← hid, eval_map, eval₂_at_apply] at hroot
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  apply ψ.injective
  simpa [φ] using hroot

/-- Proposition 2.11, equation (2.24), for a single fiber. -/
theorem radical_dvd_trace_evaluation (P : ℤ[X][X]) (c : ℤ[X]) (t u : ℤ) (_htu : t ≠ u)
    (k : ℕ) {f R : ℤ[X]} (hf : f.Monic) (hR : R.Monic)
    (hfactor : f ∣ P.map (evalRingHom t)) (hfiber : P.map (evalRingHom u) = X^k * R) :
    radical (t-u).natAbs ∣
      ((integralSubsetTrace R.natDegree R).eval (fiberTraceArgument c f t u)).natAbs := by
  by_cases hzero : ((integralSubsetTrace R.natDegree R).eval (fiberTraceArgument c f t u)).natAbs = 0
  · rw [hzero]; exact dvd_zero _
  apply (Nat.radical_dvd_iff hzero).mpr
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp
    (prime_dvd_trace_evaluation P c t u k hf hR hfactor hfiber p hp (Int.natCast_dvd.mpr hd)), hzero⟩

/-- The product assertion of Proposition 2.11 also holds when an evaluation vanishes. -/
theorem trace_evaluation_pair {a b x y : ℤ}
    (ha : radical a.natAbs ∣ x.natAbs) (hb : radical b.natAbs ∣ y.natAbs) :
    radical (a*b).natAbs ∣ (x*y).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact radical_mul_dvd.trans (mul_dvd_mul ha hb)

end Laguerre
