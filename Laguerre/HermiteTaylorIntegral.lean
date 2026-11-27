import Laguerre.HermiteRootDenominators

/-!
# One integral polynomial for all actual branch coefficients

The product of the complex root coordinates provides a coefficient ring
in which the root equation and the inverse-derivative certificate hold
simultaneously. Applying the proved implicit-denominator theorem in that
ring yields one integer polynomial that represents a Taylor coefficient
at every Hermite root in the selected family. Reduction by the monic
Hermite polynomial preserves integrality and gives degree below `n`.
-/

noncomputable section
namespace Laguerre
open Polynomial PowerSeries
open scoped PowerSeries

variable {ι : Type*} {n : ℕ} {z : ι→ℂ}

private def simultaneousHermiteSeries (f : ∀i,HermiteDiskBranch n (z i)) : (ι→ℂ)⟦X⟧ :=
  PowerSeries.mk (fun k i => PowerSeries.coeff k (f i).formalSeries)

private theorem map_simultaneousHermiteSeries (f : ∀i,HermiteDiskBranch n (z i)) (i : ι) :
    PowerSeries.map (Pi.evalRingHom (fun _ : ι => ℂ) i) (simultaneousHermiteSeries f)=
      (f i).formalSeries := by
  ext k
  simp [simultaneousHermiteSeries]

private theorem aeval_pi_apply (p : ℤ[X]) (i : ι) :
    (aeval z p) i=aeval (z i) p := by
  change (Pi.evalRingHom (fun _ : ι => ℂ) i) (aeval z p)=_
  simp only [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,map_sum,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

/-- One integral representative works at all actual branch coordinates.
The denominator is uniform in the power `j`, as required for monomial
columns of the interpolation matrix. -/
theorem exists_integral_hermite_power_coefficient_polynomial
    (hz : ∀i,Hermite.hermiteValue (z i) n=0)
    (f : ∀i,HermiteDiskBranch n (z i)) (j k : ℕ) :
    ∃P : ℤ[X],∀i,aeval (z i) P=
      (n.factorial:ℂ)^(2*k)*(f i).powerCoefficient j k := by
  let F := simultaneousHermiteSeries f
  let φ : ℤ[X]→+*(ι→ℂ) := (aeval z).toRingHom
  let S : Subring (ι→ℂ) := φ.range
  have hzS : z∈S := ⟨Polynomial.X,Polynomial.aeval_X z⟩
  have hz₀ : aeval z (Hermite.hermite n)=0 := by
    funext i
    simpa only [aeval_pi_apply,Hermite.hermiteValue,Pi.zero_apply] using! hz i
  have hF₀ : PowerSeries.constantCoeff F=z := by
    funext i
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change (PowerSeries.coeff 0 (simultaneousHermiteSeries f)) i=z i
    rw [simultaneousHermiteSeries,PowerSeries.coeff_mk]
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (f i).constantCoeff_formalSeries
  have hF : scaledHermiteValue n F PowerSeries.X=0 := by
    apply PowerSeries.ext
    intro ℓ
    funext i
    have hi : PowerSeries.map (Pi.evalRingHom (fun _ : ι => ℂ) i)
        (scaledHermiteValue n F PowerSeries.X)=0 := by
      rw [map_scaledHermiteValue,PowerSeries.map_X,map_simultaneousHermiteSeries,
        (f i).formalSeries_isRoot]
    have hc := congrArg (PowerSeries.coeff ℓ) hi
    simpa only [PowerSeries.coeff_map,map_zero,Pi.zero_apply] using! hc
  have hm := hermite_formal_power_coefficient_denominator S hzS hz₀ hF₀ hF j k
  obtain ⟨P,hP⟩ := RingHom.mem_range.mp hm
  refine ⟨P,?_⟩
  intro i
  have he := congrFun hP i
  change (aeval z P) i=(n.factorial:ℂ)^(2*k)*(PowerSeries.coeff k (F^j)) i at he
  rw [aeval_pi_apply] at he
  have hcoef : (PowerSeries.coeff k (F^j)) i=(f i).powerCoefficient j k := by
    change (Pi.evalRingHom (fun _ : ι => ℂ) i) (PowerSeries.coeff k (F^j))=_
    rw [←PowerSeries.coeff_map,map_pow,map_simultaneousHermiteSeries,
      (f i).formalSeries_power_coefficient]
  rwa [hcoef] at he

/-- The common integral representative can be chosen with degree below
the Hermite degree. This is a genuine coefficient-lattice result for
the actual analytic branches, independent of interpolation rank. -/
theorem exists_integral_hermite_power_coefficient_remainder (hn : 0<n)
    (hz : ∀i,Hermite.hermiteValue (z i) n=0)
    (f : ∀i,HermiteDiskBranch n (z i)) (j k : ℕ) :
    ∃P : ℤ[X],P.natDegree<n ∧ ∀i,aeval (z i) P=
      (n.factorial:ℂ)^(2*k)*(f i).powerCoefficient j k := by
  obtain ⟨P,hP⟩ := exists_integral_hermite_power_coefficient_polynomial hz f j k
  have hmon := (Hermite.hermite_monic_and_degree n).1
  have hdeg := (Hermite.hermite_monic_and_degree n).2
  have hne : Hermite.hermite n≠1 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [hdeg,Polynomial.natDegree_one] at hh
    omega
  refine ⟨P %ₘ Hermite.hermite n,?_,?_⟩
  · simpa only [hdeg] using Polynomial.natDegree_modByMonic_lt P hmon hne
  · intro i
    rw [Polynomial.aeval_modByMonic_eq_self_of_root (hz i)]
    exact hP i

end Laguerre
