import Laguerre.RungeEffectiveAuxiliary
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Instances

/-!
# Intrinsic arithmetic jets for a Runge auxiliary

The local conditions are imposed in the actual quotient of a discrete
valuation ring by a power of its maximal ideal. Each additional order
contributes exactly the degree of the residue field over `ℚ`; no choice
of a coefficient field or Laurent-series section is required.
-/

namespace Laguerre.RungeEffective

open Polynomial Module IsLocalRing

section LocalDimension

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℚ O] [FiniteDimensional ℚ (ResidueField O)]

/-- The length calculation for arbitrary intrinsic jet order. -/
theorem length_rational_local_jet (k : ℕ) :
    Module.length ℚ (O ⧸ maximalIdeal O ^ k) =
      k * Module.finrank ℚ (ResidueField O) := by
  rw [IsLocalRing.length_restrictScalars ℚ O,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rw [← Module.length_eq_of_surjective (M := ResidueField O)
    (IsLocalRing.residue_surjective (R := ℚ)), Module.length_eq_finrank]

/-- Every finite jet quotient is a finite-dimensional rational vector space. -/
theorem finiteDimensional_local_jet (k : ℕ) :
    FiniteDimensional ℚ (O ⧸ maximalIdeal O ^ k) := by
  have hlen : Module.length ℚ (O ⧸ maximalIdeal O ^ k) ≠ ⊤ := by
    rw [length_rational_local_jet]
    rw [← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  have hfin := Module.length_ne_top_iff.mp hlen
  have : IsNoetherian ℚ (O ⧸ maximalIdeal O ^ k) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  infer_instance

/-- Intrinsic jets have `k*f` rational coordinates, where `f` is the
actual residue degree. -/
theorem finrank_local_jet (k : ℕ) :
    Module.finrank ℚ (O ⧸ maximalIdeal O ^ k) =
      k * Module.finrank ℚ (ResidueField O) := by
  let := finiteDimensional_local_jet O k
  have h := length_rational_local_jet O k
  rw [Module.length_eq_finrank] at h
  exact_mod_cast h

end LocalDimension

section LocalCancellation

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℚ O] [FiniteDimensional ℚ (ResidueField O)]

/-- An integral linear combination in the actual local ring. -/
def localCombination {c : ℕ} (B : Fin c → O) (z : Fin c → ℤ) : O :=
  ∑ j, (z j : O) * B j

/-- Fewer intrinsic jet coordinates than unknowns give a nonzero integral
vector whose combination lies in the stated maximal-ideal power. -/
theorem exists_integral_local_cancellation {c k : ℕ} (B : Fin c → O)
    (hsize : k * Module.finrank ℚ (ResidueField O) < c) :
    ∃ z : Fin c → ℤ, z ≠ 0 ∧ localCombination B z ∈ maximalIdeal O ^ k := by
  let := finiteDimensional_local_jet O k
  let L : (Fin c → ℚ) →ₗ[ℚ] O ⧸ maximalIdeal O ^ k :=
    Fintype.linearCombination ℚ (fun j ↦ Ideal.Quotient.mk _ (B j))
  obtain ⟨z, hz, hker⟩ := exists_nonzero_integer_linear_kernel L (by
    simpa only [finrank_local_jet] using hsize)
  refine ⟨z, hz, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  simpa only [L, Fintype.linearCombination_apply, localCombination,
    map_sum, map_mul, map_intCast, Algebra.smul_def, map_ratCast,
    Rat.cast_intCast] using hker

/-- The local integral representative of a normalized rectangular
monomial, with `c = u^A Y` and `T = u⁻¹`. -/
def normalizedLocalMonomial (u c : O) (A M d : ℕ) : Fin ((M + 1) * d) → O :=
  fun col ↦ let ij := finProdFinEquiv.symm col
    u ^ (M + A * (d - 1) - (ij.1.val + A * ij.2.val)) * c ^ ij.2.val

/-- A strict arithmetic local-degree inequality produces the auxiliary
inside the actual local ring. The conclusion is vanishing modulo
`(u^(N+1))`, not an assumed analytic vanishing condition. -/
theorem exists_integral_local_Runge_auxiliary (u c : O) {A d e : ℕ}
    (hu : Ideal.span {u} = maximalIdeal O ^ e)
    (hdegree : e * Module.finrank ℚ (ResidueField O) < d) :
    let q := e * Module.finrank ℚ (ResidueField O)
    let M := auxiliaryParameterDegree A d q
    let N := M + A * (d - 1)
    ∃ z : Fin ((M + 1) * d) → ℤ,
      rectanglePolynomial M d z ≠ 0 ∧
      (rectanglePolynomial M d z).natDegree < d ∧
      localCombination (normalizedLocalMonomial u c A M d) z ∈ Ideal.span {u ^ (N + 1)} := by
  dsimp only
  let q := e * Module.finrank ℚ (ResidueField O)
  let M := auxiliaryParameterDegree A d q
  let N := M + A * (d - 1)
  have hsize : (e * (N + 1)) * Module.finrank ℚ (ResidueField O) < (M + 1) * d := by
    have h := jet_constraints_lt_unknowns (e := 1) (k := A) (d := d) (q := q)
      (by simpa only [one_mul] using hdegree)
    simpa only [auxiliaryPoleOrder, one_mul, q, M, N,
      Nat.mul_assoc, Nat.mul_left_comm] using h
  obtain ⟨z, hz, hjet⟩ := exists_integral_local_cancellation
    (normalizedLocalMonomial u c A M d) hsize
  have hp := rectanglePolynomial_ne_zero M d z hz
  refine ⟨z, hp, (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
    (rectanglePolynomial_degree_lt M d z), ?_⟩
  change localCombination (normalizedLocalMonomial u c A M d) z ∈
    Ideal.span {u ^ (N + 1)}
  rw [← Ideal.span_singleton_pow, hu, ← pow_mul]
  exact hjet

end LocalCancellation

section FieldValue

variable {O K : Type*} [CommRing O] [Field K]

/-- The intrinsic local combination is the same normalized polynomial
value used in the analytic construction. -/
theorem map_localCombination_normalized (ι : O →+* K) (u c : O)
    (A M d : ℕ) (z : Fin ((M + 1) * d) → ℤ) :
    ι (localCombination (normalizedLocalMonomial u c A M d) z) =
      normalizedAuxiliaryValue 1 A M d z (ι u) (ι c) := by
  simp [localCombination, normalizedLocalMonomial, normalizedAuxiliaryValue,
    mul_assoc]

/-- Vanishing of the normalized auxiliary modulo `u^(N+1)` means that
the actual auxiliary has a zero at the arithmetic infinity point. -/
theorem auxiliary_eq_parameter_mul_regular (ι : O →+* K) (u c : O)
    (b : K) (A M d : ℕ) (z : Fin ((M + 1) * d) → ℤ)
    (hu : ι u ≠ 0) (hc : ι c = (ι u) ^ A * b)
    (hjet : localCombination (normalizedLocalMonomial u c A M d) z ∈
      Ideal.span {u ^ (M + A * (d - 1) + 1)}) :
    ∃ w : O, (rectanglePolynomial M d z).eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom K) (ι u)⁻¹) b =
      ι u * ι w := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hjet
  have h := congrArg ι hw
  rw [map_localCombination_normalized, normalizedAuxiliaryValue_eq _ _ _ _ _ _ _ hu] at h
  have hbc : ((ι u)⁻¹) ^ A * ι c = b := by
    rw [hc, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero A hu), one_mul]
  simp only [one_mul, pow_one, hbc, map_mul, map_pow] at h
  rw [pow_succ] at h
  refine ⟨w, ?_⟩
  exact mul_left_cancel₀ (pow_ne_zero (M + A * (d - 1)) hu)
    (by simpa only [mul_assoc] using h)

end FieldValue

section PoleClearing

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

/-- Every field element has its pole cleared by a power of any element
in the local maximal ideal. -/
theorem exists_local_pole_clearing (u : O) (hu : u ∈ maximalIdeal O) (b : K) :
    ∃ (A : ℕ) (c : O), algebraMap O K c = (algebraMap O K u) ^ A * b := by
  obtain ⟨x, y, hy, hb⟩ := IsFractionRing.div_surjective (A := O) b
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hy0 : y ≠ 0 := by simpa only [mem_nonZeroDivisors_iff_ne_zero] using hy
  obtain ⟨A, hA⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.span {y}) (by simpa using hy0) hϖ
  have hdvd : y ∣ u ^ A := by
    apply Ideal.mem_span_singleton.mp
    rw [hA, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
    exact Ideal.pow_mem_pow hu A
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨A, x * c, ?_⟩
  rw [← hb, ← map_pow, hc, map_mul, map_mul]
  have hyK : algebraMap O K y ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective O K).ne hy0
  field_simp

/-- The intrinsic Runge construction for a field element, including its
pole clearing. A proper arithmetic infinity prime produces a nonzero
integer polynomial of smaller `Y`-degree that vanishes at that prime. -/
theorem exists_local_Runge_polynomial [Algebra ℚ O]
    [FiniteDimensional ℚ (ResidueField O)]
    (u : O) (hu0 : u ≠ 0) (hum : u ∈ maximalIdeal O) (b : K) {d e : ℕ}
    (hu : Ideal.span {u} = maximalIdeal O ^ e)
    (hdegree : e * Module.finrank ℚ (ResidueField O) < d) :
    ∃ P : ℤ[X][X], P ≠ 0 ∧ P.natDegree < d ∧
      ∃ w : O, P.eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom K) (algebraMap O K u)⁻¹) b =
          algebraMap O K u * algebraMap O K w := by
  obtain ⟨A, c, hc⟩ := exists_local_pole_clearing u hum b
  obtain ⟨z, hp, hdeg, hjet⟩ := exists_integral_local_Runge_auxiliary u c
    (A := A) hu hdegree
  have huK : algebraMap O K u ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective O K).ne hu0
  exact ⟨_, hp, hdeg, auxiliary_eq_parameter_mul_regular (algebraMap O K)
    u c b A _ d z huK hc hjet⟩

end PoleClearing

end Laguerre.RungeEffective
