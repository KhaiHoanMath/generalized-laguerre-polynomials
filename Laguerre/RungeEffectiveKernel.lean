import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# An executable integral kernel for the Runge jet equations

A rectangular integer matrix with fewer rows than columns has a nonzero
integral kernel vector. The mathematical existence proof uses the determinant
criterion after adjoining zero rows. The selected vector is then obtained by
an exhaustive search through the standard encoding of integer vectors.

Thus the definition contains no choice of an algebraic or analytic witness:
it is an executable search, whose termination follows from linear algebra.
The search is deliberately a correctness construction, not an efficient
implementation of integer linear algebra.
-/

namespace Laguerre.RungeEffective

open Matrix

/-- Homogeneous integer equations with more unknowns than equations have
a nonzero integral solution. -/
theorem exists_nonzero_integral_kernel {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (hrc : r < c) : ∃ v : Fin c → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  let B : Matrix (Fin c) (Fin c) ℤ :=
    fun i j ↦ if hi : i.val < r then A ⟨i.val, hi⟩ j else 0
  have hdet : B.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨r, hrc⟩
    intro j
    simp [B]
  obtain ⟨v, hv, hB⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  funext i
  have h := congrFun hB ⟨i.val, lt_trans i.isLt hrc⟩
  simpa [B, Matrix.mulVec, dotProduct, i.isLt] using h

/-- A decidable certificate checked by the search for an integer kernel. -/
def kernelCodeValid {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (code : ℕ) : Prop :=
  match Encodable.decode (α := Fin c → ℤ) code with
  | none => False
  | some v => v ≠ 0 ∧ A *ᵥ v = 0

instance {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (code : ℕ) :
    Decidable (kernelCodeValid A code) := by
  unfold kernelCodeValid
  split <;> infer_instance

theorem exists_valid_kernelCode {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (hrc : r < c) : ∃ code, kernelCodeValid A code := by
  obtain ⟨v, hv, hAv⟩ := exists_nonzero_integral_kernel A hrc
  refine ⟨Encodable.encode v, ?_⟩
  simpa [kernelCodeValid] using And.intro hv hAv

/-- The first encoding of a nonzero integral kernel vector. -/
def integralKernelCode {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (hrc : r < c) : ℕ :=
  Nat.find (exists_valid_kernelCode A hrc)

/-- An executable nonzero integral kernel vector. -/
def integralKernelVector {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (hrc : r < c) :
    Fin c → ℤ :=
  (Encodable.decode (α := Fin c → ℤ) (integralKernelCode A hrc)).getD 0

theorem integralKernelVector_spec {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (hrc : r < c) :
    integralKernelVector A hrc ≠ 0 ∧ A *ᵥ integralKernelVector A hrc = 0 := by
  have h := Nat.find_spec (exists_valid_kernelCode A hrc)
  change kernelCodeValid A (integralKernelCode A hrc) at h
  unfold kernelCodeValid at h
  unfold integralKernelVector
  split at h <;> simp_all

/-- Clear a row's rational denominators by multiplying by their product.
The omitted-factor formula avoids division in the integer matrix. -/
def clearRowDenominators {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r) (Fin c) ℤ :=
  fun i j ↦ (A i j).num * ∏ k ∈ Finset.univ.erase j, ((A i k).den : ℤ)

theorem cast_clearRowDenominators {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ)
    (i : Fin r) (j : Fin c) :
    (clearRowDenominators A i j : ℚ) =
      (∏ k : Fin c, ((A i k).den : ℚ)) * A i j := by
  have hnum : ((A i j).num : ℚ) = A i j * (A i j).den := by
    exact (div_eq_iff (by exact_mod_cast (A i j).den_ne_zero)).mp (A i j).num_div_den
  simp only [clearRowDenominators, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
  rw [hnum, mul_assoc, Finset.mul_prod_erase Finset.univ
    (fun k : Fin c ↦ ((A i k).den : ℚ)) (Finset.mem_univ j), mul_comm]

theorem rational_kernel_of_cleared_kernel {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (v : Fin c → ℤ)
    (h : clearRowDenominators A *ᵥ v = 0) :
    A *ᵥ (fun j ↦ (v j : ℚ)) = 0 := by
  funext i
  have hi := congrArg (fun w : Fin r → ℤ ↦ (w i : ℚ)) h
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
    cast_clearRowDenominators, Pi.zero_apply, Int.cast_zero] at hi
  have hd : (∏ k : Fin c, ((A i k).den : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact_mod_cast (A i k).den_ne_zero
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  apply (mul_eq_zero.mp (show (∏ k : Fin c, ((A i k).den : ℚ)) *
      (∑ j, A i j * (v j : ℚ)) = 0 by
        simpa only [Finset.mul_sum, mul_assoc] using hi)).resolve_left hd

/-- An executable integral solution of a rational homogeneous system. -/
def rationalIntegralKernelVector {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ)
    (hrc : r < c) : Fin c → ℤ :=
  integralKernelVector (clearRowDenominators A) hrc

theorem rationalIntegralKernelVector_spec {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ)
    (hrc : r < c) :
    rationalIntegralKernelVector A hrc ≠ 0 ∧
      A *ᵥ (fun j ↦ (rationalIntegralKernelVector A hrc j : ℚ)) = 0 := by
  obtain ⟨hne, hker⟩ := integralKernelVector_spec (clearRowDenominators A) hrc
  exact ⟨hne, rational_kernel_of_cleared_kernel A _ hker⟩

/-- Clear denominators of an actual rational vector. -/
def clearVectorDenominators {c : ℕ} (v : Fin c → ℚ) : Fin c → ℤ :=
  clearRowDenominators (fun _ : Fin 1 ↦ v) 0

theorem cast_clearVectorDenominators {c : ℕ} (v : Fin c → ℚ) :
    (fun j ↦ (clearVectorDenominators v j : ℚ)) =
      (∏ j, (v j).den : ℚ) • v := by
  funext j
  exact cast_clearRowDenominators (fun _ : Fin 1 ↦ v) 0 j

/-- A finite-dimensional rational linear map with fewer target dimensions
than unknowns has a nonzero integral kernel vector. This formulation also
applies when arithmetic symmetry restricts the coefficient spaces. -/
theorem exists_nonzero_integer_linear_kernel {c : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L : (Fin c → ℚ) →ₗ[ℚ] V) (hdim : Module.finrank ℚ V < c) :
    ∃ z : Fin c → ℤ, z ≠ 0 ∧ L (fun j ↦ (z j : ℚ)) = 0 := by
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdim)
  obtain ⟨v, hvL, hv⟩ := (Submodule.ne_bot_iff _).mp hker
  have hD : (∏ j, (v j).den : ℚ) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (v j).den_ne_zero
  refine ⟨clearVectorDenominators v, ?_, ?_⟩
  · intro hz
    have hmul : (∏ j, (v j).den : ℚ) • v = 0 := by
      rw [← cast_clearVectorDenominators, hz]
      simp
      rfl
    exact hv ((smul_eq_zero.mp hmul).resolve_left hD)
  · rw [cast_clearVectorDenominators, map_smul, LinearMap.mem_ker.mp hvL, smul_zero]

end Laguerre.RungeEffective
