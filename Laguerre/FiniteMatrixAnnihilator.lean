import Laguerre.JetTraceDuality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Annihilator criteria for rectangular finite matrices -/

noncomputable section
namespace Laguerre.JetDuality
open Matrix Finset
open scoped Classical

theorem linearForm_eq_sum {K ι : Type*} [Field K] [Fintype ι]
    (f : Module.Dual K (ι→K)) (x : ι→K) :
    f x=∑i,x i*f (Pi.single i 1) := by
  conv_lhs => rw [←(Pi.basisFun K ι).sum_repr x]
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul]

/-- Surjectivity of a rectangular matrix is equivalent to having no
nonzero left annihilator. -/
theorem mulVec_surjective_iff_transpose_kernel {K ι κ : Type*}
    [Field K] [Fintype ι] [Fintype κ] (A : Matrix ι κ K) :
    Function.Surjective A.mulVec ↔ ∀x,A.transpose.mulVec x=0→x=0 := by
  constructor
  · intro h x hx
    funext i
    obtain ⟨y,hy⟩ := h (Pi.single i 1)
    have hh : dotProduct x (A.mulVec y)=0 := by
      rw [dotProduct_mulVec,←Matrix.mulVec_transpose,hx]
      simp
    rw [hy] at hh
    simpa using hh
  · intro h
    change Function.Surjective A.mulVecLin
    apply LinearMap.dualMap_injective_iff.mp
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    let x : ι→K := fun i=>f (Pi.single i 1)
    have hx : A.transpose.mulVec x=0 := by
      funext j
      have hh := congrArg (fun g : Module.Dual K (κ→K)=>g (Pi.single j 1)) hf
      change f (A.mulVec (Pi.single j 1))=0 at hh
      rw [Matrix.mulVec_single_one,linearForm_eq_sum] at hh
      exact hh
    have hx₀ := h x hx
    apply LinearMap.ext
    intro v
    rw [linearForm_eq_sum]
    change (∑i,v i*x i)=0
    simp [hx₀]

/-- Full row rank descends along an injective coefficient homomorphism
between fields. This lets a complex proof certify the rational matrix. -/
theorem mulVec_surjective_of_map {K L ι κ : Type*}
    [Field K] [Field L] [Fintype ι] [Fintype κ]
    (φ : K→+*L) (A : Matrix ι κ K)
    (h : Function.Surjective (A.map φ).mulVec) : Function.Surjective A.mulVec := by
  rw [mulVec_surjective_iff_transpose_kernel] at h ⊢
  intro x hx
  have hx' : (A.map φ).transpose.mulVec (fun i=>φ (x i))=0 := by
    funext j
    have hh := congrArg φ (congrFun hx j)
    simpa [Matrix.mulVec,dotProduct] using hh
  have hz := h _ hx'
  funext i
  exact φ.injective (by simpa using congrFun hz i)

/-- A full coefficient annihilator supported on selected rows is the
same as an annihilator of the row-restricted matrix. -/
theorem rowRestriction_surjective_of_annihilator {K ι κ : Type*}
    [Field K] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) (p : ι→Prop) [DecidablePred p]
    (h : ∀x,A.transpose.mulVec x=0→(∀i,¬p i→x i=0)→x=0) :
    Function.Surjective (A.submatrix (fun i : {i // p i}=>i.val) id).mulVec := by
  rw [mulVec_surjective_iff_transpose_kernel]
  intro x hx
  let y : ι→K := fun i=>if hi : p i then x ⟨i,hi⟩ else 0
  have hy : A.transpose.mulVec y=0 := by
    funext j
    change (∑i,A i j*y i)=0
    rw [Finset.sum_congr_set {i | p i} (fun i=>A i j*y i)
      (fun i : {i // p i}=>A i.val j*x i)
      (by intro i hi; change p i at hi; simp [y,hi])
      (by intro i hi; change ¬p i at hi; simp [y,hi])]
    exact congrFun hx j
  have hy₀ := h y hy (by intro i hi; simp [y,hi])
  funext i
  have hh := congrFun hy₀ i.val
  simpa [y,i.property] using hh

/-- A surjective column restriction remains surjective after restoring
the other columns. Rows may be reindexed by any equivalence. -/
theorem mulVec_surjective_of_equiv_submatrix {K ι ι' κ κ' : Type*}
    [Field K] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (A : Matrix ι κ K) (e : ι'≃ι) (c : κ'→κ)
    (h : Function.Surjective (A.submatrix e c).mulVec) :
    Function.Surjective A.mulVec := by
  rw [mulVec_surjective_iff_transpose_kernel] at h ⊢
  intro x hx
  have hh : (A.submatrix e c).transpose.mulVec (fun i=>x (e i))=0 := by
    funext j
    change (∑i,A (e i) (c j)*x (e i))=0
    rw [e.sum_comp (fun i=>A i (c j)*x i)]
    exact congrFun hx (c j)
  have hz := h _ hh
  funext i
  simpa using congrFun hz (e.symm i)

end Laguerre.JetDuality
