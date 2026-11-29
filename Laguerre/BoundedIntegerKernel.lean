import Laguerre.IntegerKernelProjection

/-!
# A bounded integral basis of a rational matrix kernel

Selecting independent rows preserves the entry bound of an integer matrix.
Cramer's rule then gives independent integer kernel vectors indexed by the
nullity, with coefficients bounded by the usual determinant estimate.
These vectors span the entire rational kernel, including the cases of
zero rank and zero nullity.
-/

noncomputable section
namespace Laguerre.IntegerKernel
open Finset Matrix Module
open scoped Classical

/-- A linear functional vanishing on a finite family vanishes on its span. -/
theorem dotProduct_eq_zero_of_mem_span {K : Type*} [Field K] {m n : ℕ}
    (c : Fin m → Fin n → K) (v : Fin n → K)
    (hc : ∀ i, c i ⬝ᵥ v = 0) (x : Fin n → K)
    (hx : x ∈ Submodule.span K (Set.range c)) : x ⬝ᵥ v = 0 := by
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  rw [sum_dotProduct]
  simp only [smul_dotProduct, hc, smul_zero, Finset.sum_const_zero]

/-- The free coordinates reconstruct every kernel vector over any
characteristic-zero field. -/
theorem kernel_eq_sum_directions {K : Type*} [Field K] [CharZero K] {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (hp : Function.Injective p) (hD : (minor b p).det ≠ 0)
    (x : Fin r → K) (hx : (b.map (Int.castRingHom K)) *ᵥ x = 0) :
    x = ∑ j : {j : Fin r // j ∉ Set.range p},
      (x j.val / ((minor b p).det : K)) •
        (fun k => (direction b p j.val k : K)) := by
  have hd : ((minor b p).det : K) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hm : (minor (b.map (Int.castRingHom K)) p).det ≠ 0 := by
    change ((minor b p).map (Int.castRingHom K)).det ≠ 0
    have hmap := ((Int.castRingHom K).map_det (minor b p)).symm
    exact hmap ▸ hd
  apply kernel_eq_of_free_eq (b.map (Int.castRingHom K)) p hp hm _ _ hx
  · rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, direction_mem_kernel_map, smul_zero,
      Finset.sum_const_zero]
  · intro k hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm (j : {j : Fin r // j ∉ Set.range p}) :
        x j.val / ((minor b p).det : K) * (direction b p j.val k : K) =
          if j = ⟨k,hk⟩ then x k else 0 := by
      rw [direction_free b p j.val k hk]
      by_cases hj : j = ⟨k,hk⟩
      · subst j
        simp [hd]
      · have hkj : k ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp [hj,hkj]
    simp_rw [hterm]
    simp

/-- Every integral matrix has a full rational-kernel basis consisting
of integer vectors with the determinant bound at its actual rank. -/
theorem exists_bounded_integer_kernel_basis {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hN : ∀ i j, |(N i j : ℝ)| ≤ H) :
    ∃ γ : Fin (n - (N.map (Int.castRingHom ℚ)).rank) → Fin n → ℤ,
      LinearIndependent ℚ (fun k j => (γ k j : ℚ)) ∧
      (∀ k, N *ᵥ γ k = 0) ∧
      (∀ k j, |(γ k j : ℝ)| ≤
        (((N.map (Int.castRingHom ℚ)).rank).factorial : ℝ) *
          H ^ (N.map (Int.castRingHom ℚ)).rank) ∧
      (∀ x : Fin n → ℚ, (N.map (Int.castRingHom ℚ)) *ᵥ x = 0 →
        x ∈ Submodule.span ℚ (Set.range (fun k j => (γ k j : ℚ)))) := by
  let v : Fin m → Fin n → ℚ := fun i j => (N i j : ℚ)
  obtain ⟨ℓ,a,_ha,_hℓ,hind,hspan⟩ := exists_fin_subfamily_basis v
  have hrank : (N.map (Int.castRingHom ℚ)).rank = ℓ := by
    rw [Matrix.rank_eq_finrank_span_row]
    change finrank ℚ (Submodule.span ℚ (Set.range v)) = ℓ
    rw [←hspan]
    simpa only [Set.finrank,Fintype.card_fin] using
      (linearIndependent_iff_card_eq_finrank_span.mp hind).symm
  rw [hrank]
  let b : Matrix (Fin ℓ) (Fin n) ℤ := fun i j => N (a i) j
  have hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)) := hind
  obtain ⟨p,hp,hD⟩ := exists_pivot_minor b hb
  let e : Fin (n-ℓ) ≃ {j : Fin n // j ∉ Set.range p} :=
    (Fintype.equivFinOfCardEq (card_free_columns p hp)).symm
  let γ : Fin (n-ℓ) → Fin n → ℤ := fun k => direction b p (e k).val
  refine ⟨γ,?_,?_,?_,?_⟩
  · exact (directions_linearIndependent (K:=ℚ) b p hD).comp e e.injective
  · intro k
    have hk : ∀ i, (v (a i)) ⬝ᵥ (fun j => (γ k j : ℚ)) = 0 := by
      intro i
      exact congrFun (direction_mem_kernel_map (R:=ℚ) b p (e k).val) i
    ext i
    have hi : v i ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    have hz := dotProduct_eq_zero_of_mem_span (v ∘ a) _ hk (v i) hi
    change ∑ j, N i j * γ k j = 0
    change ∑ j, (N i j : ℚ) * (γ k j : ℚ) = 0 at hz
    exact_mod_cast hz
  · intro k j
    exact direction_bound b p hp hH (fun i j => hN (a i) j)
      (e k).val (e k).property j
  · intro x hx
    have hbx : (b.map (Int.castRingHom ℚ)) *ᵥ x = 0 := by
      ext i
      exact congrFun hx (a i)
    rw [kernel_eq_sum_directions b p hp hD x hbx]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨e.symm j,?_⟩
    simp only [γ,Equiv.apply_symm_apply]

end Laguerre.IntegerKernel
