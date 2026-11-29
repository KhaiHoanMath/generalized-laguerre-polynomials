import Laguerre.MultiformSquareCase

/-!
# Removing a variable with a large height

Eliminating one column of an integer coefficient matrix costs at most a
quadratic coefficient bound and a linear amplification of the forms.
The remaining logarithms stay independent. If the removed height exceeds
the geometric-mean scale for the original number of forms, the new
height-product scale does not increase.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix
open scoped Classical

/-- Cross multiplication eliminates the selected column without division. -/
def eliminatedRow {t r : ℕ} (b : Fin (t+1) → Fin (r+1) → ℤ)
    (i₀ : Fin (t+1)) (j₀ : Fin (r+1)) (k : Fin t) : Fin (r+1) → ℤ :=
  fun j => b i₀ j₀*b (i₀.succAbove k) j-b (i₀.succAbove k) j₀*b i₀ j

@[simp] theorem eliminatedRow_pivot {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ) (i₀ : Fin (t+1)) (j₀ : Fin (r+1))
    (k : Fin t) : eliminatedRow b i₀ j₀ k j₀ = 0 := by
  unfold eliminatedRow
  ring

theorem eliminatedRows_independent {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    (i₀ : Fin (t+1)) (j₀ : Fin (r+1)) (hp : b i₀ j₀ ≠ 0) :
    LinearIndependent ℚ (fun k j => (eliminatedRow b i₀ j₀ k j : ℚ)) := by
  let v : ℚ := b i₀ j₀
  have hv : v ≠ 0 := by dsimp [v]; exact_mod_cast hp
  let u : Fin t → Fin (t+1) → ℚ := fun k =>
    Pi.single (i₀.succAbove k) v-Pi.single i₀ (b (i₀.succAbove k) j₀ : ℚ)
  have hucoord (k l : Fin t) : u k (i₀.succAbove l) = if k=l then v else 0 := by
    simp only [u,Pi.sub_apply,Pi.single_apply,Fin.succAbove_ne,↓reduceIte,sub_zero]
    congr 1
    exact propext (Fin.succAbove_right_inj.trans eq_comm)
  have hu : LinearIndependent ℚ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg k
    have hh := congrFun hg (i₀.succAbove k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hucoord,Pi.zero_apply,
      mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    exact (mul_eq_zero.mp hh).resolve_right hv
  let φ := Fintype.linearCombination ℚ (fun i j => (b i j : ℚ))
  have hφ : φ.ker = ⊥ := by
    apply (LinearMap.ker_eq_bot').mpr
    intro g hg
    exact funext (Fintype.linearIndependent_iff.mp hb g hg)
  have hh := hu.map' φ hφ
  have hmap (k : Fin t) : φ (u k) = fun j => (eliminatedRow b i₀ j₀ k j : ℚ) := by
    change (Fintype.linearCombination ℚ (fun i j => (b i j : ℚ)))
      (Pi.single (i₀.succAbove k) v-Pi.single i₀ (b (i₀.succAbove k) j₀ : ℚ)) = _
    rw [map_sub,Fintype.linearCombination_apply_single,Fintype.linearCombination_apply_single]
    ext j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eliminatedRow,Int.cast_sub,Int.cast_mul,v]
  convert hh using 1
  · funext k
    exact (hmap k).symm
  all_goals rfl

/-- Removing a coordinate on which every row vanishes preserves independence. -/
theorem independent_remove_zero_column {t r : ℕ}
    (b : Fin t → Fin (r+1) → ℚ) (hb : LinearIndependent ℚ b)
    (j₀ : Fin (r+1)) (hz : ∀ i, b i j₀ = 0) :
    LinearIndependent ℚ (fun i j => b i (j₀.succAbove j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  apply Fintype.linearIndependent_iff.mp hb g ?_ i
  ext j
  by_cases hj : j = j₀
  · subst j
    simp [hz]
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
    subst j
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun hg k

theorem eliminatedRows_delete_independent {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    (i₀ : Fin (t+1)) (j₀ : Fin (r+1)) (hp : b i₀ j₀ ≠ 0) :
    LinearIndependent ℚ
      (fun k j => (eliminatedRow b i₀ j₀ k (j₀.succAbove j) : ℚ)) := by
  exact independent_remove_zero_column _ (eliminatedRows_independent b hb i₀ j₀ hp)
    j₀ (by intro k; simp)

theorem eliminatedRow_bound {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j, |(b i j : ℝ)| ≤ B)
    (i₀ : Fin (t+1)) (j₀ : Fin (r+1)) (k : Fin t) (j : Fin (r+1)) :
    |(eliminatedRow b i₀ j₀ k j : ℝ)| ≤ 2*B^2 := by
  simp only [eliminatedRow,Int.cast_sub,Int.cast_mul]
  calc
    _ ≤ |(b i₀ j₀ : ℝ)*(b (i₀.succAbove k) j : ℝ)|+
        |(b (i₀.succAbove k) j₀ : ℝ)*(b i₀ j : ℝ)| := abs_sub _ _
    _ ≤ B*B+B*B := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) hB)
        (mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) hB)
    _ = _ := by ring

theorem eliminatedRow_form {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ) (x : Fin (r+1) → ℝ)
    (i₀ : Fin (t+1)) (j₀ : Fin (r+1)) (k : Fin t) :
    (∑ j : Fin r,(eliminatedRow b i₀ j₀ k (j₀.succAbove j) : ℝ)*x (j₀.succAbove j)) =
      (b i₀ j₀ : ℝ)*(∑ j,(b (i₀.succAbove k) j : ℝ)*x j)-
        (b (i₀.succAbove k) j₀ : ℝ)*(∑ j,(b i₀ j : ℝ)*x j) := by
  have hsum : (∑ j,(eliminatedRow b i₀ j₀ k j : ℝ)*x j) =
      ∑ j : Fin r,(eliminatedRow b i₀ j₀ k (j₀.succAbove j) : ℝ)*x (j₀.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [eliminatedRow_pivot,Int.cast_zero,zero_mul,zero_add]
  rw [←hsum]
  simp only [eliminatedRow,Int.cast_sub,Int.cast_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,
    ←Finset.mul_sum]

theorem eliminatedRow_form_bound {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ) (x : Fin (r+1) → ℝ) {B δ : ℝ}
    (hB : 0 ≤ B) (_hδ : 0 ≤ δ) (hb : ∀ i j, |(b i j : ℝ)| ≤ B)
    (hsmall : ∀ i, |∑ j,(b i j : ℝ)*x j| ≤ δ)
    (i₀ : Fin (t+1)) (j₀ : Fin (r+1)) (k : Fin t) :
    |∑ j : Fin r,(eliminatedRow b i₀ j₀ k (j₀.succAbove j) : ℝ)*x (j₀.succAbove j)| ≤
      2*B*δ := by
  rw [eliminatedRow_form]
  calc
    _ ≤ |(b i₀ j₀ : ℝ)*(∑ j,(b (i₀.succAbove k) j : ℝ)*x j)|+
        |(b (i₀.succAbove k) j₀ : ℝ)*(∑ j,(b i₀ j : ℝ)*x j)| := abs_sub _ _
    _ ≤ B*δ+B*δ := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (hb _ _) (hsmall _) (abs_nonneg _) hB)
        (mul_le_mul (hb _ _) (hsmall _) (abs_nonneg _) hB)
    _ = _ := by ring

/-- One may always remove a column and retain one fewer independent
integer forms, with bounds valid even when the removed column is zero. -/
theorem exists_integer_column_reduction {t r : ℕ}
    (b : Fin (t+1) → Fin (r+1) → ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    {B : ℝ} (hB : 1 ≤ B) (hcoeff : ∀ i j, |(b i j : ℝ)| ≤ B)
    (j₀ : Fin (r+1)) :
    ∃ c : Fin t → Fin r → ℤ,
      LinearIndependent ℚ (fun i j => (c i j : ℚ)) ∧
      (∀ i j, |(c i j : ℝ)| ≤ 2*B^2) ∧
      (∀ (x : Fin (r+1) → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |∑ j,(b i j : ℝ)*x j| ≤ δ) →
        ∀ i, |∑ j,(c i j : ℝ)*x (j₀.succAbove j)| ≤ 2*B*δ) := by
  by_cases hz : ∀ i, b i j₀ = 0
  · let i₀ : Fin (t+1) := 0
    let c : Fin t → Fin r → ℤ := fun i j => b (i₀.succAbove i) (j₀.succAbove j)
    have hi := hb.comp i₀.succAbove Fin.succAbove_right_injective
    have hli : LinearIndependent ℚ (fun i j => (c i j : ℚ)) := by
      exact independent_remove_zero_column _ hi j₀ (by intro i; simp [hz])
    refine ⟨c,hli,?_,?_⟩
    · intro i j
      exact (hcoeff _ _).trans (by nlinarith)
    · intro x δ hδ hsmall i
      have he : (∑ j,(b (i₀.succAbove i) j : ℝ)*x j) =
          ∑ j,(c i j : ℝ)*x (j₀.succAbove j) := by
        rw [Fin.sum_univ_succAbove _ j₀]
        simp only [hz,Int.cast_zero,zero_mul,zero_add,c]
      rw [←he]
      exact (hsmall _).trans (by nlinarith)
  · obtain ⟨i₀,hp⟩ := not_forall.mp hz
    refine ⟨fun k j => eliminatedRow b i₀ j₀ k (j₀.succAbove j),
      eliminatedRows_delete_independent b hb i₀ j₀ hp,?_,?_⟩
    · intro i j
      exact eliminatedRow_bound b (by linarith) hcoeff i₀ j₀ i _
    · intro x δ hδ hsmall i
      exact eliminatedRow_form_bound b x (by linarith) hδ hcoeff hsmall i₀ j₀ i

theorem logarithms_independent_remove_column {r : ℕ} (a : Fin (r+1) → ℚ)
    (ha : LinearIndependent ℚ (fun j => Real.log (a j : ℝ))) (j₀ : Fin (r+1)) :
    LinearIndependent ℚ (fun j => Real.log (a (j₀.succAbove j) : ℝ)) :=
  ha.comp j₀.succAbove Fin.succAbove_right_injective

/-- Removing a height at least the old product scale compensates exactly
for reducing the number of forms by one. -/
theorem geometric_mean_remove_large_height {t r : ℕ} (ht : 1 ≤ t)
    (A : Fin (r+1) → ℝ) (hA : ∀ j, 0 < A j) (j₀ : Fin (r+1))
    (hlarge : (∏ j,A j)^(1/((t+1 : ℕ) : ℝ)) ≤ A j₀) :
    (∏ j : Fin r,A (j₀.succAbove j))^(1/(t : ℝ)) ≤
      (∏ j,A j)^(1/((t+1 : ℕ) : ℝ)) := by
  let R : ℝ := (∏ j,A j)^(1/((t+1 : ℕ) : ℝ))
  let Ω' : ℝ := ∏ j : Fin r,A (j₀.succAbove j)
  have hR : 0 < R := Real.rpow_pos_of_pos (Finset.prod_pos (fun j _ => hA j)) _
  have hΩ' : 0 < Ω' := Finset.prod_pos (fun j _ => hA _)
  have hpow : R^(t+1) = ∏ j,A j := by
    simpa only [R,one_div] using
      Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun j _ => (hA j).le))
        (by omega : t+1 ≠ 0)
  have hprod : A j₀*Ω' = R^(t+1) := by
    rw [hpow,Fin.prod_univ_succAbove _ j₀]
  have hle : Ω' ≤ R^t := by
    apply le_of_mul_le_mul_left (a := R) _ hR
    calc
      R*Ω' ≤ A j₀*Ω' := mul_le_mul_of_nonneg_right hlarge hΩ'.le
      _ = R*R^t := by rw [hprod,pow_succ]; ring
  have hh := Real.rpow_le_rpow hΩ'.le hle (by positivity : 0 ≤ (1/(t : ℝ)))
  change Ω'^(1/(t : ℝ)) ≤ R
  simpa only [one_div,Real.pow_rpow_inv_natCast hR.le (by omega : t ≠ 0)] using hh

end Laguerre.Multiform
