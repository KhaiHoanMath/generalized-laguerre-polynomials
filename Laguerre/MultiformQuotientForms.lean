import Laguerre.BoundedIntegerKernel
import Laguerre.MultiformKernelRank

/-!
# Bounded logarithmic forms on a character quotient

The annihilator of the restriction of a character matrix has an integral
basis with explicit coefficient bounds. Lifting these rows through the
character matrix gives rows annihilating the original kernel directions.
Cramer's rule expresses each lifted row in the original row space with
one common nonzero integer denominator. Consequently small original
forms give small quotient forms, with an explicit polynomial loss.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module
open scoped Classical

/-- The original-coordinate row represented by a character coefficient row. -/
def characterCombination {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ)
    (γ : Fin ρ → ℤ) : Fin r → ℤ := fun i => ∑ j, γ j * M j i

theorem characterCombination_bound {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ)
    (γ : Fin ρ → ℤ) {G V : ℝ} (hG : 0 ≤ G)
    (hγ : ∀ j, |(γ j : ℝ)| ≤ G) (hM : ∀ j i, |(M j i : ℝ)| ≤ V)
    (i : Fin r) : |(characterCombination M γ i : ℝ)| ≤ (ρ : ℝ)*G*V := by
  simp only [characterCombination,Int.cast_sum,Int.cast_mul]
  calc
    _ ≤ ∑ j, |(γ j : ℝ) * (M j i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin ρ, G*V := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hγ j) (hM j i) (abs_nonneg _) hG
    _ = _ := by simp; ring

/-- Independent character rows preserve independence of coefficient rows. -/
theorem characterCombination_linearIndependent {r ρ d : ℕ}
    (M : Fin ρ → Fin r → ℤ) (γ : Fin d → Fin ρ → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (hγ : LinearIndependent ℚ (fun a j => (γ a j : ℚ))) :
    LinearIndependent ℚ (fun a i => (characterCombination M (γ a) i : ℚ)) := by
  let A : Matrix (Fin ρ) (Fin r) ℚ := fun j i => (M j i : ℚ)
  have hinj : Function.Injective A.vecMul := Matrix.vecMul_injective_iff.mpr hM
  have hh := hγ.map' A.vecMulLinear ((LinearMap.ker_eq_bot).mpr hinj)
  have heq : (fun a i => (characterCombination M (γ a) i : ℚ)) =
      A.vecMulLinear ∘ (fun a j => (γ a j : ℚ)) := by
    funext a i
    change ((∑ j, γ a j * M j i : ℤ) : ℚ) = _
    simp only [Int.cast_sum,Int.cast_mul]
    rfl
  rw [heq]
  exact hh

theorem restrictionInt_bound {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) {W V : ℝ} (hV : 0 ≤ V)
    (hc : ∀ k i, |(c k i : ℝ)| ≤ W) (hM : ∀ j i, |(M j i : ℝ)| ≤ V)
    (j : Fin ρ) (k : Fin q) :
    |(restrictionInt c M j k : ℝ)| ≤ (r : ℝ)*W*V := by
  simp only [restrictionInt,Int.cast_sum,Int.cast_mul]
  calc
    _ ≤ ∑ i, |(M j i : ℝ) * (c k i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, V*W := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hM j i) (hc k i) (abs_nonneg _) hV
    _ = _ := by simp; ring

theorem restrictionTranspose_rank {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) :
    (((restrictionInt c M).transpose).map (Int.castRingHom ℚ)).rank =
      (restriction c M).rank := by
  change (((restrictionInt c M).map (Int.castRingHom ℚ)).transpose).rank = _
  rw [Matrix.rank_transpose,←rank_int_complex_eq_rat,restrictionInt_map]

/-- A bounded integral basis of the quotient forms, indexed by the
actual character-rank deficit. -/
theorem exists_bounded_restriction_kernel {r q ρ : ℕ}
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    {W V : ℝ} (hV : 0 ≤ V)
    (hc : ∀ k i, |(c k i : ℝ)| ≤ W) (hM : ∀ j i, |(M j i : ℝ)| ≤ V) :
    ∃ γ : Fin (ρ-(restriction c M).rank) → Fin ρ → ℤ,
      LinearIndependent ℚ (fun a j => (γ a j : ℚ)) ∧
      (∀ a k, ∑ j, γ a j * restrictionInt c M j k = 0) ∧
      (∀ a j, |(γ a j : ℝ)| ≤ ((restriction c M).rank.factorial : ℝ) *
        (max 1 ((r : ℝ)*W*V)) ^ (restriction c M).rank) := by
  let H : ℝ := max 1 ((r : ℝ)*W*V)
  have hh :=
    IntegerKernel.exists_bounded_integer_kernel_basis (restrictionInt c M).transpose
      (show 0 ≤ H from le_trans zero_le_one (le_max_left _ _))
      (fun k j => (restrictionInt_bound c M hV hc hM j k).trans (le_max_right _ _))
  rw [restrictionTranspose_rank c M] at hh
  obtain ⟨γ,hγ,hker,hbound,_hspan⟩ := hh
  refine ⟨γ,hγ,?_,hbound⟩
  intro a k
  have hh := congrFun (hker a) k
  simpa only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Pi.zero_apply,mul_comm]
    using hh

theorem characterCombination_annihilates {r q ρ : ℕ}
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (γ : Fin ρ → ℤ) (hγ : ∀ k, ∑ j, γ j * restrictionInt c M j k = 0)
    (k : Fin q) : characterCombination M γ ⬝ᵥ c k = 0 := by
  calc
    _ = ∑ j, γ j * restrictionInt c M j k := by
      simp only [characterCombination,dotProduct,restrictionInt,Finset.sum_mul,
        Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := hγ k

/-- It suffices that the chosen directions span the original free-column
directions; they need not use a particular enumeration. -/
theorem annihilates_free_of_span {t r q : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (c : Fin q → Fin r → ℤ)
    (hspan : ∀ j : {j : Fin r // j ∉ Set.range p},
      (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (v : Fin r → ℤ) (hv : ∀ k, v ⬝ᵥ c k = 0)
    (j : {j : Fin r // j ∉ Set.range p}) :
    v ⬝ᵥ IntegerKernel.direction b p j.val = 0 := by
  have hc : ∀ k, (fun i => (c k i : ℚ)) ⬝ᵥ (fun i => (v i : ℚ)) = 0 := by
    intro k
    have hh := hv k
    rw [dotProduct_comm] at hh
    simp only [dotProduct] at hh ⊢
    exact_mod_cast hh
  have hh := IntegerKernel.dotProduct_eq_zero_of_mem_span _ _ hc _ (hspan j)
  rw [dotProduct_comm] at hh
  simp only [dotProduct] at hh ⊢
  exact_mod_cast hh

/-- Exact numerator rows expressing quotient forms in the original rows. -/
def quotientCoordinates {t r ρ : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (M : Fin ρ → Fin r → ℤ)
    (γ : Fin ρ → ℤ) : Fin t → ℤ :=
  IntegerKernel.rowCoordinates b p (characterCombination M γ)

theorem quotientCoordinates_identity {t r q ρ : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (hspan : ∀ j : {j : Fin r // j ∉ Set.range p},
      (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (γ : Fin ρ → ℤ) (hγ : ∀ k, ∑ j, γ j * restrictionInt c M j k = 0)
    (i : Fin r) :
    (IntegerKernel.minor b p).det * characterCombination M γ i =
      ∑ k, quotientCoordinates b p M γ k * b k i := by
  exact IntegerKernel.annihilator_coordinates b p (characterCombination M γ)
    (annihilates_free_of_span b p c hspan _
      (characterCombination_annihilates c M γ hγ)) i

theorem quotientCoordinates_bound {t r ρ : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (M : Fin ρ → Fin r → ℤ) (γ : Fin ρ → ℤ)
    {B G V : ℝ} (hB : 1 ≤ B) (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hb : ∀ k i, |(b k i : ℝ)| ≤ B)
    (hM : ∀ j i, |(M j i : ℝ)| ≤ V) (hγ : ∀ j, |(γ j : ℝ)| ≤ G)
    (k : Fin t) : |(quotientCoordinates b p M γ k : ℝ)| ≤
      (t : ℝ)*(t.factorial : ℝ)*B^t*((ρ : ℝ)*G*V) := by
  exact IntegerKernel.rowCoordinates_bound b p hB hb (by positivity)
    (characterCombination M γ) (characterCombination_bound M γ hG hγ hM) k

/-- Reconstruction preserves the full row rank, since its denominator
is nonzero and the character rows were independent. -/
theorem quotientCoordinates_linearIndependent {t r q ρ d : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (hD : (IntegerKernel.minor b p).det ≠ 0)
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (hspan : ∀ j : {j : Fin r // j ∉ Set.range p},
      (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (γ : Fin d → Fin ρ → ℤ)
    (hγ : ∀ a k, ∑ j, γ a j * restrictionInt c M j k = 0)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (hγind : LinearIndependent ℚ (fun a j => (γ a j : ℚ))) :
    LinearIndependent ℚ (fun a k => (quotientCoordinates b p M (γ a) k : ℚ)) := by
  have hv := characterCombination_linearIndependent M γ hM hγind
  have hd : ((IntegerKernel.minor b p).det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  let B' : Matrix (Fin t) (Fin r) ℚ := fun k i => (b k i : ℚ)
  let u : Fin d → ℚˣ := fun _ => Units.mk0 ((IntegerKernel.minor b p).det : ℚ) hd
  apply LinearIndependent.of_comp B'.vecMulLinear
  have heq : B'.vecMulLinear ∘
      (fun a k => (quotientCoordinates b p M (γ a) k : ℚ)) =
      u • (fun a i => (characterCombination M (γ a) i : ℚ)) := by
    funext a i
    change (∑ k, (quotientCoordinates b p M (γ a) k : ℚ)*(b k i : ℚ)) =
      ((IntegerKernel.minor b p).det : ℚ)*(characterCombination M (γ a) i : ℚ)
    exact_mod_cast (quotientCoordinates_identity b p c M hspan (γ a) (hγ a) i).symm
  rw [heq]
  exact hv.units_smul u

theorem characterCombination_form {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ)
    (γ : Fin ρ → ℤ) (x : Fin r → ℝ) :
    ∑ i, (characterCombination M γ i : ℝ)*x i =
      ∑ j, (γ j : ℝ)*(∑ i, (M j i : ℝ)*x i) := by
  simp only [characterCombination,Int.cast_sum,Int.cast_mul,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-- The same integer denominator reconstructs every real quotient form. -/
theorem quotientCoordinates_form_identity {t r q ρ : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (hspan : ∀ j : {j : Fin r // j ∉ Set.range p},
      (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (γ : Fin ρ → ℤ) (hγ : ∀ k, ∑ j, γ j * restrictionInt c M j k = 0)
    (x : Fin r → ℝ) :
    ((IntegerKernel.minor b p).det : ℝ) *
        (∑ j, (γ j : ℝ)*(∑ i, (M j i : ℝ)*x i)) =
      ∑ k, (quotientCoordinates b p M γ k : ℝ)*(∑ i, (b k i : ℝ)*x i) := by
  rw [←characterCombination_form M γ x]
  calc
    _ = ∑ i, (((IntegerKernel.minor b p).det : ℝ) *
        (characterCombination M γ i : ℝ))*x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, (∑ k, (quotientCoordinates b p M γ k : ℝ)*(b k i : ℝ))*x i := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := quotientCoordinates_identity b p c M hspan γ hγ i
      have hiR : ((IntegerKernel.minor b p).det : ℝ) *
          (characterCombination M γ i : ℝ) =
          ∑ k, (quotientCoordinates b p M γ k : ℝ)*(b k i : ℝ) := by
        exact_mod_cast hi
      rw [hiR]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]

/-- Dividing by a nonzero integer denominator cannot increase the
absolute size. Small original forms therefore control every reconstructed
quotient form. -/
theorem quotient_form_abs_le {t r q ρ : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (hD : (IntegerKernel.minor b p).det ≠ 0)
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (hspan : ∀ j : {j : Fin r // j ∉ Set.range p},
      (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (γ : Fin ρ → ℤ) (hγ : ∀ k, ∑ j, γ j * restrictionInt c M j k = 0)
    {C δ : ℝ} (hC : 0 ≤ C)
    (hA : ∀ k, |(quotientCoordinates b p M γ k : ℝ)| ≤ C)
    (x : Fin r → ℝ) (hx : ∀ k, |∑ i, (b k i : ℝ)*x i| ≤ δ) :
    |∑ j, (γ j : ℝ)*(∑ i, (M j i : ℝ)*x i)| ≤ (t : ℝ)*C*δ := by
  have hdet : (1 : ℝ) ≤ |((IntegerKernel.minor b p).det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hD
  calc
    _ ≤ |((IntegerKernel.minor b p).det : ℝ)| *
        |∑ j, (γ j : ℝ)*(∑ i, (M j i : ℝ)*x i)| :=
      le_mul_of_one_le_left (abs_nonneg _) hdet
    _ = |∑ k, (quotientCoordinates b p M γ k : ℝ)*
        (∑ i, (b k i : ℝ)*x i)| := by
      rw [←abs_mul,quotientCoordinates_form_identity b p c M hspan γ hγ x]
    _ ≤ ∑ k, |(quotientCoordinates b p M γ k : ℝ)*
        (∑ i, (b k i : ℝ)*x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin t, C*δ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (hA k) (hx k) (abs_nonneg _) hC
    _ = _ := by simp; ring

/-- Complete quantitative reconstruction for the rank-reduction step.
Every quotient coefficient row is integral and independent, its lift
has independent original coordinates, and its smallness follows from
the original forms with an explicit polynomial factor. -/
theorem exists_bounded_quotient_forms {t r q ρ : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (hD : (IntegerKernel.minor b p).det ≠ 0)
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ)
    (hspan : ∀ j : {j : Fin r // j ∉ Set.range p},
      (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (hMind : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    {B W V : ℝ} (hB : 1 ≤ B) (hV : 0 ≤ V)
    (hb : ∀ k i, |(b k i : ℝ)| ≤ B)
    (hc : ∀ k i, |(c k i : ℝ)| ≤ W) (hM : ∀ j i, |(M j i : ℝ)| ≤ V) :
    let ℓ := (restriction c M).rank
    let G : ℝ := (ℓ.factorial : ℝ)*(max 1 ((r : ℝ)*W*V))^ℓ
    let C : ℝ := (t : ℝ)*(t.factorial : ℝ)*B^t*((ρ : ℝ)*G*V)
    ∃ γ : Fin (ρ-ℓ) → Fin ρ → ℤ,
      LinearIndependent ℚ (fun a j => (γ a j : ℚ)) ∧
      (∀ a k, ∑ j, γ a j * restrictionInt c M j k = 0) ∧
      (∀ a j, |(γ a j : ℝ)| ≤ G) ∧
      LinearIndependent ℚ (fun a i => (characterCombination M (γ a) i : ℚ)) ∧
      LinearIndependent ℚ (fun a k => (quotientCoordinates b p M (γ a) k : ℚ)) ∧
      (∀ a i, (IntegerKernel.minor b p).det * characterCombination M (γ a) i =
        ∑ k, quotientCoordinates b p M (γ a) k * b k i) ∧
      (∀ a k, |(quotientCoordinates b p M (γ a) k : ℝ)| ≤ C) ∧
      (∀ (x : Fin r → ℝ) (δ : ℝ),
        (∀ k, |∑ i, (b k i : ℝ)*x i| ≤ δ) →
        ∀ a, |∑ j, (γ a j : ℝ)*(∑ i, (M j i : ℝ)*x i)| ≤ (t : ℝ)*C*δ) := by
  dsimp only
  obtain ⟨γ,hγind,hker,hbound⟩ := exists_bounded_restriction_kernel c M hV hc hM
  have hG : 0 ≤ ((restriction c M).rank.factorial : ℝ)*
      (max 1 ((r : ℝ)*W*V))^(restriction c M).rank := by positivity
  refine ⟨γ,hγind,hker,hbound,characterCombination_linearIndependent M γ hMind hγind,
    quotientCoordinates_linearIndependent b p hD c M hspan γ hker hMind hγind,
    (fun a => quotientCoordinates_identity b p c M hspan (γ a) (hker a)),
    (fun a => quotientCoordinates_bound b p M (γ a) hB hG hV hb hM (hbound a)),?_⟩
  intro x δ hx a
  exact quotient_form_abs_le b p hD c M hspan (γ a) (hker a) (by positivity)
    (quotientCoordinates_bound b p M (γ a) hB hG hV hb hM (hbound a)) x hx

end Laguerre.Multiform
