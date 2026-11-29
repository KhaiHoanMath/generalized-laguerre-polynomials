import Laguerre.BoundedCoordinates

/-!
# Integer directions and quantitative projection onto a rational kernel

An invertible column minor of an integer matrix gives integer directions
in its kernel with one common determinant on the free coordinates.
The same construction moves an approximately vanishing real vector into
the exact kernel, with an explicit bound on the displacement.

This is finite linear algebra for the simultaneous logarithm argument;
it does not assert a transcendence estimate.
-/

noncomputable section
namespace Laguerre.IntegerKernel
open Finset Matrix
open scoped Classical

/-- Extend coordinates on an injectively selected set by zero. -/
def lift {R : Type*} [AddCommMonoid R] {t r : ℕ}
    (p : Fin t → Fin r) (v : Fin t → R) : Fin r → R :=
  ∑ i, Pi.single (p i) (v i)

theorem lift_pivot {R : Type*} [AddCommMonoid R] {t r : ℕ}
    (p : Fin t → Fin r) (hp : Function.Injective p) (v : Fin t → R)
    (i : Fin t) : lift p v (p i) = v i := by
  simp [lift, Finset.sum_apply, Pi.single_apply, hp.eq_iff]

theorem lift_free {R : Type*} [AddCommMonoid R] {t r : ℕ}
    (p : Fin t → Fin r) (v : Fin t → R) (k : Fin r)
    (hk : k ∉ Set.range p) : lift p v k = 0 := by
  have hne (i : Fin t) : k ≠ p i := fun h => hk ⟨i,h.symm⟩
  simp [lift, Finset.sum_apply, hne]

/-- The square minor on the chosen pivot columns. -/
def minor {R : Type*} {t r : ℕ} (b : Matrix (Fin t) (Fin r) R)
    (p : Fin t → Fin r) : Matrix (Fin t) (Fin t) R :=
  fun i j => b i (p j)

theorem mulVec_lift {R : Type*} [CommRing R] {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) R) (p : Fin t → Fin r)
    (v : Fin t → R) : b *ᵥ lift p v = minor b p *ᵥ v := by
  rw [lift, Matrix.mulVec_sum]
  ext i
  simp [Matrix.mulVec_single, Matrix.mulVec, dotProduct, minor, mul_comm]

/-- A Cramer direction associated to one free column. -/
def direction {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (j : Fin r) : Fin r → ℤ :=
  Pi.single j (minor b p).det - lift p ((minor b p).cramer (fun i => b i j))

theorem direction_mem_kernel {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (j : Fin r) : b *ᵥ direction b p j = 0 := by
  rw [direction, Matrix.mulVec_sub, mulVec_lift, Matrix.mulVec_cramer,
    Matrix.mulVec_single]
  ext i
  simp [mul_comm]

theorem direction_free {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (j k : Fin r) (hk : k ∉ Set.range p) :
    direction b p j k = if k = j then (minor b p).det else 0 := by
  simp only [direction, Pi.sub_apply, lift_free p _ k hk, sub_zero]
  exact Pi.single_apply _ _ _

theorem direction_pivot {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hp : Function.Injective p)
    (j : Fin r) (hj : j ∉ Set.range p) (i : Fin t) :
    direction b p j (p i) = -(minor b p).cramer (fun k => b k j) i := by
  have hne : p i ≠ j := fun h => hj ⟨i,h⟩
  simp [direction, lift_pivot p hp, hne]

theorem direction_bound {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hp : Function.Injective p)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i j, |(b i j : ℝ)| ≤ B)
    (j : Fin r) (hj : j ∉ Set.range p) (k : Fin r) :
    |(direction b p j k : ℝ)| ≤ (t.factorial : ℝ)*B^t := by
  by_cases hk : k ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hk
    rw [direction_pivot b p hp j hj, Int.cast_neg, abs_neg]
    exact int_cramer_abs_le (minor b p) _ (fun i l => hb i (p l))
      (fun i => hb i j) i
  · rw [direction_free b p j k hk]
    split_ifs
    · exact int_det_abs_le (minor b p) (fun i l => hb i (p l))
    · simp only [Int.cast_zero, abs_zero]
      positivity

/-- The integer kernel identities remain exact in every coefficient ring. -/
theorem direction_mem_kernel_map {R : Type*} [CommRing R] {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r) (j : Fin r) :
    (b.map (Int.castRingHom R)) *ᵥ (fun k => (direction b p j k : R)) = 0 := by
  ext i
  have h := congrArg (Int.castRingHom R) (congrFun (direction_mem_kernel b p j) i)
  simpa [Matrix.mulVec, dotProduct] using h

/-- Free-column directions are independent over every field of
characteristic zero, since their free-coordinate block is `D` times
the identity. -/
theorem directions_linearIndependent {K : Type*} [Field K] [CharZero K] {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ) (p : Fin t → Fin r)
    (hD : (minor b p).det ≠ 0) :
    LinearIndependent K (fun j : {j : Fin r // j ∉ Set.range p} =>
      fun k => (direction b p j.val k : K)) := by
  have hd : ((minor b p).det : K) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hfree (i j : {j : Fin r // j ∉ Set.range p}) :
      (direction b p j.val i.val : K) = if i = j then ((minor b p).det : K) else 0 := by
    rw [direction_free b p j.val i.val i.property]
    by_cases h : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun e => h (Subtype.ext e)
      simp [h, hv]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc i.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp_rw [hfree] at hi
  have hz : c i * ((minor b p).det : K) = 0 := by
    simpa [mul_ite] using hi
  exact (mul_eq_zero.mp hz).resolve_right hd

/-- A vector supported on the pivot columns is recovered by the lift. -/
theorem lift_of_free_zero {R : Type*} [AddCommMonoid R] {t r : ℕ}
    (p : Fin t → Fin r) (hp : Function.Injective p) (x : Fin r → R)
    (hx : ∀ k, k ∉ Set.range p → x k = 0) : lift p (x ∘ p) = x := by
  ext k
  by_cases hk : k ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hk
    exact lift_pivot p hp _ i
  · rw [lift_free p _ k hk, hx k hk]

/-- The free coordinates uniquely determine a vector in the kernel. -/
theorem kernel_eq_of_free_eq {R : Type*} [CommRing R] [IsDomain R] {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) R) (p : Fin t → Fin r)
    (hp : Function.Injective p) (hD : (minor b p).det ≠ 0)
    (x y : Fin r → R) (hx : b *ᵥ x = 0) (hy : b *ᵥ y = 0)
    (hxy : ∀ k, k ∉ Set.range p → x k = y k) : x = y := by
  let z := x-y
  have hz : b *ᵥ z = 0 := by simp [z, Matrix.mulVec_sub, hx, hy]
  have hfree : ∀ k, k ∉ Set.range p → z k = 0 := by
    intro k hk
    simp [z, hxy k hk]
  have hlift := lift_of_free_zero p hp z hfree
  have hm : minor b p *ᵥ (z ∘ p) = 0 := by
    rw [←mulVec_lift, hlift]
    exact hz
  have hcr := cramer_mulVec_eq (minor b p) (z ∘ p)
  rw [hm, map_zero] at hcr
  have hpzero : z ∘ p = 0 := by
    ext i
    have hi := congrFun hcr i
    change 0 = (minor b p).det * z (p i) at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hD
  have hz0 : z = 0 := by
    rw [←hlift, hpzero]
    simp [lift]
  exact sub_eq_zero.mp hz0

/-- Independent rational rows admit injective pivot columns over the
original integers. -/
theorem exists_pivot_minor {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ))) :
    ∃ p : Fin t → Fin r, Function.Injective p ∧ (minor b p).det ≠ 0 := by
  obtain ⟨p,hp⟩ := exists_nonsingular_coordinate_restriction
    (fun i j => (b i j : ℚ)) hb
  have hq : (minor (b.map (Int.castRingHom ℚ)) p).det ≠ 0 := by
    change (minor (b.map (Int.castRingHom ℚ)) p).transpose.det ≠ 0 at hp
    simpa only [Matrix.det_transpose] using hp
  refine ⟨p,?_,?_⟩
  · intro i j hij
    apply (Matrix.linearIndependent_cols_of_det_ne_zero hq).injective
    ext k
    simp only [Matrix.col_apply, minor, hij]
  · intro hz
    apply hq
    change ((minor b p).map (Int.castRingHom ℚ)).det = 0
    have hm : ((minor b p).map (Int.castRingHom ℚ)).det = ((minor b p).det : ℚ) :=
      ((Int.castRingHom ℚ).map_det (minor b p)).symm
    rw [hm, hz]
    norm_num

/-- The adjugate has a uniform bound obtained from Cramer determinants.
The slightly redundant factorial bound also works at matrix size zero. -/
theorem adjugate_real_bound {t : ℕ} (A : Matrix (Fin t) (Fin t) ℤ)
    {B : ℝ} (hB : 1 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (i j : Fin t) :
    |(A.map (Int.castRingHom ℝ)).adjugate i j| ≤ (t.factorial : ℝ)*B^t := by
  have hm := congrArg (fun M : Matrix (Fin t) (Fin t) ℝ => M i j)
    ((Int.castRingHom ℝ).map_adjugate A)
  change (A.adjugate i j : ℝ) = (A.map (Int.castRingHom ℝ)).adjugate i j at hm
  rw [←hm]
  change |((A.transpose.cramer (Pi.single i 1) j : ℤ) : ℝ)| ≤ _
  apply int_cramer_abs_le A.transpose _ (fun k l => hA l k)
  intro k
  by_cases hk : k = i
  · subst k
    simpa using hB
  · simp [hk, hB.trans' zero_le_one]

/-- Cramer numerators of a small real vector have a uniform bound with
the original integer matrix height. -/
theorem cramer_real_bound {t : ℕ} (A : Matrix (Fin t) (Fin t) ℤ)
    {B δ : ℝ} (hB : 1 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (_hδ : 0 ≤ δ) (y : Fin t → ℝ) (hy : ∀ i, |y i| ≤ δ) (i : Fin t) :
    |(A.map (Int.castRingHom ℝ)).cramer y i| ≤
      (t : ℝ)*(t.factorial : ℝ)*B^t*δ := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |(A.map (Int.castRingHom ℝ)).adjugate i j * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin t, ((t.factorial : ℝ)*B^t)*δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (adjugate_real_bound A hB hA i j) (hy j)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

/-- Correct the pivot coordinates by Cramer's rule, preserving every
free coordinate. -/
def project {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (x : Fin r → ℝ) : Fin r → ℝ :=
  x - lift p (fun i =>
    ((minor b p).map (Int.castRingHom ℝ)).cramer
      ((b.map (Int.castRingHom ℝ)) *ᵥ x) i / ((minor b p).det : ℝ))

theorem project_mem_kernel {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hD : (minor b p).det ≠ 0) (x : Fin r → ℝ) :
    (b.map (Int.castRingHom ℝ)) *ᵥ project b p x = 0 := by
  let A := minor b p
  let y := (b.map (Int.castRingHom ℝ)) *ᵥ x
  have hd : (A.det : ℝ) ≠ 0 := by exact_mod_cast hD
  have hmap : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  have hscale : (fun i => (A.map (Int.castRingHom ℝ)).cramer y i / (A.det : ℝ)) =
      (A.det : ℝ)⁻¹ • (A.map (Int.castRingHom ℝ)).cramer y := by
    ext i
    simp [div_eq_mul_inv, mul_comm]
  rw [project, Matrix.mulVec_sub, mulVec_lift]
  change y - (A.map (Int.castRingHom ℝ)) *ᵥ
    (fun i => (A.map (Int.castRingHom ℝ)).cramer y i / (A.det : ℝ)) = 0
  rw [hscale, Matrix.mulVec_smul, Matrix.mulVec_cramer, hmap, smul_smul,
    inv_mul_cancel₀ hd, one_smul, sub_self]

theorem project_free {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (x : Fin r → ℝ) (k : Fin r)
    (hk : k ∉ Set.range p) : project b p x k = x k := by
  simp [project, lift_free p _ k hk]

theorem project_pivot {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hp : Function.Injective p)
    (x : Fin r → ℝ) (i : Fin t) :
    x (p i) - project b p x (p i) =
      ((minor b p).map (Int.castRingHom ℝ)).cramer
        ((b.map (Int.castRingHom ℝ)) *ᵥ x) i / ((minor b p).det : ℝ) := by
  simp [project, lift_pivot p hp]

theorem project_error_bound {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hp : Function.Injective p) (hD : (minor b p).det ≠ 0)
    {B δ : ℝ} (hB : 1 ≤ B) (hb : ∀ i j, |(b i j : ℝ)| ≤ B)
    (hδ : 0 ≤ δ) (x : Fin r → ℝ)
    (hx : ∀ i, |((b.map (Int.castRingHom ℝ)) *ᵥ x) i| ≤ δ) (k : Fin r) :
    |x k - project b p x k| ≤ (t : ℝ)*(t.factorial : ℝ)*B^t*δ := by
  by_cases hk : k ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hk
    rw [project_pivot b p hp, abs_div]
    have hdet : 1 ≤ |((minor b p).det : ℝ)| := by
      exact_mod_cast (Int.one_le_abs hD)
    exact (div_le_self (abs_nonneg _) hdet).trans
      (cramer_real_bound (minor b p) hB (fun i j => hb i (p j)) hδ
        ((b.map (Int.castRingHom ℝ)) *ᵥ x) hx i)
  · rw [project_free b p x k hk, sub_self, abs_zero]
    positivity

/-- The analytic projection is exactly a linear combination of the
bounded integer kernel directions. -/
theorem project_eq_sum_directions {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hp : Function.Injective p)
    (hD : (minor b p).det ≠ 0) (x : Fin r → ℝ) :
    project b p x = ∑ j : {j : Fin r // j ∉ Set.range p},
      (x j.val / ((minor b p).det : ℝ)) •
        (fun k => (direction b p j.val k : ℝ)) := by
  have hd : ((minor b p).det : ℝ) ≠ 0 := by exact_mod_cast hD
  have hm : (minor (b.map (Int.castRingHom ℝ)) p).det ≠ 0 := by
    change ((minor b p).map (Int.castRingHom ℝ)).det ≠ 0
    have hmap := ((Int.castRingHom ℝ).map_det (minor b p)).symm
    exact hmap ▸ hd
  apply kernel_eq_of_free_eq (b.map (Int.castRingHom ℝ)) p hp hm
    _ _ (project_mem_kernel b p hD x)
  · rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, direction_mem_kernel_map, smul_zero, Finset.sum_const_zero]
  · intro k hk
    rw [project_free b p x k hk]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm (j : {j : Fin r // j ∉ Set.range p}) :
        x j.val / ((minor b p).det : ℝ) * (direction b p j.val k : ℝ) =
          if j = ⟨k,hk⟩ then x k else 0 := by
      rw [direction_free b p j.val k hk]
      by_cases hj : j = ⟨k,hk⟩
      · subst j
        simp [hd]
      · have hkj : k ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp [hj, hkj]
    simp_rw [hterm]
    simp

theorem card_free_columns {t r : ℕ} (p : Fin t → Fin r)
    (hp : Function.Injective p) :
    Fintype.card {j : Fin r // j ∉ Set.range p} = r-t := by
  rw [Fintype.card_subtype_compl]
  have hcard := Fintype.card_congr (Equiv.ofInjective p hp)
  rw [←hcard]
  simp

/-- A complete quantitative package for an arbitrary full-row-rank
integer matrix. The directions are integral; the displacement estimate
is uniform in the approximate real solution and its error. -/
theorem exists_bounded_kernel_projection {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ)
    (hind : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    {B : ℝ} (hB : 1 ≤ B) (hb : ∀ i j, |(b i j : ℝ)| ≤ B) :
    ∃ p : Fin t → Fin r, Function.Injective p ∧
      (minor b p).det ≠ 0 ∧
      |((minor b p).det : ℝ)| ≤ (t.factorial : ℝ)*B^t ∧
      Fintype.card {j : Fin r // j ∉ Set.range p} = r-t ∧
      (∀ j : {j : Fin r // j ∉ Set.range p},
        b *ᵥ direction b p j.val = 0 ∧
        ∀ k, |(direction b p j.val k : ℝ)| ≤ (t.factorial : ℝ)*B^t) ∧
      LinearIndependent ℚ (fun j : {j : Fin r // j ∉ Set.range p} =>
        fun k => (direction b p j.val k : ℚ)) ∧
      (∀ (x : Fin r → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |((b.map (Int.castRingHom ℝ)) *ᵥ x) i| ≤ δ) →
        (b.map (Int.castRingHom ℝ)) *ᵥ project b p x = 0 ∧
        (∀ k, |x k-project b p x k| ≤ (t : ℝ)*(t.factorial : ℝ)*B^t*δ) ∧
        project b p x = ∑ j : {j : Fin r // j ∉ Set.range p},
          (x j.val / ((minor b p).det : ℝ)) •
            (fun k => (direction b p j.val k : ℝ))) := by
  obtain ⟨p,hp,hD⟩ := exists_pivot_minor b hind
  refine ⟨p,hp,hD,int_det_abs_le _ (fun i j => hb i (p j)),card_free_columns p hp,
    ?_,directions_linearIndependent b p hD,?_⟩
  · intro j
    exact ⟨direction_mem_kernel b p j.val,
      direction_bound b p hp (zero_le_one.trans hB) hb j.val j.property⟩
  · intro x δ hδ hx
    exact ⟨project_mem_kernel b p hD x,project_error_bound b p hp hD hB hb hδ x hx,
      project_eq_sum_directions b p hp hD x⟩

theorem dotProduct_lift {R : Type*} [CommRing R] {t r : ℕ}
    (p : Fin t → Fin r) (v : Fin r → R) (y : Fin t → R) :
    v ⬝ᵥ lift p y = (v ∘ p) ⬝ᵥ y := by
  rw [lift, dotProduct_sum]
  change (∑ i, v ⬝ᵥ Pi.single (p i) (y i)) = (v ∘ p) ⬝ᵥ y
  simp only [dotProduct_single]
  rfl

/-- Cramer coordinates for a row annihilating the kernel directions. -/
def rowCoordinates {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (v : Fin r → ℤ) : Fin t → ℤ :=
  (v ∘ p) ᵥ* (minor b p).adjugate

/-- An integer row annihilating all free directions is a rational
combination of the original rows, with the same integer denominator. -/
theorem annihilator_coordinates {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (v : Fin r → ℤ)
    (hv : ∀ j : {j : Fin r // j ∉ Set.range p}, v ⬝ᵥ direction b p j.val = 0) :
    ∀ j, (minor b p).det * v j = ∑ i, rowCoordinates b p v i * b i j := by
  intro j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨k,rfl⟩ := hj
    have hc : rowCoordinates b p v ᵥ* minor b p = (minor b p).det • (v ∘ p) := by
      rw [rowCoordinates, Matrix.vecMul_vecMul, Matrix.adjugate_mul,
        Matrix.vecMul_smul, Matrix.vecMul_one]
    have hi := congrFun hc k
    simpa only [Matrix.vecMul, dotProduct, minor, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] using hi.symm
  · have h := hv ⟨j,hj⟩
    rw [direction, dotProduct_sub, dotProduct_single, dotProduct_lift,
      Matrix.cramer_eq_adjugate_mulVec, dotProduct_mulVec] at h
    have hh := sub_eq_zero.mp h
    simpa only [rowCoordinates, dotProduct, mul_comm] using hh

theorem adjugate_int_bound {t : ℕ} (A : Matrix (Fin t) (Fin t) ℤ)
    {B : ℝ} (hB : 1 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (i j : Fin t) : |(A.adjugate i j : ℝ)| ≤ (t.factorial : ℝ)*B^t := by
  have hm := congrArg (fun M : Matrix (Fin t) (Fin t) ℝ => M i j)
    ((Int.castRingHom ℝ).map_adjugate A)
  change (A.adjugate i j : ℝ) = (A.map (Int.castRingHom ℝ)).adjugate i j at hm
  rw [hm]
  exact adjugate_real_bound A hB hA i j

theorem rowCoordinates_bound {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) {B V : ℝ} (hB : 1 ≤ B)
    (hb : ∀ i j, |(b i j : ℝ)| ≤ B) (hV : 0 ≤ V)
    (v : Fin r → ℤ) (hv : ∀ j, |(v j : ℝ)| ≤ V) (i : Fin t) :
    |(rowCoordinates b p v i : ℝ)| ≤ (t : ℝ)*(t.factorial : ℝ)*B^t*V := by
  simp only [rowCoordinates, Matrix.vecMul, dotProduct, Function.comp_apply,
    Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ k, |(v (p k) : ℝ) * ((minor b p).adjugate k i : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin t, V*((t.factorial : ℝ)*B^t) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (hv (p k))
        (adjugate_int_bound (minor b p) hB (fun i j => hb i (p j)) k i)
        (abs_nonneg _) hV
    _ = _ := by simp; ring

/-- These numerator coordinates cannot kill a nonzero annihilating row. -/
theorem rowCoordinates_ne_zero {t r : ℕ} (b : Matrix (Fin t) (Fin r) ℤ)
    (p : Fin t → Fin r) (hD : (minor b p).det ≠ 0) (v : Fin r → ℤ)
    (hv : ∀ j : {j : Fin r // j ∉ Set.range p}, v ⬝ᵥ direction b p j.val = 0)
    (hv0 : v ≠ 0) : rowCoordinates b p v ≠ 0 := by
  intro hc
  apply hv0
  ext j
  have hj := annihilator_coordinates b p v hv j
  simp only [hc, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left hD

end Laguerre.IntegerKernel
