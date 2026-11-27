import Laguerre.PrimitiveCartesian
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Fintype.Perm

/-!
# Fixed-point bounds for finite-group automorphisms

A nonidentity automorphism of a finite group fixes at most half its
elements. For an automorphism of prime order `p` of a finite abelian
group, the sharper proportion `1/p` holds. The latter argument uses the
image of `x ↦ φ(x)/x`: either `φ` acts nontrivially on that image, or a
nonidentity element of the image has order `p`.

These are elementary finite-group estimates; no classification theorem
or family of polynomials is assumed.
-/

noncomputable section
namespace Laguerre.Primitive
open Equiv Finset
open scoped Classical

variable {A : Type*}

section General
variable [Group A]

/-- The subgroup fixed pointwise by one group automorphism. -/
def automorphismFixedSubgroup (φ : MulAut A) : Subgroup A :=
  φ.toMonoidHom.eqLocus (MonoidHom.id A)

@[simp] theorem mem_automorphismFixedSubgroup (φ : MulAut A) (x : A) :
    x ∈ automorphismFixedSubgroup φ ↔ φ x = x := Iff.rfl

theorem automorphismFixedSubgroup_ne_top {φ : MulAut A} (hφ : φ ≠ 1) :
    automorphismFixedSubgroup φ ≠ ⊤ := by
  intro h
  apply hφ
  ext x
  exact (mem_automorphismFixedSubgroup φ x).mp (h ▸ Subgroup.mem_top x)

/-- Every nonidentity automorphism fixes at most half of a finite group. -/
theorem twice_card_automorphismFixedSubgroup_le [Finite A]
    {φ : MulAut A} (hφ : φ ≠ 1) :
    2 * Nat.card (automorphismFixedSubgroup φ) ≤ Nat.card A := by
  have hi := Subgroup.one_lt_index_of_ne_top
    (automorphismFixedSubgroup_ne_top hφ)
  calc
    2 * Nat.card (automorphismFixedSubgroup φ)
        ≤ (automorphismFixedSubgroup φ).index * Nat.card (automorphismFixedSubgroup φ) :=
      Nat.mul_le_mul_right _ hi
    _ = Nat.card A := Subgroup.index_mul_card _

end General

section Abelian
variable [CommGroup A]

/-- The displacement homomorphism of an automorphism of an abelian group. -/
def automorphismDisplacement (φ : MulAut A) : A →* A where
  toFun x := φ x / x
  map_one' := by simp
  map_mul' x y := by simp [map_mul, div_mul_div_comm]

@[simp] theorem automorphismDisplacement_apply (φ : MulAut A) (x : A) :
    automorphismDisplacement φ x = φ x / x := rfl

theorem automorphismDisplacement_commute (φ : MulAut A) (x : A) :
    automorphismDisplacement φ (φ x) = φ (automorphismDisplacement φ x) := by
  simp

theorem automorphismDisplacement_range_invariant (φ : MulAut A) (x : A) :
    φ x ∈ (automorphismDisplacement φ).range ↔ x ∈ (automorphismDisplacement φ).range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm y, ?_⟩
    apply φ.injective
    rw [← automorphismDisplacement_commute, φ.apply_symm_apply]
    exact hy
  · rintro ⟨y, rfl⟩
    exact ⟨φ y, automorphismDisplacement_commute φ y⟩

/-- Restrict an automorphism to its invariant displacement image. -/
def automorphismOnDisplacement (φ : MulAut A) :
    Perm (automorphismDisplacement φ).range :=
  Perm.subtypePerm φ.toEquiv (automorphismDisplacement_range_invariant φ)

@[simp] theorem automorphismOnDisplacement_apply (φ : MulAut A)
    (x : (automorphismDisplacement φ).range) :
    (automorphismOnDisplacement φ x : A) = φ x := rfl

theorem automorphismOnDisplacement_pow_apply (φ : MulAut A) (k : ℕ)
    (x : (automorphismDisplacement φ).range) :
    ((automorphismOnDisplacement φ ^ k) x : A) = (φ ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', Perm.mul_apply, automorphismOnDisplacement_apply,
      MulAut.mul_apply, ih]

/-- The displacement image has at least `p` elements when the original
automorphism is nontrivial and has prime order `p`. -/
theorem prime_le_card_automorphismDisplacement [Finite A]
    (φ : MulAut A) {p : ℕ} (hp : p.Prime) (hpow : φ ^ p = 1) (hne : φ ≠ 1) :
    p ≤ Nat.card (automorphismDisplacement φ).range := by
  let : Fact p.Prime := ⟨hp⟩
  let D := (automorphismDisplacement φ).range
  let γ := automorphismOnDisplacement φ
  let : Fintype D := Fintype.ofFinite D
  have hγpow : γ ^ p = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    simpa only [hpow, MulAut.one_apply, Perm.one_apply] using
      automorphismOnDisplacement_pow_apply φ p x
  by_cases hγ : γ = 1
  · have hfix (x : A) : φ (automorphismDisplacement φ x) = automorphismDisplacement φ x := by
      have h := Equiv.congr_fun hγ (⟨automorphismDisplacement φ x, x, rfl⟩ : D)
      exact congrArg Subtype.val h
    obtain ⟨x, hx⟩ : ∃ x : A, φ x ≠ x := by
      by_contra h
      push Not at h
      exact hne (MulEquiv.ext h)
    let d : D := ⟨automorphismDisplacement φ x, x, rfl⟩
    have hdne : d ≠ 1 := by
      intro h
      have he := congrArg Subtype.val h
      exact hx (div_eq_one.mp he)
    have hiter (k : ℕ) : (φ ^ k) x = (d : A)^k * x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hfix x]
        dsimp only [d]
        simp only [automorphismDisplacement_apply]
        rw [pow_succ]
        simp only [mul_assoc, div_mul_cancel]
    have hdpow : d ^ p = 1 := by
      apply Subtype.ext
      have h := hiter p
      rw [hpow, MulAut.one_apply] at h
      exact mul_right_cancel (show (d : A)^p*x = 1*x by simpa using h.symm)
    have hord : orderOf d = p := orderOf_eq_prime hdpow hdne
    rw [← hord]
    exact orderOf_le_card
  · have hord : orderOf γ = p := orderOf_eq_prime hγpow hγ
    have hdvd : p ∣ (Fintype.card D).factorial := by
      have h := orderOf_dvd_card (x := γ)
      simpa only [hord, Fintype.card_perm] using h
    exact (hp.dvd_factorial.mp hdvd).trans_eq Nat.card_eq_fintype_card.symm

/-- A prime-order automorphism of a finite abelian group fixes a proportion
at most `1/p`. The statement is given as an exact integer inequality. -/
theorem prime_mul_card_automorphismFixedSubgroup_le [Finite A]
    (φ : MulAut A) {p : ℕ} (hp : p.Prime) (hpow : φ ^ p = 1) (hne : φ ≠ 1) :
    p * Nat.card (automorphismFixedSubgroup φ) ≤ Nat.card A := by
  have hker : (automorphismDisplacement φ).ker = automorphismFixedSubgroup φ := by
    ext x
    simp [MonoidHom.mem_ker, div_eq_one]
  have hcard := (automorphismDisplacement φ).ker.card_mul_index
  rw [Subgroup.index_ker, hker] at hcard
  calc
    p * Nat.card (automorphismFixedSubgroup φ)
        ≤ Nat.card (automorphismDisplacement φ).range *
          Nat.card (automorphismFixedSubgroup φ) :=
      Nat.mul_le_mul_right _ (prime_le_card_automorphismDisplacement φ hp hpow hne)
    _ = Nat.card A := by simpa only [Nat.mul_comm] using hcard

end Abelian
end Laguerre.Primitive
