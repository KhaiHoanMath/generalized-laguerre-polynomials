import Laguerre.GenericGalois
import Laguerre.RungeArithmeticFixedField
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Invariant.Galois

/-!
# Positive fibers of the generic Laguerre splitting field

The parameter prime is the actual ideal `(T-s)` in `ℚ[T]`. Generic
roots are integral over this ring. Their reductions at a positive rational
parameter remain distinct, and the actual ideal inertia group is trivial.
-/

noncomputable section

namespace Laguerre

open Polynomial MulAction
open scoped Classical Pointwise

/-- The rational parameter prime `(T-s)` in the parameter ring. -/
def laguerreParameterPrime (s : ℚ) : Ideal ℚ[X] :=
  Ideal.span {X - C s}

instance laguerreParameterPrime_isMaximal (s : ℚ) :
    (laguerreParameterPrime s).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C s)

theorem mem_laguerreParameterPrime (s : ℚ) (f : ℚ[X]) :
    f ∈ laguerreParameterPrime s ↔ f.eval s = 0 := by
  rw [laguerreParameterPrime, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]

variable (L : Type*) [Field L] [Algebra (RatFunc ℚ) L]
  [Algebra ℚ[X] L] [IsScalarTower ℚ[X] (RatFunc ℚ) L]
  [Algebra ℚ L] [IsScalarTower ℚ ℚ[X] L]

variable (s : ℚ) (Q : Ideal (integralClosure ℚ[X] L))
  [Q.IsPrime] [Q.LiesOver (laguerreParameterPrime s)]

omit [Algebra (RatFunc ℚ) L] [IsScalarTower ℚ[X] (RatFunc ℚ) L] [Q.IsPrime] in
/-- Reduction at the prime over `(T-s)` sends the parameter to `s`. -/
theorem laguerreParameter_reduction :
    Ideal.Quotient.mk Q (algebraMap ℚ[X] (integralClosure ℚ[X] L) X) =
      algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q) s := by
  have hm : algebraMap ℚ[X] (integralClosure ℚ[X] L) (X - C s) ∈ Q :=
    (Ideal.mem_of_liesOver Q (laguerreParameterPrime s) _).mp
      (Ideal.mem_span_singleton_self _)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub, map_sub, sub_eq_zero] at hz
  rw [hz]
  change algebraMap ℚ[X] ((integralClosure ℚ[X] L) ⧸ Q)
      (algebraMap ℚ ℚ[X] s) = algebraMap ℚ _ s
  exact (IsScalarTower.algebraMap_apply ℚ ℚ[X] _ s).symm

/-- The image of an actual integral generic root in the residue ring. -/
def laguerreReducedRoot (n : ℕ) (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    (integralClosure ℚ[X] L) ⧸ Q :=
  Ideal.Quotient.mk Q (integralGenericLaguerreRoot ℚ L n x)

omit [Q.IsPrime] in
/-- Reduction of the generic root equation is the specialized Laguerre
root equation, with its rational parameter and coefficients unchanged. -/
theorem laguerreReducedRoot_isRoot (n : ℕ)
    (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    (H n (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q) s)).IsRoot
      (laguerreReducedRoot L Q n x) := by
  let π : integralClosure ℚ[X] L →+* (integralClosure ℚ[X] L) ⧸ Q := Ideal.Quotient.mk Q
  have hr := (integralGenericLaguerreRoot_isRoot ℚ L n x).map
    (S := (integralClosure ℚ[X] L) ⧸ Q) (f := π)
  have hm := Laguerre.map_H (S := (integralClosure ℚ[X] L) ⧸ Q)
    π n (algebraMap ℚ[X] (integralClosure ℚ[X] L) X)
  rw [hm] at hr
  simpa only [π, laguerreParameter_reduction L s Q, laguerreReducedRoot] using hr

private theorem rising_rat_pos {s : ℚ} (hs : 0 < s) (n : ℕ) : 0 < rising s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rising_succ]; exact mul_pos ih (by positivity)

/-- Every actual generic root has nonzero reduction at a positive
rational parameter. -/
theorem laguerreReducedRoot_ne_zero (hs : 0 < s) (n : ℕ)
    (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    laguerreReducedRoot L Q n x ≠ 0 := by
  have hr := (laguerreReducedRoot_isRoot L s Q n x).eq_zero
  intro hz
  rw [hz] at hr
  have hr' : rising (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q) s) n = 0 := by
    rw [Laguerre.eval_zero_H n (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q) s)] at hr
    exact hr
  rw [← map_rising] at hr'
  exact (rising_rat_pos hs n).ne'
    ((algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q)).injective (by simpa using hr'))

/-- No integral generic root belongs to a prime over a positive
rational parameter. -/
theorem integralGenericLaguerreRoot_not_mem (hs : 0 < s) (n : ℕ)
    (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    integralGenericLaguerreRoot ℚ L n x ∉ Q := by
  intro hx
  exact laguerreReducedRoot_ne_zero L s Q hs n x
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

/-- Distinct generic roots remain distinct under actual reduction at
every positive rational parameter. -/
theorem laguerreReducedRoot_injective (hs : 0 < s) (n : ℕ) :
    Function.Injective (laguerreReducedRoot L Q n) := by
  intro x y hxy
  have : CharZero ((integralClosure ℚ[X] L) ⧸ Q) :=
    Algebra.charZero_of_charZero ℚ _
  have hi : integralGenericLaguerreRoot ℚ L n y =
      integralGenericLaguerreRoot ℚ L n x :=
    root_eq_of_sub_mem_of_derivative_not_mem Q
      (integralGenericLaguerreRoot_isRoot ℚ L n x)
      (integralGenericLaguerreRoot_isRoot ℚ L n y)
      ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hxy.symm)
      (generic_laguerre_derivative_not_mem Q
        (integralGenericLaguerreRoot_isRoot ℚ L n x)
        (integralGenericLaguerreRoot_not_mem L s Q hs n x))
  apply Subtype.ext
  exact (congrArg (fun z : integralClosure ℚ[X] L ↦ (z : L)) hi).symm

/-- The actual ideal inertia group in a generic Laguerre splitting field
is trivial above every positive rational parameter. -/
theorem generic_laguerre_positive_inertia_eq_bot (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    Q.inertia Gal(L / RatFunc ℚ) = ⊥ := by
  have : CharZero ((integralClosure ℚ[X] L) ⧸ Q) :=
    Algebra.charZero_of_charZero ℚ _
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have he : g.toAlgHom = (1 : Gal(L / RatFunc ℚ)).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L
      (genericLaguerrePolynomial ℚ n))
    intro x hx
    have hf := generic_inertia_fixes_laguerre_unit_root Q
      (integralGenericLaguerreRoot_isRoot ℚ L n ⟨x, hx⟩)
      (integralGenericLaguerreRoot_not_mem L s Q hs n ⟨x, hx⟩)
      g hg (smul_algebraMap g X)
    exact congrArg (fun z : integralClosure ℚ[X] L ↦ (z : L)) hf
  exact AlgEquiv.coe_toAlgHom_injective he

/-- Schur's specialized discriminant is nonzero in every positive
degree at a positive rational parameter. -/
theorem positive_laguerre_discriminant_ne_zero (hs : 0 < s) (n : ℕ) :
    (H (n + 1) s).discr ≠ 0 :=
  (GaloisSign.discr_ne_zero_iff_separable _ (monic_H ..) (by simp)).mpr
    (Effective.separable_H_of_positive n hs)

/-- The generic polynomial is separable, including the constant
polynomial in degree zero. -/
theorem genericLaguerrePolynomial_separable (n : ℕ) :
    (genericLaguerrePolynomial ℚ n).Separable := by
  by_cases hn : n = 0
  · simp [hn, genericLaguerrePolynomial]
  · exact (Effective.generic_irreducible (K := ℚ) (Nat.pos_of_ne_zero hn)).separable

/-- The fixed-field prime criterion at a positive Laguerre fiber has no
unramifiedness premise: trivial inertia was proved from the polynomial. -/
theorem generic_laguerre_positive_degreeOne_iff_fixed_coset
    [FiniteDimensional (RatFunc ℚ) L] [IsGalois (RatFunc ℚ) L]
    (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)]
    (U : Subgroup Gal(L / RatFunc ℚ)) :
    (∃ P : (laguerreParameterPrime s).primesOver
        (integralClosure ℚ[X] (IntermediateField.fixedField U)),
      P.1.inertiaDeg ℚ[X] = 1) ↔
      ∃ x : Gal(L / RatFunc ℚ) ⧸ U,
        ∀ d : stabilizer Gal(L / RatFunc ℚ) Q, d • x = x :=
  Effective.fixedField_exists_degreeOne_prime_iff_fixed_coset ℚ[X] (RatFunc ℚ) L
    U (laguerreParameterPrime s) Q (generic_laguerre_positive_inertia_eq_bot L s Q hs n)

end Laguerre
