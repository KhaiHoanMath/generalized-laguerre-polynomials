import Laguerre.AppellIrreducibility
import Laguerre.AppellIrreducibilityRational
import Laguerre.CompositumNormalization
import Laguerre.CompositumLaguerre
import Laguerre.RungeArithmeticFixedField
import Laguerre.TrimmedCompositeInertia

/-!
# Application statement contracts

These contracts specify the actual polynomial and field conclusions of the
new application modules independently of their proof implementations.

The Appell thresholds here are existential. The compositum contracts allow
arbitrary separable polynomials and derive the Laguerre hypotheses from the
uniform theorem. The Runge contracts concern actual arithmetic prime fibers
and residue actions; they do not assert an effective integral-point bound.
-/

noncomputable section

open Polynomial Laguerre MulAction
open NumberField IsDedekindDomain
open scoped Classical Pointwise

section Appell

-- The root strip is proved for the actual two-scale polynomial.
example (n : ℕ) (hn : 2 ≤ n) (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    {z : ℂ} (hz : (Appell.family n (s : ℂ) (c : ℂ)).IsRoot z) :
    |z.re + (1 + c) * s| ≤ (1 + c) * (n - 1) :=
  Appell.family_centered_root_strip n hn s c hs hc hz

-- No analytic estimate, trace condition, or factor obstruction is a premise.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n : ℝ) ^ ε ≤ Real.log (s : ℝ) →
      Irreducible (Appell.family n (s : ℚ) 2) :=
  Appell.eventually_family_irreducible hε

-- One threshold works for every scale in the entire specified window.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ Appell.exceptionalScales →
      (c : ℝ) ≤ (n : ℝ) ^ (1 / 3472 : ℝ) →
      ∀ s : ℕ, 0 < s → (n : ℝ) ^ ε ≤ Real.log (s : ℝ) →
      Irreducible (Appell.family n (s : ℚ) (c : ℚ)) :=
  Appell.eventually_irreducible_growing_integral_scales hε

example : Appell.exceptionalScales.Finite ∧ 2 ∉ Appell.exceptionalScales :=
  ⟨Appell.finite_exceptional_scales, Appell.two_not_exceptional⟩

-- The conclusion is the original rational specialization, with every
-- numerator and denominator in the permitted range covered simultaneously.
example {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ Appell.exceptionalScales →
      (c : ℝ) ≤ (n : ℝ) ^ (1 / 3472 : ℝ) →
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (b : ℝ) ≤ (n : ℝ) ^ B → (n : ℝ) ^ ε ≤ Real.log (a : ℝ) →
      Irreducible (Appell.family n ((a : ℚ) / b) (c : ℚ)) :=
  Appell.eventually_family_irreducible_rational_scales hB hε

example {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n a b : ℕ, N ≤ n → 0 < a → 0 < b → a.Coprime b →
      (b : ℝ) ≤ (n : ℝ) ^ B → (n : ℝ) ^ ε ≤ Real.log (a : ℝ) →
      Irreducible (Appell.family n ((a : ℚ) / b) 2) :=
  Appell.eventually_family_irreducible_rational hB hε

end Appell

section GeneralCompositum

variable {ι K E : Type*} [Fintype ι] [Field K] [CharZero K] [Field E] [Algebra K E]
  (f : ι → K[X]) [IsSplittingField K E (∏ i, f i)]
  (hs : ∀ i, (f i).Separable)
  (n : ι → ℕ) (hn : ∀ i, (f i).natDegree = n i)
  (h5 : ∀ i, 5 ≤ n i) (hdeg : Function.Injective n)
  (hA : ∀ i, alternatingGroup ((f i).rootSet (f i).SplittingField) ≤
    (MulAction.toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)).range)

-- There is no monicity, enumeration, generation, or discriminant-independence premise.
example : Gal(E/K) ≃*
    Independence.discriminantParitySubgroup n (fun i => (f i).discr) :=
  Independence.splittingFieldCompositumEquiv_of_separable f hs n hn h5 hdeg hA

example : Module.finrank K E =
    2 ^ Independence.squareclassRank (fun i => (f i).discr) *
      ∏ i, ((n i).factorial / 2) :=
  Independence.splittingField_compositum_degree_of_separable f hs n hn h5 hdeg hA

-- This contract exposes the complete parity condition in the target subgroup.
example (x : ∀ i, Equiv.Perm (Fin (n i))) :
    x ∈ Independence.discriminantParitySubgroup n (fun i => (f i).discr) ↔
      ∀ s : Finset ι, IsSquare (∏ i ∈ s, (f i).discr) →
        ∏ i ∈ s, Equiv.Perm.sign (x i) = 1 := Iff.rfl

end GeneralCompositum

section LaguerreCompositum

variable {ι : Type*} [Fintype ι] (n s : ι → ℕ)
  (hn : ∀ i, max theoremOneOneCutoff 5 ≤ n i)
  (hs : ∀ i, 0 < s i) (hdeg : Function.Injective n)

-- The actual Laguerre application has no individual Galois-group premise.
example : (∏ i, H (n i) (s i : ℚ)).Gal ≃*
    Independence.discriminantParitySubgroup n
      (fun i => (H (n i) (s i : ℚ)).discr) :=
  laguerreCompositumEquiv n s hn hs hdeg

example : Module.finrank ℚ (∏ i, H (n i) (s i : ℚ)).SplittingField =
    2 ^ Independence.squareclassRank (fun i => (H (n i) (s i : ℚ)).discr) *
      ∏ i, ((n i).factorial / 2) :=
  laguerre_compositum_degree n s hn hs hdeg

end LaguerreCompositum

-- An empty family gives degree one, rather than a spurious final division by two.
example : Module.finrank ℚ (∏ i : Fin 0, H i.val (1 : ℚ)).SplittingField = 1 := by
  have h := laguerre_compositum_degree (ι := Fin 0) Fin.val (fun _ => 1)
    (fun i => Fin.elim0 i) (fun _ => Nat.zero_lt_one)
    (fun i => Fin.elim0 i)
  simpa [Independence.squareclassRank] using h

section ArithmeticPrimeFibers

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (H : Subgroup Gal(L/K)) (p : Ideal A) (Q : Ideal (integralClosure A L))
  [Q.IsPrime] [Q.LiesOver p]

-- The left side is the integral closure in the actual intermediate fixed field.
example : p.primesOver (integralClosure A (IntermediateField.fixedField H)) ≃
    orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ H) :=
  Effective.fixedFieldPrimesEquivDecompositionOrbits A K L H p Q

example : Nat.card (p.primesOver (integralClosure A (IntermediateField.fixedField H))) =
    Nat.card (orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ H)) :=
  Effective.card_primesOver_fixedField_eq_orbits A K L H p Q

-- Finiteness ensures that these natural cardinalities count actual finite fibers.
example : Finite (p.primesOver (integralClosure A (IntermediateField.fixedField H))) :=
  Finite.of_equiv (orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ H))
    (Effective.fixedFieldPrimesEquivDecompositionOrbits A K L H p Q).symm

-- Trivial actual inertia is the unramified premise; the degree-one criterion is a conclusion.
example [Algebra ℚ A] (hI : Q.inertia Gal(L/K) = ⊥) :
    (∃ P : p.primesOver (integralClosure A (IntermediateField.fixedField H)),
      P.1.inertiaDeg A = 1) ↔
      ∃ x : Gal(L/K) ⧸ H, ∀ d : stabilizer Gal(L/K) Q, d • x = x :=
  Effective.fixedField_exists_degreeOne_prime_iff_fixed_coset A K L H p Q hI

-- The isomorphism reduces actual automorphisms; an abstract residue action is not supplied.
example (hI : Q.inertia Gal(L/K) = ⊥) :
    ∃ e : stabilizer Gal(L/K) Q ≃* Gal(((integralClosure A L) ⧸ Q)/(A ⧸ p)),
      ∀ (d : stabilizer Gal(L/K) Q) (b : integralClosure A L),
        e d (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q ((d : Gal(L/K)) • b) := by
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  have : IsGaloisGroup Gal(L/K) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing Gal(L/K) A (integralClosure A L) K L
  exact ⟨Effective.unramifiedDecompositionEquivQuotientAut A (integralClosure A L)
    Gal(L/K) p Q hI, fun d b =>
      Effective.unramifiedDecompositionEquivQuotientAut_apply A (integralClosure A L)
        Gal(L/K) p Q hI d b⟩

end ArithmeticPrimeFibers

section TrimmedInertia

variable (n u : ℕ) [NumberField (Trimmed.rationalPolynomial n u).SplittingField]
  (N p : ℕ) (hp : p.Prime)
  (w : HeightOneSpectrum (𝓞 (Trimmed.rationalPolynomial n u).SplittingField))
  [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
  (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u + N)

-- Composite node width and arbitrary positive height are allowed.
example : Nat.card (w.asIdeal.inertia (Trimmed.rationalPolynomial n u).Gal) =
    N / Nat.gcd N (padicValNat p (u + N)) :=
  Trimmed.node_inertia_card n u N p hp w hnp hN0 hN hnode

-- The actual generator, its exact order, every packet period, and the
-- nontrivial cycle multiset are all conclusions.
example :
    let d := N / Nat.gcd N (padicValNat p (u + N))
    let I := w.asIdeal.inertia (Trimmed.rationalPolynomial n u).Gal
    let X := (Trimmed.rationalPolynomial n u).rootSet
      (Trimmed.rationalPolynomial n u).SplittingField
    ∃ g : I, Subgroup.zpowers g = ⊤ ∧ orderOf g = d ∧
      (∀ x ∈ Trimmed.inertiaPacket n u w,
        Function.minimalPeriod (MulAction.toPermHom I X g) x = d) ∧
      (MulAction.toPermHom I X g).cycleType =
        if d = 1 then 0 else Multiset.replicate (Nat.gcd N (padicValNat p (u + N))) d :=
  Trimmed.exists_node_inertia_generator n u N p hp w hnp hN0 hN hnode

end TrimmedInertia

-- This public application supplies the number-field structure and prime
-- above p internally; neither an inertia model nor coprimality is assumed.
example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u + N) :
    let f := Trimmed.rationalPolynomial n u
    let d := N / Nat.gcd N (padicValNat p (u + N))
    ∃ g : f.Gal, orderOf g = d ∧
      (MulAction.toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).cycleType =
        if d = 1 then 0 else Multiset.replicate (Nat.gcd N (padicValNat p (u + N))) d :=
  Trimmed.exists_galois_node_cycle_type n u N p hp hnp hN0 hN hnode

#print axioms Laguerre.Appell.family_centered_root_strip
#print axioms Laguerre.Appell.eventually_family_irreducible
#print axioms Laguerre.Appell.eventually_irreducible_growing_integral_scales
#print axioms Laguerre.Appell.finite_exceptional_scales
#print axioms Laguerre.Appell.eventually_family_irreducible_rational_scales
#print axioms Laguerre.Appell.eventually_family_irreducible_rational
#print axioms Laguerre.Independence.squareRelationSpace_compositumMonic
#print axioms Laguerre.Independence.splittingFieldCompositumEquiv_of_separable
#print axioms Laguerre.Independence.splittingField_compositum_degree_of_separable
#print axioms Laguerre.laguerreCompositumEquiv
#print axioms Laguerre.laguerre_compositum_degree
#print axioms Laguerre.Effective.fixedFieldPrimesEquivDecompositionOrbits
#print axioms Laguerre.Effective.card_primesOver_fixedField_eq_orbits
#print axioms Laguerre.Effective.fixedField_exists_degreeOne_prime_iff_fixed_coset
#print axioms Laguerre.Effective.unramifiedDecompositionEquivQuotientAut
#print axioms Laguerre.Effective.unramifiedDecompositionEquivQuotientAut_apply
#print axioms Laguerre.Trimmed.node_inertia_card
#print axioms Laguerre.Trimmed.exists_node_inertia_generator
#print axioms Laguerre.Trimmed.exists_galois_node_cycle_type
