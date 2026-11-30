import Laguerre.TheoremOneOne
import Laguerre.CorollaryOneTwo
import Laguerre.RootModulusMain
import Laguerre.RootModulusSharpMain
import Laguerre.LowDegreeArithmetic
import Laguerre.GenericGalois
import Laguerre.EffectiveRungeGroups
import Laguerre.RungeArithmeticFixedField
import BakerWustholz.BenchmarkContract

/-!
# Main-result statement contracts

The examples below check the public mathematical conclusions independently
of their proof implementations. Galois images are actual root actions, the
root-modulus representation uses its integral kernel explicitly, and the
sharp support endpoint is written in terms of the ordered branch index.

The Corollary 1.2 contracts check global Galois-exception finiteness,
the exact executable membership test, and the bounded rows. The final
sections also check the finite-group and arithmetic prime-fiber criteria.
A computable global Runge cutoff and complete enumeration remain unfinished.
-/

noncomputable section

open Laguerre Polynomial Set Filter MeasureTheory MulAction
open scoped Classical Topology ContDiff Pointwise
attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

section EffectiveArithmetic

-- The same named computable degree cutoff works for every positive integer s.
example : ∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
    Irreducible (H n (s : ℚ)) ∧
      alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  theorem_one_one_effective_explicit

example (n s : ℕ) : (n, s) ∈ effectiveReduciblePairs ↔
    0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ)) :=
  mem_effectiveReduciblePairs n s

example : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
    ¬Irreducible (H p.1 (p.2 : ℚ))}.Finite :=
  reducible_pairs_finite

example {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hred : ¬Irreducible (H n (s : ℚ))) : s < (n ^ 2 / 4) ^ n :=
  (reducible_parameter_cap hn hs hred).1

-- Each Padé cutoff is on that polynomial's own degree; the other index is free.
example :
    (∀ a b : ℕ, theoremOneOneCutoff ≤ a →
      Irreducible (padeNumerator a b) ∧
        alternatingGroup ((padeNumerator a b).rootSet ℂ) ≤
          (Gal.galActionHom (padeNumerator a b) ℂ).range) ∧
    (∀ a b : ℕ, theoremOneOneCutoff ≤ b →
      Irreducible (padeDenominator a b) ∧
        alternatingGroup ((padeDenominator a b).rootSet ℂ) ≤
          (Gal.galActionHom (padeDenominator a b) ℂ).range) :=
  padeTable_uniform_effective

example (a b : ℕ) :
    (padeNumerator a b).natDegree = a ∧ (padeDenominator a b).natDegree = b ∧
    (padeNumerator a b).eval 0 = 1 ∧ (padeDenominator a b).eval 0 = 1 ∧
    X ^ (a + b + 1) ∣ padeDenominator a b * expTaylor ℚ (a + b) - padeNumerator a b :=
  ⟨padeNumerator_natDegree a b, padeDenominator_natDegree a b,
    padeNumerator_zero a b, padeDenominator_zero a b, padeTable_jet a b⟩

example : ∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
    (n % 4 = 2 ∨ n % 4 = 3) →
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  uniform_symmetric_mod_four_effective

end EffectiveArithmetic

section GaloisExceptions

-- Finiteness concerns the actual specialized root action, with no Runge premise.
example : Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
    ¬(alternatingGroup ((H p.1 (p.2 : ℚ)).rootSet ℂ) ≤
      (Gal.galActionHom (H p.1 (p.2 : ℚ)) ℂ).range)} :=
  galois_exception_pairs_finite

example : Set.Finite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
    (¬Irreducible (H p.1 (p.2 : ℚ)) ∨
      ¬(alternatingGroup ((H p.1 (p.2 : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H p.1 (p.2 : ℚ)) ℂ).range))} :=
  arithmetic_exception_pairs_finite

-- This is a computable definition, with the exact canonical splitting-field degree.
example (n s : ℕ) (hs : 0 < s) : laguerreSplittingDegree n s hs =
    Module.finrank ℚ (H n (s : ℚ)).SplittingField :=
  laguerreSplittingDegree_spec n s hs

example (n s : ℕ) : galoisExceptionTest n s = true ↔
    0 < n ∧ 0 < s ∧
      ¬(alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range) :=
  galoisExceptionTest_eq_true n s

-- The supplied bound is explicit in the specification; no full-row cutoff is hidden.
example (n B s : ℕ) : s ∈ galoisExceptionRowUpTo n B ↔
    s ≤ B ∧ 0 < n ∧ 0 < s ∧
      ¬(alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range) :=
  mem_galoisExceptionRowUpTo n B s

example (n B s : ℕ) : s ∈ arithmeticExceptionRowUpTo n B ↔
    s ≤ B ∧ 0 < n ∧ 0 < s ∧
      (¬Irreducible (H n (s : ℚ)) ∨
        ¬(alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
          (Gal.galActionHom (H n (s : ℚ)) ℂ).range)) :=
  mem_arithmeticExceptionRowUpTo n B s

end GaloisExceptions

section LowDegrees

-- The positive-degree hypothesis excludes H₀ = 1; the linear case is unconditional.
example (s : ℚ) : ¬Irreducible (H 0 s) := by simp

example (s : ℚ) : Irreducible (H 1 s) := irreducible_H_one s

example {n s : ℕ} (hn : 0 < n) (hn4 : n ≤ 4) (hs : 0 < s) :
    Irreducible (H n (s : ℚ)) ∧
      alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  arithmetic_degree_le_four hn hn4 hs

example {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hbad : ¬Irreducible (H n (s : ℚ)) ∨
      ¬(alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range)) : 5 ≤ n :=
  five_le_degree_of_arithmetic_exception hn hs hbad

example {n s : ℕ} (hn : n = 2 ∨ n = 3) (hs : 0 < s) :
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  symmetric_image_degree_two_or_three hn hs

example {s : ℚ} (hs : 0 < s) : Irreducible (H 2 s) := irreducible_H_two hs

-- The Pell equation is an exact image criterion, written without natural subtraction.
example {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range =
        alternatingGroup ((H 4 (s : ℚ)).rootSet ℂ) ↔
      ∃ u : ℕ, (s + 1) ^ 2 = 3 * u ^ 2 + 1 :=
  quartic_galois_image_eq_alternating_iff_pell hs

example {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range = ⊤ ↔
      ¬IsSquare (3 * (s : ℚ) * ((s : ℚ) + 2)) :=
  quartic_galois_image_eq_top_iff hs

end LowDegrees

section GenericSymmetry

local instance (F : Type*) [Field F] (f : F[X]) :
    Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
  ⟨SplittingField.splits f⟩

example (F : Type*) [Field F] [CharZero F] {n : ℕ} (hn : 0 < n) :
    Irreducible (H n (algebraMap F[X] (RatFunc F) X)) :=
  Effective.generic_irreducible hn

-- No Galois extension, root enumeration, or inertia packet is supplied as data.
example (F : Type*) [Field F] [CharZero F] {n : ℕ} (hn : 2 ≤ n) :
    let f : (RatFunc F)[X] := H n (algebraMap F[X] (RatFunc F) X)
    (Gal.galActionHom f f.SplittingField).range = ⊤ :=
  generic_splittingField_galois_image_eq_top F hn

end GenericSymmetry

section RootModulus

-- Every continuous actual root branch has the full representation and all strict signs.
example {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0 < s → (H n (s : ℂ)).IsRoot (f s)) :
    ∃ w : ℂ, ∃ μ : Measure (Icc (0 : ℝ) ((n : ℝ) - 1)),
      aeval w (Hermite.hermite n) = 0 ∧ w.re = 0 ∧
      aeval |w.im| (Polynomial.hermite n) = 0 ∧
      Tendsto (fun s : ℝ => (f s + (s : ℂ)) / (Real.sqrt s : ℂ)) atTop (𝓝 w) ∧
      (fun s : ℝ => f s + (s : ℂ) - w * (Real.sqrt s : ℂ))
        =O[atTop] (fun _ => (1 : ℂ)) ∧
      IsFiniteMeasure μ ∧ μ ≪ volume ∧ μ {t | (t : ℝ) = 0} = 0 ∧
      μ univ = ENNReal.ofReal (((n : ℝ) - 1) / 3 + w.im ^ 2 / 6) ∧
      (∀ s : ℝ, 0 < s → ‖f s‖ = s + ∫ t, s / (s + (t : ℝ)) ∂μ) ∧
      (∀ ν : Measure (Icc (0 : ℝ) ((n : ℝ) - 1)), IsFiniteMeasure ν →
        (∀ s : ℝ, 0 < s → ‖f s‖ = s + ∫ t, s / (s + (t : ℝ)) ∂ν) → ν = μ) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => ‖f s‖ - s) (Ioi 0) ∧
      (∀ s : ℝ, 0 < s → ∀ r : ℕ,
        0 < (-1 : ℝ) ^ r * iteratedDeriv (r + 1) (fun s : ℝ => ‖f s‖ - s) s) ∧
      StrictMonoOn (fun s : ℝ => ‖f s‖ - s) (Ioi 0) ∧
      StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => ‖f s‖ - s) :=
  root_modulus_theorem hn hf hr

-- Existence and branch coverage make the indexed sharp statement nonvacuous.
example {n : ℕ} (hn : 2 ≤ n) : Nonempty (OrderedRootLogFamily n) :=
  exists_orderedRootLogFamily hn

example {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0 < s → (H n (s : ℂ)).IsRoot (f s)) :
    ∃ B : OrderedRootLogFamily n, ∃ i : Fin n,
      ∀ s : ℝ, 0 < s → f s = B.root i s :=
  exists_ordered_root_branch_eq hn hf hr

-- The labels are fixed by their arguments at the origin.
example {n : ℕ} (hn : 2 ≤ n) (B : OrderedRootLogFamily n) (i : Fin n) :
    Tendsto (fun s : ℝ => (B.log i s).im) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * (i.val : ℝ) + 1) * Real.pi / (n : ℝ))) :=
  B.tendsto_log_im_at_origin hn i

example {n : ℕ} (hn : 2 ≤ n) (B : OrderedRootLogFamily n) (i : Fin n) :
    ∃ w : ℂ, aeval w (Hermite.hermite n) = 0 ∧ w.re = 0 ∧
      aeval |w.im| (Polynomial.hermite n) = 0 ∧
      Tendsto (fun s : ℝ => (B.root i s + (s : ℂ)) / (Real.sqrt s : ℂ))
        atTop (𝓝 w) ∧
      (fun s : ℝ => B.root i s + (s : ℂ) - w * (Real.sqrt s : ℂ))
        =O[atTop] (fun _ => (1 : ℂ)) ∧
      IsFiniteMeasure (rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      rootBoundaryCandidateMeasure n (B.modulus i) ≪ volume ∧
      rootBoundaryCandidateMeasure n (B.modulus i) univ =
        ENNReal.ofReal (((n : ℝ) - 1) / 3 + w.im ^ 2 / 6) ∧
      (Measure.map (fun t : Icc (0 : ℝ) ((n : ℝ) - 1) => (t : ℝ))
        (rootBoundaryCandidateMeasure n (B.modulus i))).support =
          Icc 0 ((n - 1 - min i.val (n - 1 - i.val) : ℕ) : ℝ) ∧
      (∀ s : ℝ, 0 < s → ‖B.root i s‖ = s +
        ∫ t, s / (s + (t : ℝ)) ∂rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      (∀ s : ℝ, 0 < s →
        (((n : ℝ) - 1) / 3 + w.im ^ 2 / 6) * s /
            (s + ((n - 1 - min i.val (n - 1 - i.val) : ℕ) : ℝ)) < ‖B.root i s‖ - s ∧
        ‖B.root i s‖ - s < ((n : ℝ) - 1) / 3 + w.im ^ 2 / 6) ∧
      (∀ ν : Measure (Icc (0 : ℝ) ((n : ℝ) - 1)), IsFiniteMeasure ν →
        (∀ s : ℝ, 0 < s → ‖B.root i s‖ = s + ∫ t, s / (s + (t : ℝ)) ∂ν) →
        ν = rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => ‖B.root i s‖ - s) (Ioi 0) ∧
      (∀ s : ℝ, 0 < s → ∀ r : ℕ,
        0 < (-1 : ℝ) ^ r * iteratedDeriv (r + 1) (fun s : ℝ => ‖B.root i s‖ - s) s) ∧
      StrictMonoOn (fun s : ℝ => ‖B.root i s‖ - s) (Ioi 0) ∧
      StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => ‖B.root i s‖ - s) := by
  have hrev : (Fin.rev i).val = n - 1 - i.val := by simp only [Fin.val_rev]; omega
  simpa only [OrderedRootLogFamily.supportLength, hrev, bernsteinExcess] using
    B.sharp_root_modulus_theorem hn i

-- The candidate is the actual boundary-density measure on the real line.
example {n : ℕ} (hn : 2 ≤ n) (B : OrderedRootLogFamily n) (i : Fin n) :
    Measure.map (fun t : Icc (0 : ℝ) ((n : ℝ) - 1) => (t : ℝ))
        (rootBoundaryCandidateMeasure n (B.modulus i)) =
      volume.withDensity (fun t : ℝ => ENNReal.ofReal
        ((upperRootExtension (B.modulus i) (-(t : ℂ))).im / (Real.pi * t))) :=
  B.candidate_map_eq_boundary_density hn i

end RootModulus

section RungeFiniteGroups

example {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : p.Prime) (hgap : p + 3 ≤ Fintype.card X) :
    ∀ G : Subgroup (Equiv.Perm X), IsPreprimitive G X →
      (∃ σ ∈ G, Equiv.Perm.IsCycle σ ∧ orderOf σ = p) →
      alternatingGroup X ≤ G :=
  Effective.jordanPrimeCycle_proved hp hgap

example {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 5 ≤ Fintype.card X) (σ : Equiv.Perm X)
    (D G : Subgroup (Equiv.Perm X)) [IsPretransitive G X]
    (hD : D ≤ Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X)))
    (hσ : σ.cycleType = Multiset.replicate (Fintype.card X / 2) 2)
    (hmiss : ¬alternatingGroup X ≤ G) :
    1 < Nat.card (orbitRel.Quotient D (Equiv.Perm X ⧸ G)) :=
  Effective.multiple_orbits_hermite_inertia_proved hn σ D G hD hσ hmiss

end RungeFiniteGroups

section ArithmeticPrimeFibers

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (G : Subgroup Gal(L/K)) (p : Ideal A) (Q : Ideal (integralClosure A L))
  [Q.IsPrime] [Q.LiesOver p]

-- These are primes in the actual intermediate fixed field's integral closure.
example : p.primesOver (integralClosure A (IntermediateField.fixedField G)) ≃
    orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ G) :=
  Effective.fixedFieldPrimesEquivDecompositionOrbits A K L G p Q

example : Nat.card (p.primesOver (integralClosure A (IntermediateField.fixedField G))) =
    Nat.card (orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ G)) :=
  Effective.card_primesOver_fixedField_eq_orbits A K L G p Q

example : Finite (p.primesOver (integralClosure A (IntermediateField.fixedField G))) :=
  Finite.of_equiv (orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ G))
    (Effective.fixedFieldPrimesEquivDecompositionOrbits A K L G p Q).symm

example [Algebra ℚ A] (hI : Q.inertia Gal(L/K) = ⊥) :
    (∃ P : p.primesOver (integralClosure A (IntermediateField.fixedField G)),
      P.1.inertiaDeg A = 1) ↔
      ∃ x : Gal(L/K) ⧸ G, ∀ d : stabilizer Gal(L/K) Q, d • x = x :=
  Effective.fixedField_exists_degreeOne_prime_iff_fixed_coset A K L G p Q hI

-- The isomorphism is induced by reduction of actual automorphisms.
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

-- The independent universal Baker–Wüstholz benchmark remains part of the gate.
example : BWBenchmarkSpecification.Statement := BWBenchmarkContract.exact_universal_contract

#print axioms Laguerre.theoremOneOneCutoff
#print axioms Laguerre.theorem_one_one_effective_explicit
#print axioms Laguerre.effectiveReduciblePairs
#print axioms Laguerre.mem_effectiveReduciblePairs
#print axioms Laguerre.reducible_pairs_finite
#print axioms Laguerre.padeTable_uniform_effective
#print axioms Laguerre.padeTable_jet
#print axioms Laguerre.uniform_symmetric_mod_four_effective
#print axioms Laguerre.arithmetic_degree_le_four
#print axioms Laguerre.five_le_degree_of_arithmetic_exception
#print axioms Laguerre.symmetric_image_degree_two_or_three
#print axioms Laguerre.quartic_galois_image_eq_alternating_iff_pell
#print axioms Laguerre.quartic_galois_image_eq_top_iff
#print axioms Laguerre.Effective.generic_irreducible
#print axioms Laguerre.generic_splittingField_galois_image_eq_top
#print axioms Laguerre.root_modulus_theorem
#print axioms Laguerre.exists_orderedRootLogFamily
#print axioms Laguerre.exists_ordered_root_branch_eq
#print axioms Laguerre.OrderedRootLogFamily.tendsto_log_im_at_origin
#print axioms Laguerre.OrderedRootLogFamily.sharp_root_modulus_theorem
#print axioms Laguerre.OrderedRootLogFamily.candidate_map_eq_boundary_density
#print axioms Laguerre.Effective.jordanPrimeCycle_proved
#print axioms Laguerre.Effective.multiple_orbits_hermite_inertia_proved
#print axioms Laguerre.Effective.fixedFieldPrimesEquivDecompositionOrbits
#print axioms Laguerre.Effective.card_primesOver_fixedField_eq_orbits
#print axioms Laguerre.Effective.fixedField_exists_degreeOne_prime_iff_fixed_coset
#print axioms Laguerre.Effective.unramifiedDecompositionEquivQuotientAut
#print axioms Laguerre.Effective.unramifiedDecompositionEquivQuotientAut_apply
#print axioms BWBenchmarkContract.exact_universal_contract
