import Laguerre.QuadraticHeight
import Laguerre.UniformArithmetic
import Laguerre.LogarithmicFormsFibers
import Laguerre.UniformIrreducibility
import Laguerre.AlternatingReduction
import Laguerre.AlternatingArithmeticReduction
import Laguerre.RootModulusGap

/-!
# Historical assembly interfaces for the uniform theorem

This file retains earlier assembly interfaces, including
`uniform_from_matveev_and_three_group_estimates`.
The root gap, actual boundary sign, both parameter ranges of irreducibility,
pair-block exclusion, many-block height bound, cubic alternating containment,
full subpower block obstruction, and real quadratic block bound are supplied
internally. The universal rational Matveev estimate and three residual group
estimates remain explicit mathematical hypotheses.

Their thresholds are explicit expressions in common thresholds for the
supplied estimates. The unconditional effective arithmetic endpoint is
`theorem_one_one_effective` in `TheoremOneOne`: its import graph supplies both the
scalar and simultaneous logarithm estimates. The declarations in this
file remain useful compatibility and intermediate assembly interfaces.
-/
namespace Laguerre

/-- The four arithmetic estimates used to finish Proposition 3.21. -/
structure IrreducibilityInputs (n s : ℕ) : Prop where
  small_parameter : (s : ℝ) < (n : ℝ)^(5/2 : ℝ) → Irreducible (H n (s : ℚ))
  height : ¬ Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ)
  tangent : (n : ℝ)^(5/2 : ℝ) ≤ s → ∀ d, SmallFactor n s d →
    (n : ℝ) / (16*(Real.log ((s : ℝ)+n) / Real.log n)) < d
  farey : (n : ℝ)^(5/2 : ℝ) ≤ s → ∀ d, SmallFactor n s d →
    d < 4800 ∨ ((n : ℝ)/4800)^(1/4 : ℝ) < Real.log ((s : ℝ)+n) / Real.log n

private theorem eventually_log_degree {n : ℕ} (hb : 3^10000 ≤ n) :
    0 < n ∧ 10000 ≤ Real.log (n : ℝ) := by
  have hb' : (3:ℝ)^10000 ≤ n := by exact_mod_cast hb
  have hn : 0 < n := (pow_pos (by decide : 0 < 3) _).trans_le hb
  have hlog3 : (1:ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  refine ⟨hn, ?_⟩
  have h := Real.log_le_log (by positivity) hb'
  rw [Real.log_pow] at h
  norm_num at h
  linarith

/-- The conditional assembly of Theorem 1.1, with all quantitative
and group-theoretic inputs exposed in the type. -/
theorem uniform_from_estimates (Nirr Ngal A : ℕ)
    (irr : ∀ n s : ℕ, Nirr ≤ n → 0 < s → IrreducibilityInputs n s)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s → AlternatingInputs n s A) :
    UniformFrom (max (max Nirr (3^10000)) (max Ngal (galoisComparisonThreshold A))) := by
  apply uniformFrom_max
  · intro n s hn hs
    obtain ⟨hn0,hlog⟩ := eventually_log_degree ((le_max_right ..).trans hn)
    have h := irr n s ((le_max_left ..).trans hn) hs
    exact irreducible_of_four_estimates n s hn0 hs hlog h.small_parameter h.height h.tangent h.farey
  · exact alternating_from_common_threshold A Ngal gal

/-- The earlier two-estimate interface, retained for compatibility. The
Farey field now has a proof in `farey_smallFactor`; the newest main theorem
does not ask the caller to provide it. -/
structure RemainingIrreducibilityInputs (n s : ℕ) : Prop where
  small_parameter : (s:ℝ) < (n:ℝ)^(5/2:ℝ) → Irreducible (H n (s:ℚ))
  farey : (n:ℝ)^(5/2:ℝ) ≤ s → ∀ d, SmallFactor n s d →
    d < 4800 ∨ ((n:ℝ)/4800)^(1/4:ℝ) < Real.log ((s:ℝ)+n) / Real.log n

/-- An earlier reduction of Theorem 1.1 to the prime case of Matveev, two
factor estimates, and the group estimates. The height of
reducible fibers, the tangent factor-degree bound and the real quadratic
block bound are derived inside this proof. -/
theorem uniform_from_remaining_estimates (hMat : MatveevPrimeEstimate) (Nirr Ngal A : ℕ)
    (irr : ∀ n s : ℕ, Nirr ≤ n → 0 < s → RemainingIrreducibilityInputs n s)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s → RemainingAlternatingInputs n s A) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nh, height⟩ := reducible_height_of_matveev hMat (ε := 1/8) (by norm_num)
  let N₁ := max (max Nh Nirr) (3^10000)
  let N₂ := max Ngal (galoisComparisonThreshold A)
  refine ⟨max N₁ N₂, uniformFrom_max N₁ N₂ ?_ ?_⟩
  · intro n s hn hs
    have hcut : max Nh Nirr ≤ n := (le_max_left ..).trans hn
    obtain ⟨hn0,hlog⟩ := eventually_log_degree ((le_max_right ..).trans hn)
    have h := irr n s ((le_max_right ..).trans hcut) hs
    exact irreducible_from_three_estimates n s hn0 hs hlog h.small_parameter
      (height n s ((le_max_left ..).trans hcut) hs) h.farey
  · apply alternating_from_common_threshold
    intro n s hn hs
    exact { gal n s hn hs with
      real_quadratic := fun hf B hc _ hr => real_quadratic_block_height hs hf B hc hr }

/-- The earlier assembly of Theorem 1.1. The large-parameter factor-energy
estimates are proved, so the only family-specific irreducibility assumption
is the range `s < n^(5/2)`. The prime-logarithm theorem and the seven entries
of `RemainingAlternatingInputs` remain explicit hypotheses, not axioms. -/
theorem uniform_from_small_parameter_and_group_estimates
    (hMat : MatveevPrimeEstimate) (Nsmall Ngal A : ℕ)
    (small : ∀ n s : ℕ, Nsmall ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) → Irreducible (H n (s:ℚ)))
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s → RemainingAlternatingInputs n s A) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nirr, hirr⟩ := uniform_irreducible_of_small_parameter hMat Nsmall small
  refine ⟨max Nirr (max Ngal (galoisComparisonThreshold A)),
    uniformFrom_max Nirr (max Ngal (galoisComparisonThreshold A)) hirr ?_⟩
  apply alternating_from_common_threshold
  intro n s hn hs
  exact { gal n s hn hs with
    real_quadratic := fun hf B hc _ hr => real_quadratic_block_height hs hf B hc hr }

/-- An assembly of Theorem 1.1 with the earlier group interface. The small-parameter
arithmetic, including its shrinking prime intervals, is proved internally.
The remaining irreducibility hypotheses are the displayed root gap and
Matveev's prime-logarithm estimate. The seven group estimates are exposed
by `RemainingAlternatingInputs`; none is introduced as an axiom. -/
theorem uniform_from_root_gap_and_group_estimates
    (hMat : MatveevPrimeEstimate) (Nroot Ngal A : ℕ)
    (gap : ∀ n s : ℕ, Nroot ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      ∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s → RemainingAlternatingInputs n s A) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nirr, hirr⟩ := uniform_irreducible_of_root_gap hMat Nroot gap
  refine ⟨max Nirr (max Ngal (galoisComparisonThreshold A)),
    uniformFrom_max Nirr (max Ngal (galoisComparisonThreshold A)) hirr ?_⟩
  apply alternating_from_common_threshold
  intro n s hn hs
  exact { gal n s hn hs with
    real_quadratic := fun hf B hc _ hr => real_quadratic_block_height hs hf B hc hr }

/-- An earlier reduction of Theorem 1.1. Cubic alternating containment and
the full subpower block obstruction are proved internally. The input record
exposes five group estimates needed only for irreducible specializations above
the cubic range. The displayed root gap and the prime
case of Matveev are the remaining irreducibility inputs. -/
theorem uniform_from_root_gap_and_reduced_group_estimates
    (hMat : MatveevPrimeEstimate) (Nroot Ngal A : ℕ)
    (gap : ∀ n s : ℕ, Nroot ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      ∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n) < s → ReducedAlternatingInputs n s A) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nirr, hirr⟩ := uniform_irreducible_of_root_gap hMat Nroot gap
  obtain ⟨Nalt, halt⟩ := alternating_from_reduced_group_estimates Ngal A gal
  exact ⟨max Nirr Nalt, uniformFrom_max Nirr Nalt hirr halt⟩

/-- Uniform irreducibility needs only the universal rational Matveev
estimate and the boundary sign for actual modulus continuations. The
boundary limits, full-slit asymptotics, root gap, and factor estimates
are derived internally. -/
theorem uniform_irreducible_of_modulus_boundary_sign
    (hMat : MatveevRationalEstimate) (Nroot : ℕ)
    (sign : ∀ n : ℕ, Nroot≤n → ModulusBoundarySign n) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → Irreducible (H n (s:ℚ)) := by
  apply uniform_irreducible_of_root_gap hMat.prime Nroot
  intro n s hn hs _ z hz
  exact quarter_root_gap_of_modulus_boundary_sign (sign n hn) hs hz

/-- The current main reduction with a root-gap input. The many-block
height estimate is proved from the rational Matveev hypothesis; the three
remaining group estimates apply only to irreducible specializations above
the cubic range. -/
theorem uniform_from_root_gap_and_three_group_estimates
    (hMat : MatveevRationalEstimate) (Nroot Ngal : ℕ)
    (gap : ∀ n s : ℕ, Nroot≤n → 0<s →
      (s:ℝ)<(n:ℝ)^(5/2:ℝ) →
      ∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4<‖z‖-(s:ℝ)+1)
    (gal : ∀ n s : ℕ, Ngal≤n → 0<s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n)<s → ResidualAlternatingInputs n s) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nirr,hirr⟩ := uniform_irreducible_of_root_gap hMat.prime Nroot gap
  obtain ⟨Nalt,halt⟩ := alternating_from_matveev_and_three_group_estimates hMat Ngal gal
  exact ⟨max Nirr Nalt,uniformFrom_max Nirr Nalt hirr halt⟩

/-- An earlier reduction of Theorem 1.1. All its additional
mathematical assumptions appear in the type: one universal logarithmic-form
bound, the actual modulus boundary sign, and three group estimates. This is
a conditional theorem, not a claim that those assumptions are proved. -/
theorem uniform_from_boundary_sign_and_group_estimates
    (hMat : MatveevRationalEstimate) (Nroot Ngal : ℕ)
    (sign : ∀ n : ℕ, Nroot≤n → ModulusBoundarySign n)
    (gal : ∀ n s : ℕ, Ngal≤n → 0<s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n)<s → ResidualAlternatingInputs n s) :
    ∃ N : ℕ, UniformFrom N := by
  apply uniform_from_root_gap_and_three_group_estimates hMat Nroot Ngal
  · intro n s hn hs _ z hz
    exact quarter_root_gap_of_modulus_boundary_sign (sign n hn) hs hz
  · exact gal

/-- Theorem 1.1 reduced to the local analytic crossing sign, the prime
case of Matveev, and the five remaining group estimates. Global root
coverage, boundary limits, interval transport, the half-plane maximum
principle, and the root-gap implication are proved internally. -/
theorem uniform_from_crossing_signs_and_reduced_group_estimates
    (hMat : MatveevPrimeEstimate) (Ncross Ngal A : ℕ)
    (hcross : ∀ n : ℕ, Ncross ≤ n → RootModulusCrossingSignSamples n)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n) < s → ReducedAlternatingInputs n s A) :
    ∃ N : ℕ, UniformFrom N :=
  uniform_from_root_gap_and_reduced_group_estimates hMat Ncross Ngal A
    (uniform_quarter_root_gap_of_crossing_samples Ncross hcross) gal

/-- The five-field compatibility reduction of Theorem 1.1. All family-specific estimates
needed for irreducibility, including the uniform root gap, are proved.
The remaining explicit inputs are Matveev's prime-logarithm estimate and
the five group estimates for irreducible parameters above the cubic range. -/
theorem uniform_from_matveev_and_reduced_group_estimates
    (hMat : MatveevPrimeEstimate) (Ngal A : ℕ)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n) < s → ReducedAlternatingInputs n s A) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nirr, hirr⟩ := uniform_irreducible_of_matveev hMat
  obtain ⟨Nalt, halt⟩ := alternating_from_reduced_group_estimates Ngal A gal
  exact ⟨max Nirr Nalt, uniformFrom_max Nirr Nalt hirr halt⟩

/-- The three-field compatibility reduction of Theorem 1.1. The general root gap
and all family-specific irreducibility estimates are proved internally.
The many-block height estimate follows from the same universal rational
Matveev input, and blocks of size two are excluded unconditionally in the
required range. Exactly the three displayed group estimates are inputs to
this interface. The stronger assembly is in `Laguerre.MainUniversal`. -/
theorem uniform_from_matveev_and_three_group_estimates
    (hMat : MatveevRationalEstimate) (Ngal : ℕ)
    (gal : ∀ n s : ℕ, Ngal≤n → 0<s →
      Irreducible (H n (s:ℚ)) →
      (n:ℝ)^3/(10*Real.log n)<s → ResidualAlternatingInputs n s) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Nirr,hirr⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Nalt,halt⟩ := alternating_from_matveev_and_three_group_estimates hMat Ngal gal
  exact ⟨max Nirr Nalt,uniformFrom_max Nirr Nalt hirr halt⟩

end Laguerre
