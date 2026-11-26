import Laguerre.FactorPacketEnergy
import Laguerre.UniformArithmetic
import Laguerre.LogarithmicFormsFibers
import Laguerre.SmallParameter
import Laguerre.RootGapUniform

/-!
# Uniform irreducibility after the Farey estimate

The tangent and Farey restrictions below concern actual rational divisors.
Both are proved in the project. Consequently the uniform irreducibility
argument needs only the small-parameter range and the height of reducible
specializations. In the large-parameter range even the former is unnecessary.

The complete small-parameter theorem now supplies the general root gap,
the quantitative prime number theorem, and the prime-square obstruction
internally. Uniform irreducibility for all positive integral parameters
therefore requires only the explicitly stated prime specialization of
Matveev's estimate. Earlier interfaces are retained for compatibility.
-/

namespace Laguerre

/-- The Farey alternative in the `SmallFactor` interface used by the
uniform argument. All local and global energy data are supplied internally. -/
theorem farey_smallFactor {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    {d : ℕ} (hd : SmallFactor n s d) :
    d < 4800 ∨ ((n:ℝ)/4800)^(1/4:ℝ) <
      Real.log ((s:ℝ)+n) / Real.log n := by
  have hn2 : 2 ≤ n := by
    by_contra! h
    have hn1 : n = 1 := by omega
    norm_num [hn1] at hu
  obtain ⟨hd0, hdhalf, f, hf, rfl, hdiv⟩ := hd
  rcases farey_factor_degree hn2 hs hu hbig hf hdiv hd0 hdhalf with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr h

/-- Proposition 3.21 with both factor-degree restrictions discharged.
The two remaining inputs are the small-parameter range and the height
of a reducible specialization. -/
theorem irreducible_from_two_estimates (n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ))
    (hsmall : (s:ℝ) < (n:ℝ)^(5/2:ℝ) → Irreducible (H n (s:ℚ)))
    (hheight : ¬ Irreducible (H n (s:ℚ)) →
      Real.log (s:ℝ) < (n:ℝ)^(1/8:ℝ)) :
    Irreducible (H n (s:ℚ)) := by
  apply irreducible_from_three_estimates n s hn hs hu hsmall hheight
  exact fun hbig _ hd => farey_smallFactor hn hs hu hbig hd

/-- In the range `s ≥ n^(5/2)`, the height bound alone closes the
irreducibility argument: the tangent lower bound contradicts both
alternatives of the proved Farey dichotomy. -/
theorem large_parameter_irreducible_of_height {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hu : 10000 ≤ Real.log (n:ℝ))
    (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    (hheight : ¬ Irreducible (H n (s:ℚ)) →
      Real.log (s:ℝ) < (n:ℝ)^(1/8:ℝ)) :
    Irreducible (H n (s:ℚ)) := by
  exact irreducible_from_two_estimates n s hn hs hu
    (fun hsmall => False.elim (hsmall.not_ge hbig)) hheight

/-- An explicit degree cutoff supplies the logarithmic size condition. -/
theorem log_degree_of_exp_threshold {n : ℕ} (hn : 3^10000 ≤ n) :
    0 < n ∧ 10000 ≤ Real.log (n:ℝ) := by
  have hn' : (3:ℝ)^10000 ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := (pow_pos (by decide : 0 < 3) _).trans_le hn
  have hlog3 : (1:ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  refine ⟨hn0, ?_⟩
  have h := Real.log_le_log (by positivity) hn'
  rw [Real.log_pow] at h
  norm_num at h
  linarith

/-- Uniform irreducibility throughout the entire range `s ≥ n^(5/2)`.
Matveev's prime-logarithm estimate is the only mathematical hypothesis
not proved by this development. No family-specific factor or energy
estimate remains as an argument. -/
theorem large_parameter_irreducible_of_matveev (hMat : MatveevPrimeEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n:ℝ)^(5/2:ℝ) ≤ s → Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nh, height⟩ := reducible_height_of_matveev hMat (ε := 1/8) (by norm_num)
  refine ⟨max Nh (3^10000), ?_⟩
  intro n s hn hs hbig
  obtain ⟨hn0, hu⟩ := log_degree_of_exp_threshold ((le_max_right ..).trans hn)
  exact large_parameter_irreducible_of_height hn0 hs hu hbig
    (height n s ((le_max_left ..).trans hn) hs)

/-- Uniform irreducibility reduced to the prime case of Matveev and the
single remaining family-specific range `s < n^(5/2)`. -/
theorem uniform_irreducible_of_small_parameter (hMat : MatveevPrimeEstimate)
    (Nsmall : ℕ)
    (small : ∀ n s : ℕ, Nsmall ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) → Irreducible (H n (s:ℚ))) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nlarge, large⟩ := large_parameter_irreducible_of_matveev hMat
  refine ⟨max Nsmall Nlarge, ?_⟩
  intro n s hn hs
  rcases lt_or_ge (s:ℝ) ((n:ℝ)^(5/2:ℝ)) with hsmall | hlarge
  · exact small n s ((le_max_left ..).trans hn) hs hsmall
  · exact large n s ((le_max_right ..).trans hn) hs hlarge

/-- Uniform irreducibility with the small-parameter arithmetic argument
fully supplied. Only the stated geometric gap and Matveev's prime-logarithm
estimate remain as hypotheses. The gap is needed only for the indicated
positive integral parameter range. -/
theorem uniform_irreducible_of_root_gap (hMat : MatveevPrimeEstimate)
    (Nroot : ℕ)
    (gap : ∀ n s : ℕ, Nroot ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      ∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nsmall, small⟩ := exists_small_parameter_irreducible_of_gap
  apply uniform_irreducible_of_small_parameter hMat (max Nroot Nsmall)
  intro n s hn hs hsmall
  exact small n s ((le_max_right ..).trans hn) hs hsmall
    (gap n s ((le_max_left ..).trans hn) hs hsmall)

/-- Uniform irreducibility from the local crossing-sign statement and the
prime specialization of Matveev. The boundary extension, Hermite coverage,
maximum principle, Schur root gap, and small-parameter arithmetic are all
supplied by proved theorems. The local sign remains an explicit input of this earlier interface. -/
theorem uniform_irreducible_of_crossing_signs (hMat : MatveevPrimeEstimate)
    (Ncross : ℕ)
    (hcross : ∀ n : ℕ, Ncross ≤ n → RootModulusCrossingSignSamples n) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s:ℚ)) :=
  uniform_irreducible_of_root_gap hMat Ncross
    (uniform_quarter_root_gap_of_crossing_samples Ncross hcross)

/-- The complete small-parameter irreducibility theorem. All analytic
root-gap and prime-distribution inputs are supplied by proved theorems. -/
theorem exists_small_parameter_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) → Irreducible (H n (s:ℚ)) := by
  obtain ⟨N, hsmall⟩ := exists_small_parameter_irreducible_of_gap
  exact ⟨N, fun n s hn hs hsize =>
    hsmall n s hn hs hsize (fun z hz => quarter_root_gap_nat n s hs hz)⟩

/-- Uniform irreducibility for all positive integral parameters. The prime
specialization of Matveev is the sole remaining mathematical input; the
general root gap and all family-specific arithmetic estimates are proved. -/
theorem uniform_irreducible_of_matveev (hMat : MatveevPrimeEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nsmall, hsmall⟩ := exists_small_parameter_irreducible
  exact uniform_irreducible_of_small_parameter hMat Nsmall hsmall

end Laguerre
