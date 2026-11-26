import Laguerre.RootBoundaryInterval

/-!
# A finite crossing induction for boundary signs

The upper boundary sign on each negative interval is determined by one
sample. A local crossing theorem can produce that sample from the sign on
the preceding interval. This module carries out the finite induction,
starting from the positive-axis normalization.

The actual local crossing-sample statement is an explicit hypothesis here;
this reduction does not supply angular labels or assert their matching.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- A local crossing-sample provider for actual normalized root moduli.
The crossing is at `1-m`, between the preceding interval and the target
interval. This is the precise additional analytic statement needed below. -/
def RootModulusCrossingSignSamples (n : ℕ) : Prop :=
  ∀ F G Q : ℂ → ℂ,
    AnalyticOnNhd ℂ F Complex.slitPlane →
    AnalyticOnNhd ℂ G Complex.slitPlane →
    AnalyticOnNhd ℂ Q Complex.slitPlane →
    (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) →
    (∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ)) →
    ∀ m : ℕ, 0 < m → m < n →
      (∀ x ∈ Ioo (1-(m:ℝ)) (2-(m:ℝ)), 0 ≤ (upperBoundaryExtension Q x).im) →
      ∃ x : ℝ, x ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)) ∧
        0 ≤ (upperBoundaryExtension Q x).im

/-- Finite induction turns local crossing samples into a sign sample on
every required negative interval. -/
theorem root_modulus_interval_samples_of_crossing_samples {n : ℕ}
    {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s)
    (hm : ∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ))
    (hcross : ∀ m : ℕ, 0 < m → m < n →
      (∀ x ∈ Ioo (1-(m:ℝ)) (2-(m:ℝ)), 0 ≤ (upperBoundaryExtension Q x).im) →
      ∃ x : ℝ, x ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)) ∧
        0 ≤ (upperBoundaryExtension Q x).im) :
    ∀ m : ℕ, 0 < m → m < n → ∃ x : ℝ,
      x ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)) ∧ 0 ≤ (upperBoundaryExtension Q x).im := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro hk0 hkn
    have hprevious : ∀ x ∈ Ioo (-(k:ℝ)) (1-(k:ℝ)),
        0 ≤ (upperBoundaryExtension Q x).im := by
      by_cases hk : k=0
      · subst k
        intro x hx
        exact (upperBoundaryExtension_modulus_im_eq_zero_positive hQ hm
          (by simpa using hx.1)).ge
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have hklt : k < n := by omega
        obtain ⟨s₀,hs₀,hbase⟩ := ih hkpos hklt
        exact upperBoundaryExtension_modulus_im_nonneg_interval hkpos hklt
          hF hG hQ hr hs₀ hbase
    apply hcross (k+1) hk0 hkn
    intro x hx
    apply hprevious x
    constructor
    · have h := hx.1
      push_cast at h
      linarith
    · have h := hx.2
      push_cast at h
      linarith

/-- The only additional input in this implication is the explicitly stated
local crossing-sample provider. -/
theorem nonnegativeRootModulusBoundary_of_crossing_samples {n : ℕ}
    (hcross : RootModulusCrossingSignSamples n) : NonnegativeRootModulusBoundary n := by
  apply nonnegativeRootModulusBoundary_of_interval_samples
  intro F G Q hF hG hQ hr hm
  exact root_modulus_interval_samples_of_crossing_samples hF hG hQ hr hm
    (hcross F G Q hF hG hQ hr hm)

/-- A uniform local crossing-sample statement supplies the exact numerical
root-gap input of the main irreducibility theorem. -/
theorem uniform_quarter_root_gap_of_crossing_samples (N : ℕ)
    (hcross : ∀ n : ℕ, N ≤ n → RootModulusCrossingSignSamples n) :
    ∀ n s : ℕ, N ≤ n → 0 < s → (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      ∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1 :=
  uniform_quarter_root_gap_of_boundary N
    (fun n hn => nonnegativeRootModulusBoundary_of_crossing_samples (hcross n hn))

end Laguerre
