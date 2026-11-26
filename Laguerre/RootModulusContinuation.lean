import Laguerre.RootRepRealContinuation
import Mathlib.Topology.Algebra.Field

/-!
# Holomorphic continuation of the actual root modulus

Choose a root and its conjugate at a positive parameter. Their global
holomorphic branches and compatible logarithms give a holomorphic square
root of their product on the slit parameter plane. Uniqueness of root
continuation identifies the two branches as conjugates on the positive
axis, and uniqueness of a continuous nonvanishing square root identifies
the resulting function with the actual root modulus there.

The nonnegative boundary jump on the negative axis and its Cauchy integral
representation are not assumptions or conclusions of this construction.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex

/-- The conjugate of an initial root determines the conjugate branch on
the whole positive parameter axis. -/
theorem slitPlane_root_branches_conjugate {n : ℕ} (hn : 0 < n)
    {f g : ℂ → ℂ} (hf : ContinuousOn f Complex.slitPlane)
    (hg : ContinuousOn g Complex.slitPlane)
    (hfr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (g s))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (h₀ : g s₀ = starRingEnd ℂ (f s₀)) :
    ∀ s : ℝ, 0 < s → g s = starRingEnd ℂ (f s) := by
  have : PreconnectedSpace (Ioi (0:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  let p : Ioi (0:ℝ) → ℂ := fun s => (s.val:ℂ)
  have hp : Continuous p := Complex.continuous_ofReal.comp continuous_subtype_val
  have hmem (s : Ioi (0:ℝ)) : p s ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr s.property
  have hfc : Continuous (fun s : Ioi (0:ℝ) => f (p s)) :=
    hf.comp_continuous hp hmem
  have hgc : Continuous (fun s : Ioi (0:ℝ) => g (p s)) :=
    hg.comp_continuous hp hmem
  have he := continuous_root_branch_unique hn hp
    (fun s => isRegularRootParameter_of_mem_slitPlane n (hmem s)) hgc
    (Complex.continuous_conj.comp hfc) (fun s => hgr (p s) (hmem s))
    (fun s => conjugate_root_of_real_parameter (hfr (p s) (hmem s)))
    (⟨s₀,hs₀⟩ : Ioi (0:ℝ)) h₀
  intro s hs
  exact congr_fun he ⟨s,hs⟩

/-- The function `q` is holomorphic and nonvanishing on the slit plane
and is exactly the modulus of the actual root branch at every positive
real parameter. The square-root sign is fixed at the base point. -/
theorem exists_holomorphic_root_modulus {n : ℕ} (hn : 0 < n)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {z₀ : ℂ} (hz₀ : (H n (s₀:ℂ)).IsRoot z₀) :
    ∃ f g q : ℂ → ℂ,
      AnalyticOnNhd ℂ f Complex.slitPlane ∧
      AnalyticOnNhd ℂ g Complex.slitPlane ∧
      AnalyticOnNhd ℂ q Complex.slitPlane ∧ f s₀ = z₀ ∧
      g s₀ = starRingEnd ℂ z₀ ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
        (H n s).IsRoot (g s) ∧ q s ≠ 0 ∧ (q s)^2 = f s*g s) ∧
      ∀ s : ℝ, 0 < s → q s = (‖f s‖:ℂ) := by
  have hreg := isRegularRootParameter_of_mem_slitPlane n
    (Complex.ofReal_mem_slitPlane.mpr hs₀)
  have hz0 := root_ne_zero_of_regular_parameter hreg hz₀
  obtain ⟨f,L,hfa,hLa,hf₀,hL₀,hfr⟩ :=
    exists_analytic_root_log_on_slitPlane hn hs₀ hz₀ (Complex.exp_log hz0)
  have hconjexp : Complex.exp (starRingEnd ℂ (Complex.log z₀)) = starRingEnd ℂ z₀ := by
    rw [Complex.exp_conj, Complex.exp_log hz0]
  obtain ⟨g,M,hga,hMa,hg₀,hM₀,hgr⟩ :=
    exists_analytic_root_log_on_slitPlane hn hs₀
      (conjugate_root_of_real_parameter hz₀) hconjexp
  let q : ℂ → ℂ := fun s => Complex.exp ((L s+M s)/2)
  have hqa : AnalyticOnNhd ℂ q Complex.slitPlane := ((hLa.add hMa).div_const).cexp
  have hsq (s : ℂ) (hs : s ∈ Complex.slitPlane) : (q s)^2 = f s*g s := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    change Complex.exp ((2:ℂ)*((L s+M s)/2)) = f s*g s
    have he : (2:ℂ)*((L s+M s)/2) = L s+M s := by ring
    rw [he, Complex.exp_add, (hfr s hs).2.2, (hgr s hs).2.2]
  have hq₀ : q s₀ = (‖z₀‖:ℂ) := by
    dsimp [q]
    rw [hL₀,hM₀]
    have he : (Complex.log z₀+starRingEnd ℂ (Complex.log z₀))/2 =
        (Real.log ‖z₀‖:ℂ) := by
      rw [Complex.add_conj]
      simp [Complex.log_re]
    rw [he, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz0)]
  have hconj := slitPlane_root_branches_conjugate hn hfa.continuousOn hga.continuousOn
    (fun s hs => (hfr s hs).1) (fun s hs => (hgr s hs).1) hs₀
    (by rw [hf₀,hg₀])
  refine ⟨f,g,q,hfa,hga,hqa,hf₀,hg₀,?_,?_⟩
  · intro s hs
    exact ⟨(hfr s hs).1,(hgr s hs).1,Complex.exp_ne_zero _,hsq s hs⟩
  · have hqcont : ContinuousOn (fun s : ℝ => q s) (Ioi 0) :=
      hqa.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun s hs => Complex.ofReal_mem_slitPlane.mpr hs)
    have hfcont : ContinuousOn (fun s : ℝ => f s) (Ioi 0) :=
      hfa.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun s hs => Complex.ofReal_mem_slitPlane.mpr hs)
    have hnorm : ContinuousOn (fun s : ℝ => (‖f s‖:ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn hfcont.norm
    have heq : EqOn (fun s : ℝ => (q s)^2) (fun s : ℝ => (‖f s‖:ℂ)^2) (Ioi 0) := by
      intro s hs
      change (q s)^2 = (‖f s‖:ℂ)^2
      rw [hsq s (Complex.ofReal_mem_slitPlane.mpr hs), hconj s hs, Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq]
    have hnz (s : ℝ) (hs : s ∈ Ioi 0) : (‖f s‖:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
        (hfr s (Complex.ofReal_mem_slitPlane.mpr hs)).2.1)
    exact isPreconnected_Ioi.eq_of_sq_eq hqcont hnorm heq (fun {s} hs => hnz s hs) hs₀
      (by rw [hf₀]; exact hq₀)

end Laguerre
