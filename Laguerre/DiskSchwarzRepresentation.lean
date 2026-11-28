import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Schwarz reconstruction from the imaginary boundary values

For a holomorphic function continuous on the closed disk, the imaginary
boundary values determine its values inside the disk up to the real
part at the center. This is proved from the pinned Mathlib Poisson
formula and the open mapping theorem. No representation theorem is
assumed.
-/

noncomputable section
namespace Laguerre
open Complex Set Metric Real
open scoped Topology

/-- Schwarz's integral formula with imaginary boundary data. -/
theorem disk_schwarz_formula_im {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    f w = (f 0).re + I * circleAverage
      (fun ζ => herglotzRieszKernel 0 w ζ * ((f ζ).im : ℂ)) 0 1 := by
  have hfc : ContinuousOn f (sphere (0 : ℂ) 1) := by
    apply hf.continuousOn.mono
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ)≠0)]
    exact sphere_subset_closedBall
  have hfi : CircleIntegrable f 0 1 := hfc.circleIntegrable (by norm_num)
  have hui : CircleIntegrable (fun ζ => (f ζ).im) 0 1 :=
    (Complex.continuous_im.comp_continuousOn hfc).circleIntegrable (by norm_num)
  have huci : CircleIntegrable (fun ζ => ((f ζ).im : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn hfc)).circleIntegrable (by norm_num)
  let g : ℂ → ℂ := fun z => circleAverage
    (fun ζ => herglotzRieszKernel 0 z ζ * ((f ζ).im : ℂ)) 0 1
  have hga : AnalyticOnNhd ℂ g (ball 0 1) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul huci
  have hgre (z : ℂ) (hz : z ∈ ball 0 1) : (g z).re=(f z).im := by
    rw [show (g z).re = circleAverage
      ((Complex.re ∘ herglotzRieszKernel 0 z) • (fun ζ => (f ζ).im)) 0 1 from
        re_circleAverage_herglotzRieszKernel_smul hui hz]
    have hki : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 z) • f) 0 1 :=
      hfi.continuousOn_smul
        (Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hz))
    have hc := Complex.imCLM.circleAverage_comp_comm hki
    have hp := hf.circleAverage_re_herglotzRieszKernel_smul hz
    rw [←hp]
    simpa [Function.comp_def, Pi.mul_def] using hc
  have hzero : g 0=((f 0).im : ℂ) := by
    have h₀ : EqOn (fun ζ => herglotzRieszKernel 0 0 ζ * ((f ζ).im : ℂ))
        (fun ζ => ((f ζ).im : ℂ)) (sphere (0 : ℂ) |(1 : ℝ)|) := by
      intro ζ hζ
      have hζ0 : ζ≠0 := by
        intro he
        simp [he] at hζ
      simp [herglotzRieszKernel_def, hζ0]
    change circleAverage _ 0 1 = _
    rw [circleAverage_congr_sphere h₀]
    change circleAverage (Complex.ofRealCLM ∘ (fun ζ => (f ζ).im)) 0 1 = _
    rw [Complex.ofRealCLM.circleAverage_comp_comm hui]
    have him : circleAverage (fun ζ => (f ζ).im) 0 1=(f 0).im := by
      calc
        _ = (circleAverage f 0 1).im := Complex.imCLM.circleAverage_comp_comm hfi
        _ = (f 0).im := congrArg Complex.im
          (show DiffContOnCl ℂ f (ball 0 |(1 : ℝ)|) from by simpa using hf).circleAverage
    change ((circleAverage (fun ζ => (f ζ).im) 0 1 : ℝ) : ℂ) = _
    rw [him]
  have hIa : AnalyticOnNhd ℂ (fun z => I*g z) (ball 0 1) :=
    fun z hz => analyticAt_const.mul (hga z hz)
  have hda : AnalyticOnNhd ℂ (fun z => f z-I*g z) (ball 0 1) :=
    (hf.differentiableOn.analyticOnNhd isOpen_ball).sub hIa
  have hdim (z : ℂ) (hz : z ∈ ball 0 1) : (f z-I*g z).im=0 := by
    simp [Complex.mul_im,hgre z hz]
  obtain ⟨c,hc⟩ := hda.eq_const_of_im_eq_const hdim isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected (by simp))
  have hc0 := hc 0 (by simp)
  have hec : c=((f 0).re : ℂ) := by
    rw [hzero] at hc0
    apply Complex.ext
    · simpa [Complex.mul_re] using (congrArg Complex.re hc0).symm
    · simpa [Complex.mul_im] using (congrArg Complex.im hc0).symm
  have hwc := hc w hw
  rw [hec] at hwc
  exact sub_eq_iff_eq_add.mp hwc

end Laguerre
