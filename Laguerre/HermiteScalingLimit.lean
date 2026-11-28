import Laguerre.HermiteRemainder

/-!
# The actual root's first-order Hermite limit

Matching an actual root with a continuous Hermite germ identifies the
limiting Hermite zero of that root. This makes the correspondence in
the root-modulus mass formula an explicit theorem conclusion.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter
open scoped Topology

/-- The first-order root scaling follows from the actual germ matching,
with the positive real square root used in the paper. -/
theorem root_scaling_limit_of_hermite_matching {f F : ℂ → ℂ} {ε : ℝ}
    (hε : 0<ε) (hf : ContinuousAt f 0)
    (hmatch : ∀ v ∈ hermiteRightHalfDisc ε,
      F ((v⁻¹)^2)=hermiteUncentered f v) :
    Tendsto (fun s : ℝ => (F s+(s : ℂ))/(Real.sqrt s : ℂ)) atTop (𝓝 (f 0)) := by
  let v : ℝ → ℂ := fun s => (((Real.sqrt s)⁻¹ : ℝ) : ℂ)
  have hvr : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hv : Tendsto v atTop (𝓝 (0 : ℂ)) := by
    simpa only [v,Complex.ofReal_zero] using hvr.ofReal
  apply (hf.tendsto.comp hv).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),hv.eventually (Metric.ball_mem_nhds _ hε)]
    with s hs hball
  have hsqpos : 0<Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsqne : (Real.sqrt s : ℂ)≠0 := by exact_mod_cast hsqpos.ne'
  have hsq : (Real.sqrt s : ℂ)^2=(s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
  have hvmem : v s∈hermiteRightHalfDisc ε := ⟨by simpa [v] using inv_pos.mpr hsqpos,hball⟩
  have hparam : ((v s)⁻¹)^2=(s : ℂ) := by
    simp only [v,Complex.ofReal_inv,inv_inv,←Complex.ofReal_pow,Real.sq_sqrt hs.le]
  have hF : F s=hermiteUncentered f (v s) := by
    rw [←hparam]
    exact hmatch _ hvmem
  change f (v s)=(F s+(s : ℂ))/(Real.sqrt s : ℂ)
  rw [hF]
  simp only [hermiteUncentered,v,Complex.ofReal_inv,div_inv_eq_mul]
  field_simp
  linear_combination hsq

end Laguerre
