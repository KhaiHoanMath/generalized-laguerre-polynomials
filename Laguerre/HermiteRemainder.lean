import Laguerre.HermiteGlobalAsymptotics
import Mathlib.Analysis.Analytic.Order

/-!
# The global Hermite modulus remainder

The normalized modulus germ is even and analytic. Its fourth-order Taylor
expansion therefore has no odd terms, and the proved quadratic limit
identifies the remaining coefficient. Matching with the actual global
branches transfers the bounded analytic remainder to `O(1/s)` throughout
the slit plane at complex infinity.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set Asymptotics
open scoped Topology

/-- Even analyticity upgrades a quadratic limit to a quadratic remainder. -/
theorem even_analytic_quadratic_remainder {q : ℂ → ℂ} {θ : ℂ}
    (hq : AnalyticAt ℂ q 0) (heven : ∀ v, q (-v)=q v) (hzero : q 0=1)
    (hlim : Tendsto (fun v => (q v-1)/v^2) (𝓝[≠] (0:ℂ)) (𝓝 θ)) :
    (fun v => (q v-1)/v^2-θ) =O[𝓝[≠] (0:ℂ)] (fun v => v^2) := by
  have hneg : (fun v => q (-v))=q := funext heven
  have h1 : iteratedDeriv 1 q 0=0 := by
    have h := iteratedDeriv_comp_neg 1 q (0:ℂ)
    rw [hneg] at h
    norm_num [smul_eq_mul] at h
    rw [iteratedDeriv_one]
    linear_combination (1/2:ℂ)*h
  have h3 : iteratedDeriv 3 q 0=0 := by
    have h := iteratedDeriv_comp_neg 3 q (0:ℂ)
    rw [hneg] at h
    norm_num [smul_eq_mul] at h
    linear_combination (1/2:ℂ)*h
  obtain ⟨R,hR,hTaylor⟩ := hq.exists_eventuallyEq_sum_add_pow_mul 4
  let a : ℂ := iteratedDeriv 2 q 0/2
  have hform : ∀ᶠ v in 𝓝 (0:ℂ), q v=1+a*v^2+v^4*R v := by
    filter_upwards [hTaylor] with v hv
    norm_num [Finset.sum_range_succ,smul_eq_mul,h1,h3,hzero] at hv
    dsimp [a]
    linear_combination hv
  have hquot : ∀ᶠ v in 𝓝[≠] (0:ℂ), (q v-1)/v^2=a+v^2*R v := by
    filter_upwards [hform.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv hv0
    change v ≠ 0 at hv0
    rw [hv]
    field_simp
    ring
  have hRt : Tendsto R (𝓝[≠] (0:ℂ)) (𝓝 (R 0)) :=
    hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun v : ℂ => v) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    (continuous_id.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  have hlimit : Tendsto (fun v : ℂ => a+v^2*R v) (𝓝[≠] (0:ℂ)) (𝓝 a) := by
    simpa using tendsto_const_nhds.add ((hid.pow 2).mul hRt)
  have hquotEq : (fun v => (q v-1)/v^2) =ᶠ[𝓝[≠] (0:ℂ)] (fun v => a+v^2*R v) := hquot
  have hθ : θ=a := tendsto_nhds_unique hlim (hlimit.congr' hquotEq.symm)
  have hbig := (isBigO_refl (fun v : ℂ => v^2) (𝓝[≠] (0:ℂ))).mul
    (hRt.isBigO_one ℂ)
  apply hbig.congr' ?_ (Filter.Eventually.of_forall (fun v => mul_one (v^2)))
  filter_upwards [hquot] with v hv
  rw [hθ,hv]
  ring

/-- The actual global holomorphic modulus has an `O(1/s)` remainder on
the entire slit-plane filter at complex infinity. -/
theorem exists_holomorphic_root_modulus_complex_infty_remainder {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ F G Q : ℂ → ℂ,
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s = (‖F s‖:ℂ)) ∧
      (fun s => Q s-s-((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ))
        =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) := by
  obtain ⟨f,F,G,Q,ε,hε,hf,_,hF,hG,hQ,hr,hreal,hmatch,hlim⟩ :=
    exists_global_hermite_modulus_matching hz
  refine ⟨F,G,Q,hF,hG,hQ,hr,hreal,?_⟩
  have hlocal := even_analytic_quadratic_remainder
    (analyticAt_hermiteModulusGerm hf) (hermiteModulusGerm_even f)
    (hermiteModulusGerm_zero f) hlim
  have hsub : {v : ℂ | 0 < v.re} ⊆ {(0:ℂ)}ᶜ := by
    intro v hv
    change v ≠ 0
    intro he
    simp [he] at hv
  have hscale : Tendsto hermiteInverseScale (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝[≠] (0:ℂ)) :=
    tendsto_hermiteInverseScale.mono_right (nhdsWithin_mono (0:ℂ) hsub)
  have hnear : ∀ᶠ s in cocompact ℂ ⊓ 𝓟 Complex.slitPlane,
      hermiteInverseScale s ∈ hermiteRightHalfDisc ε := by
    apply tendsto_hermiteInverseScale.eventually
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ v : ℂ in 𝓝 0, v ∈ Metric.ball 0 ε from
        Metric.ball_mem_nhds (0:ℂ) hε).filter_mono nhdsWithin_le_nhds] with v hv hb
    exact ⟨hv,hb⟩
  apply (hlocal.comp_tendsto hscale).congr' ?_ ?_
  · filter_upwards [hnear] with s hs
    let v := hermiteInverseScale s
    have hv0 : v ≠ 0 := hsub hs.1
    have hp : (v⁻¹)^2=s := hermiteInverseScale_parameter s
    have hQv : Q s=hermiteModulusGerm f v/v^2 := by
      rw [←hp]
      exact (hmatch v hs).2.2
    let θ : ℂ := (((n:ℝ)-1)/3+z.im^2/6:ℝ)
    change (hermiteModulusGerm f v-1)/v^2-θ=Q s-s-θ
    calc
      _ = hermiteModulusGerm f v/v^2-(v⁻¹)^2-θ := by field_simp
      _ = _ := by rw [←hQv,hp]
  · exact Filter.Eventually.of_forall (fun s => by
      change (hermiteInverseScale s)^2=(1:ℂ)/s
      calc
        _ = (((hermiteInverseScale s)⁻¹)^2)⁻¹ := by simp
        _ = _ := by rw [hermiteInverseScale_parameter]; simp)

end Laguerre
