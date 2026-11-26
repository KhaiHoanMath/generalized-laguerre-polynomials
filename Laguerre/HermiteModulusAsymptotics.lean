import Laguerre.HermiteBranchAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Even holomorphic modulus germs at the Hermite limit

Reflection in the two scaled variables pairs opposite Hermite roots.
The normalized product of their uncentered roots is even and has value
one at the origin. Its normalized holomorphic square root is therefore
even. The coefficient of its quadratic term is computed from the actual
Hermite root derivative; the resulting limit holds for complex approaches
to zero, not only along the positive real axis.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter
open scoped Topology

/-- Simultaneous reflection of the root and parameter coordinates. -/
theorem hermiteScaling_eval_reflection (n : ℕ) (v w : ℂ) :
    (hermiteScaling n (-v)).eval (-w) =
      (-1:ℂ)^n*(hermiteScaling n v).eval w := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    simp only [hermiteScaling_add_two, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one]
    rw [ih, ih']
    simp only [pow_succ]
    ring

/-- The opposite Hermite root has the reflected analytic root germ. -/
theorem reflected_hermite_root_germ {n : ℕ} {f : ℂ → ℂ}
    (hf : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (-f (-v)) := by
  have ht : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  filter_upwards [ht.eventually hf] with v hv
  have he := hermiteScaling_eval_reflection n (-v) (f (-v))
  simp only [neg_neg, hv.eq_zero, mul_zero] at he
  exact he

/-- The normalized product of the uncentered paired roots. -/
def hermitePairProduct (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  (1-v*f v)*(1+v*f (-v))

@[simp] theorem hermitePairProduct_zero (f : ℂ → ℂ) : hermitePairProduct f 0 = 1 := by
  simp [hermitePairProduct]

theorem hermitePairProduct_even (f : ℂ → ℂ) (v : ℂ) :
    hermitePairProduct f (-v) = hermitePairProduct f v := by
  simp only [hermitePairProduct, neg_neg]
  ring

theorem analyticAt_hermitePairProduct {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (hermitePairProduct f) 0 := by
  have hneg : AnalyticAt ℂ (fun v => f (-v)) 0 :=
    hf.comp_of_eq analyticAt_id.neg (by simp)
  exact (analyticAt_const.sub (analyticAt_id.mul hf)).mul
    (analyticAt_const.add (analyticAt_id.mul hneg))

theorem hermitePairProduct_uncentered (f : ℂ → ℂ) {v : ℂ} (hv : v ≠ 0) :
    hermitePairProduct f v =
      v^4 * (f v/v-(v⁻¹)^2) * (f (-v)/(-v)-((-v)⁻¹)^2) := by
  dsimp [hermitePairProduct]
  field_simp
  ring

/-- The even square-root germ normalized to be one at the Hermite fiber. -/
def hermiteModulusGerm (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  Complex.exp (Complex.log (hermitePairProduct f v)/2)

@[simp] theorem hermiteModulusGerm_zero (f : ℂ → ℂ) : hermiteModulusGerm f 0 = 1 := by
  simp [hermiteModulusGerm]

theorem hermiteModulusGerm_even (f : ℂ → ℂ) (v : ℂ) :
    hermiteModulusGerm f (-v) = hermiteModulusGerm f v := by
  simp only [hermiteModulusGerm, hermitePairProduct_even]

theorem analyticAt_hermiteModulusGerm {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (hermiteModulusGerm f) 0 :=
  (((analyticAt_hermitePairProduct hf).clog (by simp)).div_const).cexp

theorem hermiteModulusGerm_sq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ v in 𝓝 (0:ℂ), (hermiteModulusGerm f v)^2 = hermitePairProduct f v := by
  have hn := (analyticAt_hermitePairProduct hf).continuousAt.eventually_ne
    (show hermitePairProduct f 0 ≠ 0 by simp)
  filter_upwards [hn] with v hv
  dsimp [hermiteModulusGerm]
  rw [← Complex.exp_nat_mul]
  change Complex.exp ((2:ℂ)*(Complex.log (hermitePairProduct f v)/2)) = _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0), Complex.exp_log hv]

theorem hermitePairProduct_quadratic_limit {f : ℂ → ℂ} {z b : ℂ}
    (hf : HasDerivAt f b 0) (hf0 : f 0 = z) :
    Tendsto (fun v => (hermitePairProduct f v-1)/v^2) (𝓝[≠] (0:ℂ))
      (𝓝 (-2*b-z^2)) := by
  have hg : HasDerivAt (fun v : ℂ => f (-v)) (-b) 0 := by
    have hff : HasDerivAt f b (-(0:ℂ)) := by simpa using hf
    simpa using! hff.comp (0:ℂ) (hasDerivAt_id (0:ℂ)).neg
  have hdf : Tendsto (fun v => (f v-z)/v) (𝓝[≠] (0:ℂ)) (𝓝 b) := by
    simpa [hf0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hf.tendsto_slope_zero
  have hdg : Tendsto (fun v => (f (-v)-z)/v) (𝓝[≠] (0:ℂ)) (𝓝 (-b)) := by
    simpa [hf0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hg.tendsto_slope_zero
  have hcf : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 z) := by
    rw [← hf0]
    exact hf.continuousAt.tendsto.mono_left inf_le_left
  have hcg : Tendsto (fun v : ℂ => f (-v)) (𝓝[≠] (0:ℂ)) (𝓝 z) := by
    simpa only [neg_zero, hf0] using hg.continuousAt.tendsto.mono_left
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ) from nhdsWithin_le_nhds)
  have ht := (hdg.sub hdf).sub (hcf.mul hcg)
  have he : -b-b-z*z = -2*b-z^2 := by ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : v ≠ 0 := hv
  dsimp [hermitePairProduct]
  field_simp
  ring

/-- The normalized modulus germ has the quadratic coefficient determined
by the first derivative of the root germ. -/
theorem hermiteModulusGerm_quadratic_limit {f : ℂ → ℂ} {z b : ℂ}
    (hfa : AnalyticAt ℂ f 0) (hf : HasDerivAt f b 0) (hf0 : f 0 = z) :
    Tendsto (fun v => (hermiteModulusGerm f v-1)/v^2) (𝓝[≠] (0:ℂ))
      (𝓝 (-b-z^2/2)) := by
  have hq := (analyticAt_hermiteModulusGerm hfa).continuousAt
  have hqc : Tendsto (hermiteModulusGerm f) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    simpa only [hermiteModulusGerm_zero] using hq.tendsto.mono_left
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ) from nhdsWithin_le_nhds)
  have ht := (hermitePairProduct_quadratic_limit hf hf0).div
    (hqc.add tendsto_const_nhds) (by norm_num : (1:ℂ)+1 ≠ 0)
  have he : (-2*b-z^2)/(1+1) = -b-z^2/2 := by ring
  rw [he] at ht
  apply ht.congr'
  have hsq := hermiteModulusGerm_sq hfa
  have hnonzero := (hq.add continuousAt_const).eventually_ne
    (show hermiteModulusGerm f 0+1 ≠ 0 by norm_num)
  filter_upwards [self_mem_nhdsWithin, hsq.filter_mono inf_le_left,
    hnonzero.filter_mono inf_le_left] with v hv hvs hvn
  have hv0 : v ≠ 0 := hv
  change hermiteModulusGerm f v + 1 ≠ 0 at hvn
  dsimp
  field_simp [hv0, hvn]
  rw [← hvs]
  ring

/-- The actual Hermite root germs supply an even holomorphic modulus
germ and its complex quadratic limit with the manuscript's exact mass. -/
theorem exists_hermite_modulus_germ {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      (∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v) ∧
        (hermiteScaling n v).IsRoot (-f (-v))) ∧
      AnalyticAt ℂ (hermiteModulusGerm f) 0 ∧
      (∀ v : ℂ, hermiteModulusGerm f (-v) = hermiteModulusGerm f v) ∧
      Tendsto (fun v => (hermiteModulusGerm f v-1)/v^2) (𝓝[≠] (0:ℂ))
        (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) := by
  obtain ⟨f,hfa,hf0,hfd,hfr⟩ := analytic_hermiteScaling_root hz
  refine ⟨f,hfa,hf0,hfr.and (reflected_hermite_root_germ hfr),
    analyticAt_hermiteModulusGerm hfa,hermiteModulusGerm_even f,?_⟩
  have ht := hermiteModulusGerm_quadratic_limit hfa hfd hf0
  convert ht using 1
  have hzre := Hermite.re_eq_zero_of_hermite_root hz
  congr 1
  apply Complex.ext <;> simp [pow_two, hzre]
  all_goals ring

/-- Undo the Hermite change of variables over the complex parameter
plane. This equivalence is independent of a choice of square-root branch. -/
theorem hermiteScaling_isRoot_iff {n : ℕ} {v w : ℂ} (hv : v ≠ 0) :
    (hermiteScaling n v).IsRoot w ↔
      (H n ((v⁻¹)^2)).IsRoot (w/v-(v⁻¹)^2) := by
  simp only [IsRoot.def, hermiteScaling_eval n hv]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero n hv))

/-- Actual paired roots and a normalized square root of their product
realize the complex asymptotic constant. The parameter is `s=v⁻²`;
the limit is taken over all complex approaches to `v=0`. Identifying this
local square root with a prescribed global slit-plane branch is a separate
continuation step. -/
theorem exists_complex_root_pair_asymptotics {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      (∀ᶠ v in 𝓝[≠] (0:ℂ),
        (H n ((v⁻¹)^2)).IsRoot (f v/v-(v⁻¹)^2) ∧
        (H n ((v⁻¹)^2)).IsRoot (f (-v)/(-v)-((-v)⁻¹)^2) ∧
        (hermiteModulusGerm f v/v^2)^2 =
          (f v/v-(v⁻¹)^2)*(f (-v)/(-v)-((-v)⁻¹)^2)) ∧
      Tendsto (fun v => hermiteModulusGerm f v/v^2-(v⁻¹)^2)
        (𝓝[≠] (0:ℂ)) (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) := by
  obtain ⟨f,hfa,hf0,hfr,_,_,ht⟩ := exists_hermite_modulus_germ hz
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℂ)
  refine ⟨f,hfa,hf0,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin, hfr.filter_mono inf_le_left,
      (hneg.eventually hfr).filter_mono inf_le_left,
      (hermiteModulusGerm_sq hfa).filter_mono inf_le_left] with v hv hr hrn hsq
    have hv0 : v ≠ 0 := hv
    refine ⟨(hermiteScaling_isRoot_iff hv0).mp hr.1,?_,?_⟩
    · simpa using (hermiteScaling_isRoot_iff (neg_ne_zero.mpr hv0)).mp hrn.1
    · rw [div_pow,hsq,hermitePairProduct_uncentered f hv0]
      field_simp
  · apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : v ≠ 0 := hv
    field_simp

end Laguerre
