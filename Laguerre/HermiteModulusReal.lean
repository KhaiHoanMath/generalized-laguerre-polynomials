import Laguerre.HermiteModulusAsymptotics

/-!
# The Hermite modulus germ on the real axis

Uniqueness at simple Hermite roots identifies reflection with conjugation.
Consequently the normalized even holomorphic square root constructed in
`HermiteModulusAsymptotics` is the actual modulus on the real scaling axis.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter
open scoped Topology

/-- Two continuous local root branches through the same simple root agree
as germs. Analyticity of the branches is not required. -/
theorem continuous_polynomial_root_germ_unique {P : ℂ → ℂ[X]} {s z : ℂ}
    (hA : AnalyticAt ℂ (fun w : ℂ × ℂ => (P w.1).eval w.2) (s,z))
    (hz : (P s).IsRoot z) (hd : (derivative (P s)).eval z ≠ 0)
    {f g : ℂ → ℂ} (hf : ContinuousAt f s) (hg : ContinuousAt g s)
    (hf0 : f s = z) (hg0 : g s = z)
    (hfr : ∀ᶠ v in 𝓝 s, (P v).IsRoot (f v))
    (hgr : ∀ᶠ v in 𝓝 s, (P v).IsRoot (g v)) : f =ᶠ[𝓝 s] g := by
  obtain ⟨b, _, _, _, hu⟩ := analytic_polynomial_root_branch hA hz hd
  have htf : Tendsto (fun v => (v,f v)) (𝓝 s) (𝓝 (s,z)) := by
    simpa only [hf0] using! (continuousAt_id.prodMk hf).tendsto
  have htg : Tendsto (fun v => (v,g v)) (𝓝 s) (𝓝 (s,z)) := by
    simpa only [hg0] using! (continuousAt_id.prodMk hg).tendsto
  filter_upwards [htf.eventually hu, htg.eventually hu, hfr, hgr] with v hvf hvg hr hs
  exact (hvf.mp hr).trans (hvg.mp hs).symm

/-- The scaled polynomials have real coefficients for real parameters,
in the stronger simultaneous conjugation form. -/
theorem hermiteScaling_eval_conj (n : ℕ) (v w : ℂ) :
    (hermiteScaling n ((starRingEnd ℂ) v)).eval ((starRingEnd ℂ) w) =
      (starRingEnd ℂ) ((hermiteScaling n v).eval w) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    simp only [hermiteScaling_add_two, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      eval_one, eval_natCast, ih, ih', map_add, map_mul, map_sub, map_one, map_natCast]

/-- A Hermite root germ and its reflected germ are conjugate on real
parameters. This also treats the central root in odd degree. -/
theorem hermite_root_germ_real_reflection {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = z)
    (hfr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ v : ℝ in 𝓝 0, f (-(v:ℂ)) = -(starRingEnd ℂ) (f (v:ℂ)) := by
  have hz' : (hermiteScaling n 0).IsRoot z := by
    simpa only [IsRoot.def, hermiteScaling_zero, ← algebraMap_int_eq, eval_map_algebraMap] using hz
  have hd : (derivative (hermiteScaling n 0)).eval z ≠ 0 := by
    simpa only [hermiteScaling_zero, derivative_map, ← algebraMap_int_eq,
      eval_map_algebraMap] using Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz
  let g := fun v : ℂ => -(starRingEnd ℂ) (f (-(starRingEnd ℂ) v))
  have ht : Tendsto (fun v : ℂ => -(starRingEnd ℂ) v) (𝓝 0) (𝓝 0) := by
    simpa using! (Complex.continuous_conj.neg.tendsto (0:ℂ))
  have hgf : Tendsto (fun v : ℂ => f (-(starRingEnd ℂ) v)) (𝓝 0) (𝓝 z) := by
    simpa only [hf0] using! hf.continuousAt.tendsto.comp ht
  have hg0 : g 0 = z := by
    have hzre := Hermite.re_eq_zero_of_hermite_root hz
    apply Complex.ext <;> simp [g, hf0, hzre]
  have hg : ContinuousAt g 0 := by
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [hg0]
    have hc := (Complex.continuous_conj.tendsto z).comp hgf
    have hzre := Hermite.re_eq_zero_of_hermite_root hz
    have hzconj : -(starRingEnd ℂ) z = z := by
      apply Complex.ext <;> simp [hzre]
    simpa only [hzconj, g] using! hc.neg
  have hgr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (g v) := by
    filter_upwards [ht.eventually hfr] with v hv
    have hc := hermiteScaling_eval_conj n (-(starRingEnd ℂ) v)
      (f (-(starRingEnd ℂ) v))
    have hr := hermiteScaling_eval_reflection n (-v)
      ((starRingEnd ℂ) (f (-(starRingEnd ℂ) v)))
    simp only [map_neg, starRingEnd_self_apply, hv.eq_zero, map_zero] at hc
    simp only [neg_neg, hc, mul_zero] at hr
    exact hr
  have he := continuous_polynomial_root_germ_unique
    (analyticAt_hermiteScaling_eval n (0,z)) hz' hd hf.continuousAt hg hf0 hg0 hfr hgr
  have hreal : Tendsto (fun v : ℝ => -(v:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using! (Complex.continuous_ofReal.neg.tendsto (0:ℝ))
  filter_upwards [hreal.eventually he] with v hv
  simpa [g] using hv

/-- The normalized product is the norm square on real scaling parameters. -/
theorem hermitePairProduct_eq_norm_sq_real {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = z)
    (hfr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ v : ℝ in 𝓝 0,
      hermitePairProduct f (v:ℂ) = (‖1-(v:ℂ)*f (v:ℂ)‖^2 : ℝ) := by
  filter_upwards [hermite_root_germ_real_reflection hz hf hf0 hfr] with v hv
  rw [hermitePairProduct, hv]
  have hc : 1+(v:ℂ)*(-(starRingEnd ℂ) (f (v:ℂ))) =
      (starRingEnd ℂ) (1-(v:ℂ)*f (v:ℂ)) := by simp; ring
  rw [hc, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]

/-- The normalized holomorphic square root agrees with the positive real
norm on the real scaling axis near the Hermite fiber. -/
theorem hermiteModulusGerm_eq_norm_real {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = z)
    (hfr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ v : ℝ in 𝓝 0,
      hermiteModulusGerm f (v:ℂ) = (‖1-(v:ℂ)*f (v:ℂ)‖ : ℝ) := by
  have hreal : Tendsto (fun v : ℝ => (v:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hq := (analyticAt_hermiteModulusGerm hf).continuousAt
  have hqpos : ∀ᶠ v : ℂ in 𝓝 0, 0 < (hermiteModulusGerm f v).re := by
    have hc := Complex.continuous_re.continuousAt.comp hq
    exact hc.eventually (eventually_gt_nhds (by simp))
  filter_upwards [hermitePairProduct_eq_norm_sq_real hz hf hf0 hfr,
    hreal.eventually (hermiteModulusGerm_sq hf), hreal.eventually hqpos] with v hp hs hpos
  rw [hp] at hs
  have hs' : (hermiteModulusGerm f (v:ℂ))^2 = (‖1-(v:ℂ)*f (v:ℂ)‖ : ℂ)^2 := by
    simpa using hs
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs' with h | h
  · exact h
  · have he := congrArg Complex.re h
    simp only [neg_re, ofReal_re] at he
    linarith [norm_nonneg (1-(v:ℂ)*f (v:ℂ))]

/-- Undoing the positive real Hermite scaling identifies the holomorphic
modulus germ with the actual norm of the associated Laguerre root. -/
theorem hermiteModulusGerm_div_sq_eq_norm {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = z)
    (hfr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ v : ℝ in 𝓝[≠] 0,
      hermiteModulusGerm f (v:ℂ)/(v:ℂ)^2 =
        (‖f (v:ℂ)/(v:ℂ)-((v:ℂ)⁻¹)^2‖ : ℂ) := by
  filter_upwards [(hermiteModulusGerm_eq_norm_real hz hf hf0 hfr).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hq hv
  have hv0 : v ≠ 0 := hv
  have hvC : (v:ℂ) ≠ 0 := by exact_mod_cast hv0
  have he : f (v:ℂ)/(v:ℂ)-((v:ℂ)⁻¹)^2 =
      -(1-(v:ℂ)*f (v:ℂ))/(v:ℂ)^2 := by field_simp; ring
  rw [hq, he, norm_div, norm_neg, norm_pow, Complex.norm_real]
  simp only [Real.norm_eq_abs, sq_abs, ofReal_div, ofReal_pow]

/-- The two uncentered Hermite root germs form a conjugate pair on the
real scaling axis. -/
theorem hermite_uncentered_pair_conjugate {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = z)
    (hfr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) :
    ∀ᶠ v : ℝ in 𝓝 0,
      f (-(v:ℂ))/(-(v:ℂ))-((-(v:ℂ))⁻¹)^2 =
        (starRingEnd ℂ) (f (v:ℂ)/(v:ℂ)-((v:ℂ)⁻¹)^2) := by
  filter_upwards [hermite_root_germ_real_reflection hz hf hf0 hfr] with v hv
  simp [hv]

/-- Actual analytic Hermite germs give the real-axis modulus identity
and the full complex asymptotic expansion simultaneously. -/
theorem exists_hermite_modulus_germ_with_real_norm {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      (∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v)) ∧
      (∀ᶠ v : ℝ in 𝓝[≠] 0,
        hermiteModulusGerm f (v:ℂ)/(v:ℂ)^2 =
          (‖f (v:ℂ)/(v:ℂ)-((v:ℂ)⁻¹)^2‖ : ℂ)) ∧
      Tendsto (fun v => (hermiteModulusGerm f v-1)/v^2) (𝓝[≠] (0:ℂ))
        (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) := by
  obtain ⟨f,hf,hf0,hfr,_,_,ht⟩ := exists_hermite_modulus_germ hz
  have hr := hfr.mono (fun _ h => h.1)
  exact ⟨f,hf,hf0,hr,hermiteModulusGerm_div_sq_eq_norm hz hf hf0 hr,ht⟩

end Laguerre
