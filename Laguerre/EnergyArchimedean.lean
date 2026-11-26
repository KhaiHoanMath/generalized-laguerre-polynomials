import Laguerre.GlobalEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The logarithmic energy of disjoint complex disks

Write the square of the chordal distance on the Riemann sphere as
`1 - kernel z w`. The kernel is a real Gram matrix and takes values in
`[0,1]`. Every term of the power series for `-log (1-kernel)` therefore
has nonnegative energy, also after replacing each point by the normalized
arclength on its circle. Circle averaging evaluates the off-diagonal
interactions and the self-interactions exactly.
-/

noncomputable section
open Filter Finset MeasureTheory Metric Real
open scoped Topology

namespace Laguerre.Energy.Archimedean

private def denom (z : ℂ) := 1 + z.re ^ 2 + z.im ^ 2

private theorem denom_pos (z : ℂ) : 0 < denom z := by unfold denom; positivity

private def coord (k : Fin 6) (z : ℂ) : ℝ :=
  ![1, z.re, z.re, z.im, z.im, z.re^2 + z.im^2] k / denom z

private theorem coord_cont (k : Fin 6) : Continuous (coord k) := by
  unfold coord
  apply Continuous.div _ (show Continuous denom by unfold denom; fun_prop) (fun z => (denom_pos z).ne')
  fin_cases k <;> simp <;> fun_prop

private def kernel (z w : ℂ) : ℝ := ∑ k : Fin 6, coord k z * coord k w

private theorem kernel_cont : Continuous (fun p : ℂ × ℂ => kernel p.1 p.2) :=
  continuous_finsetSum _ fun k _ => ((coord_cont k).comp continuous_fst).mul
    ((coord_cont k).comp continuous_snd)

private theorem chordal (z w : ℂ) :
    1 - kernel z w = ‖z-w‖^2 / (denom z * denom w) := by
  have hz := (denom_pos z).ne'
  have hw := (denom_pos w).ne'
  simp [kernel, Fin.sum_univ_succ, coord, Complex.sq_norm, Complex.normSq_apply]
  field_simp [hz,hw]
  unfold denom
  ring

private theorem kernel_nonneg (z w : ℂ) : 0 ≤ kernel z w := by
  have hz := (denom_pos z).ne'
  have hw := (denom_pos w).ne'
  have eq : kernel z w =
      ((1+z.re*w.re+z.im*w.im)^2 + (z.re*w.im-z.im*w.re)^2)/(denom z * denom w) := by
    simp [kernel, Fin.sum_univ_succ, coord]
    field_simp [hz,hw]
    ring
  rw [eq]
  exact div_nonneg (by positivity) (mul_pos (denom_pos _) (denom_pos _)).le

private theorem kernel_lt_one {z w : ℂ} (h : z ≠ w) : kernel z w < 1 := by
  have := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
    (mul_pos (denom_pos z) (denom_pos w))
  linarith only [this, chordal z w]

private def moment {k : ℕ} (v : Fin k → Fin 6) (z : ℂ) : ℝ :=
  ∏ i, coord (v i) z

private theorem moment_cont {k : ℕ} (v : Fin k → Fin 6) : Continuous (moment v) :=
  continuous_finsetProd _ fun i _ => coord_cont (v i)

private theorem kernel_power (k : ℕ) (z w : ℂ) :
    kernel z w ^ k = ∑ v : Fin k → Fin 6, moment v z * moment v w := by
  calc kernel z w ^ k = ∏ _ : Fin k, ∑ j : Fin 6, coord j z * coord j w := by simp [kernel]
       _ = _ := by rw [Fintype.prod_sum]; simp [moment, Finset.prod_mul_distrib]

/-- Interaction of two normalized circle measures. -/
def averagePair (f : ℂ → ℂ → ℝ) (a b : ℂ) (r s : ℝ) : ℝ :=
  circleAverage (fun z => circleAverage (f z) b s) a r

private theorem avg_mul (f : ℂ → ℝ) (x : ℝ) (a : ℂ) (r : ℝ) :
    circleAverage (fun z => x * f z) a r = x * circleAverage f a r :=
  by simpa only [smul_eq_mul] using (circleAverage_fun_smul (a := x) (f := f) (c := a) (R := r))

private theorem avg_mul' (f : ℂ → ℝ) (x : ℝ) (a : ℂ) (r : ℝ) :
    circleAverage (fun z => f z * x) a r = circleAverage f a r * x := by
  simpa only [mul_comm x] using avg_mul f x a r

private theorem avg_power_inner (k : ℕ) (z b : ℂ) (s : ℝ) :
    circleAverage (fun w => kernel z w ^ k) b s =
    ∑ v : Fin k → Fin 6, moment v z * circleAverage (moment v) b s := by
  rw [show (fun w => kernel z w ^ k) =
    (fun w => ∑ v : Fin k → Fin 6, moment v z * moment v w) from funext (kernel_power k z)]
  rw [circleAverage_fun_sum (s := univ) (f := fun (v : Fin k → Fin 6) w => moment v z * moment v w) (fun v _ =>
    ((continuous_const (y := moment v z)).mul (moment_cont v)).continuousOn.circleIntegrable')]
  exact sum_congr rfl fun v _ => avg_mul _ _ _ _

private theorem avg_power (k : ℕ) (a b : ℂ) (r s : ℝ) :
    averagePair (fun z w => kernel z w ^ k) a b r s =
    ∑ v : Fin k → Fin 6, circleAverage (moment v) a r * circleAverage (moment v) b s := by
  unfold averagePair
  simp_rw [avg_power_inner]
  rw [circleAverage_fun_sum (s := univ) (f := fun (v : Fin k → Fin 6) z => moment v z * circleAverage (moment v) b s) (fun v _ =>
    ((moment_cont v).mul (continuous_const (y := circleAverage (moment v) b s))).continuousOn.circleIntegrable')]
  exact sum_congr rfl fun v _ => avg_mul' _ _ _ _

private theorem avg_power_nonneg {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (k : ℕ) (a : ι → ℂ) (r : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, Q i j * averagePair (fun z w => kernel z w ^ k) (a i) (a j) (r i) (r j) := by
  classical
  simp_rw [avg_power, Finset.mul_sum]
  have h (v : Fin k → Fin 6) :=
    hQ.dotProduct_mulVec_nonneg (fun i => circleAverage (moment v) (a i) (r i))
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum] at h
  calc 0 ≤ ∑ v : Fin k → Fin 6, ∑ i, ∑ j,
      circleAverage (moment v) (a i) (r i) * (Q i j * circleAverage (moment v) (a j) (r j)) :=
        sum_nonneg fun v _ => h v
       _ = _ := by
         rw [Finset.sum_comm]
         apply sum_congr rfl
         intro i _
         rw [Finset.sum_comm]
         apply sum_congr rfl
         intro j _
         exact sum_congr rfl fun v _ => by ring

private def term (k : ℕ) (z w : ℂ) := ((k : ℝ)+1)⁻¹ * kernel z w ^ (k+1)

private def logKernel (z w : ℂ) :=
  Real.log (denom z) + Real.log (denom w) - 2 * Real.log ‖w-z‖

private theorem term_nonneg (k : ℕ) (z w : ℂ) : 0 ≤ term k z w :=
  mul_nonneg (by positivity) (pow_nonneg (kernel_nonneg _ _) _)

private theorem term_hasSum {z w : ℂ} (hne : z ≠ w) :
    HasSum (fun k => term k z w) (logKernel z w) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (by rw [abs_of_nonneg (kernel_nonneg z w)]; exact kernel_lt_one hne)
  have E : -Real.log (1-kernel z w) = logKernel z w := by
    have H : ‖z - w‖ ≠ 0 := (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [chordal, Real.log_div (pow_ne_zero _ H) (mul_ne_zero (denom_pos _).ne' (denom_pos _).ne'),
      Real.log_pow, Real.log_mul (denom_pos _).ne' (denom_pos _).ne', logKernel, norm_sub_rev z w]
    ring
  simpa only [term, div_eq_inv_mul, E] using h

private theorem logKernel_integrable (z b : ℂ) (s : ℝ) : CircleIntegrable (logKernel z) b s := by
  have H : Continuous (fun w => Real.log (denom w)) :=
    (show Continuous denom by unfold denom; fun_prop).log (fun w => (denom_pos w).ne')
  exact ((circleIntegrable_const _ _ _).add H.continuousOn.circleIntegrable').sub
    ((circleIntegrable_log_norm_sub_const (a := z) (c := b) s).const_smul (a := (2:ℝ)))

private theorem avg_hasSum_nonneg {F : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (a : ℂ) (r : ℝ)
    (hF : ∀ n, Continuous (F n)) (hpos : ∀ n z, 0 ≤ F n z)
    (hg : CircleIntegrable g a r)
    (hs : ∀ᵐ t : ℝ, HasSum (fun n => F n (circleMap a r t)) (g (circleMap a r t))) :
    HasSum (fun n => circleAverage (F n) a r) (circleAverage g a r) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2*Real.pi)
    (F := fun n t => F n (circleMap a r t)) (f := fun t => g (circleMap a r t))
    (fun n t => F n (circleMap a r t))
    (fun n => ((hF n).comp (continuous_circleMap _ _)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t _ => le_of_eq (Real.norm_of_nonneg (hpos _ _)))
    (hs.mono fun t ht _ => ht.summable)
    (hg.congr_ae (ae_restrict_of_ae (hs.mono fun t ht => ht.tsum_eq.symm)))
    (hs.mono fun t ht _ => ht)
  simpa only [circleAverage, smul_eq_mul] using h.mul_left (2 * Real.pi)⁻¹

private theorem inner_hasSum (z b : ℂ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun k => circleAverage (term k z) b s) (circleAverage (logKernel z) b s) := by
  apply avg_hasSum_nonneg _ _ (fun k => continuous_const.mul
    ((kernel_cont.comp (continuous_const.prodMk continuous_id)).pow _))
    (fun k w => term_nonneg _ _ _) (logKernel_integrable z b s)
  have hcount : ((circleMap b s) ⁻¹' {z}).Countable :=
    (Set.countable_singleton _).preimage_circleMap b hs.ne'
  filter_upwards [hcount.ae_notMem volume] with t ht
  apply term_hasSum
  exact Ne.symm ht

private theorem term_inner_cont (k : ℕ) (b : ℂ) (s : ℝ) :
    Continuous (fun z => circleAverage (term k z) b s) := by
  change Continuous (fun z => circleAverage (fun w => _ * kernel z w ^ (k+1)) b s)
  simp_rw [avg_mul, avg_power_inner]
  exact continuous_const.mul <| continuous_finsetSum _ fun v _ =>
    (moment_cont v).mul continuous_const

private theorem logKernel_inner (z b : ℂ) (s : ℝ) :
    circleAverage (logKernel z) b s =
      Real.log (denom z) + circleAverage (fun w => Real.log (denom w)) b s -
        2 * circleAverage (fun w => Real.log ‖w-z‖) b s := by
  have hd : Continuous (fun w => Real.log (denom w)) :=
    (show Continuous denom by unfold denom; fun_prop).log (fun w => (denom_pos w).ne')
  have hi := circleIntegrable_log_norm_sub_const (a := z) (c := b) s
  unfold logKernel
  rw [circleAverage_fun_sub
    (f₁ := fun w => Real.log (denom z) + Real.log (denom w))
    (f₂ := fun w => 2 * Real.log ‖w-z‖)
    ((circleIntegrable_const (Real.log (denom z)) b s).add hd.continuousOn.circleIntegrable')
    (hi.const_smul (a := (2:ℝ))),
    circleAverage_fun_add (f₁ := fun _ => Real.log (denom z))
      (f₂ := fun w => Real.log (denom w)) (circleIntegrable_const _ _ _) hd.continuousOn.circleIntegrable',
    circleAverage_const, avg_mul]

private theorem logKernel_inner_cont (b : ℂ) {s : ℝ} (hs : 0 < s) :
    Continuous (fun z => circleAverage (logKernel z) b s) := by
  simp_rw [logKernel_inner, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs.ne']
  have hD : Continuous denom := by unfold denom; fun_prop
  exact ((hD.log (fun z => (denom_pos z).ne')).add continuous_const).sub
    (continuous_const.mul (continuous_const.add (Real.continuous_posLog.comp
      (continuous_const.mul (continuous_const.sub continuous_id).norm))))

private theorem pair_hasSum (a b : ℂ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun k => averagePair (term k) a b r s) (averagePair logKernel a b r s) := by
  apply avg_hasSum_nonneg _ _ (fun k => term_inner_cont k b s)
    (fun k z => circleAverage_nonneg_of_nonneg (fun _ _ => term_nonneg _ _ _))
    (logKernel_inner_cont b hs).continuousOn.circleIntegrable'
  exact ae_of_all _ fun t => inner_hasSum _ _ hs

private theorem avg_term_pair (k : ℕ) (a b : ℂ) (r s : ℝ) :
    averagePair (term k) a b r s =
      ((k : ℝ)+1)⁻¹ * averagePair (fun z w => kernel z w ^ (k+1)) a b r s := by
  unfold averagePair term
  simp_rw [avg_mul]

private theorem logKernel_form_nonneg {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (a : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    0 ≤ ∑ i, ∑ j, Q i j * averagePair logKernel (a i) (a j) (r i) (r j) := by
  have hs := hasSum_sum (s := univ) (fun i _ => hasSum_sum (s := univ) (fun j _ =>
    (pair_hasSum (a i) (a j) (r i) (hr j)).mul_left (Q i j)))
  apply hs.nonneg
  intro k
  simp only [avg_term_pair, mul_left_comm (Q _ _) (((k:ℝ)+1)⁻¹), ← Finset.mul_sum]
  exact mul_nonneg (by positivity) (avg_power_nonneg hQ _ _ _)

private theorem averaged_logKernel (a b : ℂ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    averagePair logKernel a b r s =
      circleAverage (fun w => Real.log (denom w)) a r +
      circleAverage (fun w => Real.log (denom w)) b s -
      2 * averagePair (fun z w => Real.log ‖w-z‖) a b r s := by
  unfold averagePair
  simp_rw [logKernel_inner]
  have hd : Continuous (fun z => Real.log (denom z)) :=
    (show Continuous denom by unfold denom; fun_prop).log (fun z => (denom_pos z).ne')
  have hi : Continuous (fun z => circleAverage (fun w => Real.log ‖w-z‖) b s) := by
    simp_rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs.ne']
    fun_prop
  rw [circleAverage_fun_sub
    (f₁ := fun z => Real.log (denom z) + circleAverage (fun w => Real.log (denom w)) b s)
    (f₂ := fun z => 2 * circleAverage (fun w => Real.log ‖w-z‖) b s)
    (hd.add continuous_const).continuousOn.circleIntegrable'
    (continuous_const.mul hi).continuousOn.circleIntegrable',
    circleAverage_fun_add (f₁ := fun z => Real.log (denom z))
      (f₂ := fun _ => circleAverage (fun w => Real.log (denom w)) b s)
      hd.continuousOn.circleIntegrable' (circleIntegrable_const _ _ _),
    circleAverage_const, avg_mul]

private theorem outside_circle {z a : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖a-z‖) :
    circleAverage (fun w => Real.log ‖w-z‖) a r = Real.log ‖a-z‖ := by
  have hnorm := lt_of_lt_of_le hr h
  have h₁ : 1 ≤ r⁻¹ * ‖a-z‖ := by
    calc 1 = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    Real.posLog_eq_log (by rwa [abs_of_nonneg (by positivity : 0 ≤ r⁻¹ * ‖a-z‖)]),
    Real.log_mul (inv_ne_zero hr.ne') hnorm.ne', Real.log_inv]
  ring

/-- The logarithmic self-interaction of a circle is its log radius. -/
theorem self_interaction (a : ℂ) (r : ℝ) :
    averagePair (fun z w => Real.log ‖w-z‖) a a r r = Real.log r := by
  apply circleAverage_const_on_circle
  intro z hz
  apply circleAverage_log_norm_sub_const_of_mem_closedBall
  exact sphere_subset_closedBall hz

/-- The logarithmic interaction of two disks with disjoint interiors depends
only on their centers. Tangency is permitted. -/
theorem separate_interaction {a b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hab : r+s ≤ ‖a-b‖) :
    averagePair (fun z w => Real.log ‖w-z‖) a b r s = Real.log ‖a-b‖ := by
  unfold averagePair
  calc circleAverage _ a r = circleAverage (fun z => Real.log ‖z-b‖) a r := by
         apply circleAverage_congr_sphere
         intro z hz
         have hdist := dist_triangle a z b
         rw [dist_comm a z, Metric.mem_sphere.mp hz, abs_of_pos hr,
           dist_eq_norm a b, dist_eq_norm z b] at hdist
         have hb : s ≤ ‖b-z‖ := by rw [norm_sub_rev b z]; linarith
         change circleAverage (fun w => Real.log ‖w-z‖) b s = Real.log ‖z-b‖
         rw [outside_circle hs hb, norm_sub_rev b z]
       _ = Real.log ‖a-b‖ := outside_circle hr (by linarith)

private theorem neutral_terms {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hrow : ∀ i, ∑ j, Q i j = 0)
    (b : ι → ℝ) (V : ι → ι → ℝ) :
    (∑ i, ∑ j, Q i j * (b i + b j - 2*V i j)) =
      -2 * (∑ i, ∑ j, Q i j * V i j) := by
  have sym (i j : ι) : Q i j = Q j i := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQ.1 j) i)
  have hcol (j : ι) : ∑ i, Q i j = 0 := by simpa only [fun i => sym i j] using hrow j
  have h₁ : (∑ i, ∑ j, Q i j * b i) = 0 := by simp_rw [← sum_mul, hrow, zero_mul, sum_const_zero]
  have h₂ : (∑ i, ∑ j, Q i j * b j) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← sum_mul, hcol, zero_mul, sum_const_zero]
  simp only [mul_sub, mul_add, mul_left_comm (Q _ _) (2:ℝ), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
  ring

/-- The archimedean estimate in Theorem 3.4, for every positive semidefinite
form annihilating the constant vector, with individual disk radii. -/
theorem disk_energy {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hrow : ∀ i, ∑ j, Q i j = 0)
    (a : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i ≠ j → r i+r j ≤ ‖a i-a j‖) :
    (∑ i, ∑ j, Q i j * (if i=j then Real.log (r i) else Real.log ‖a i-a j‖)) ≤ 0 := by
  have h := logKernel_form_nonneg hQ a r hr
  have he (i j : ι) : averagePair (fun z w => Real.log ‖w-z‖) (a i) (a j) (r i) (r j) =
      (if i=j then Real.log (r i) else Real.log ‖a i-a j‖) := by
    by_cases e : i=j
    · subst j
      simpa using self_interaction (a i) (r i)
    · rw [if_neg e]
      exact separate_interaction (hr i) (hr j) (hsep i j e)
  simp_rw [fun i j => averaged_logKernel (a i) (a j) (r i) (hr j), he] at h
  rw [neutral_terms hQ hrow] at h
  linarith

end Laguerre.Energy.Archimedean
