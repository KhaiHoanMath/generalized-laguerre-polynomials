import Laguerre.ImaginaryPolynomialJets

/-!
# Quantitative Taylor coefficients of actual Hermite branches

Cauchy's estimate on the proved common disk bounds every coefficient of
every branch power. The resulting estimate is uniform in the selected
Hermite root and in all jet orders used by the finite interpolation map.
These are bounds for actual Taylor coefficients, rather than bounds
assumed for an abstract matrix.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set
open scoped Topology

namespace HermiteDiskBranch
variable {n : ℕ} {z : ℂ} (f : HermiteDiskBranch n z)

/-- The normalized Taylor coefficient of a power of an actual branch. -/
def powerCoefficient (i k : ℕ) : ℂ :=
  iteratedDeriv k (fun v => (f.value v)^i) 0/(k.factorial:ℂ)

theorem norm_powerCoefficient_le (hn : 2≤n) (i k : ℕ) :
    ‖f.powerCoefficient i k‖≤
      ((n:ℝ)^(2*n+1))^i*(2*((n:ℝ)+1))^k := by
  let R : ℝ := (2*((n:ℝ)+1))⁻¹
  have hR : 0<R := by dsimp [R]; positivity
  have hRD : R<1/((n:ℝ)+1) := by
    dsimp [R]
    rw [inv_eq_one_div]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [show (0:ℝ)≤n by positivity]
  have hclosed : Metric.closedBall (0:ℂ) R⊆hermiteBranchDisk n := by
    intro v hv
    apply mem_hermiteBranchDisk_iff.mpr
    have hh : ‖v‖≤R := by simpa using hv
    exact hh.trans_lt hRD
  have hcont : DiffContOnCl ℂ (fun v => (f.value v)^i) (Metric.ball 0 R) :=
    (f.analytic.differentiableOn.pow i).diffContOnCl_ball hclosed
  have hbd (v : ℂ) (hv : v∈Metric.sphere (0:ℂ) R) :
      ‖(f.value v)^i‖≤((n:ℝ)^(2*n+1))^i := by
    have hvD : v∈hermiteBranchDisk n := hclosed (Metric.sphere_subset_closedBall hv)
    have hv1 : ‖v‖≤1 := by
      have hh := mem_hermiteBranchDisk_iff.mp hvD
      have hden : 1/((n:ℝ)+1)≤1 := by apply (div_le_iff₀ (by positivity)).mpr; simp
      exact hh.le.trans hden
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hermiteScaling_root_norm_lt_power hn hv1
      (f.isRoot v hvD)).le _
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hcont hbd
  have hfac : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [powerCoefficient,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hfac).mpr
  apply hc.trans_eq
  dsimp [R]
  rw [inv_pow,div_inv_eq_mul]
  ring

/-- All entries evaluated at Hermite nodes in the full jet range have
a single explicit exponential bound. Rational descent and rank remain
separate algebraic questions. -/
theorem norm_powerCoefficient_le_exp (hn : 4≤n) {i k : ℕ}
    (hi : i<n) (hk : k≤2*n^2+1) :
    ‖f.powerCoefficient i k‖≤Real.exp (8*(n:ℝ)^2*Real.log n) := by
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hn1 : (1:ℝ)≤n := by linarith
  have hT : 1≤(n:ℝ)^(2*n+1) := one_le_pow₀ hn1
  have hR : 2*((n:ℝ)+1)≤(n:ℝ)^2 := by nlinarith
  have hpow := mul_le_mul
    (pow_le_pow_right₀ hT (Nat.le_of_lt hi))
    (pow_le_pow_left₀ (by positivity : 0≤2*((n:ℝ)+1)) hR k)
    (by positivity) (by positivity : 0≤((n:ℝ)^(2*n+1))^n)
  apply (f.norm_powerCoefficient_le (by omega) i k).trans
  apply hpow.trans
  rw [←pow_mul,←pow_mul,←pow_add]
  have he : (2*n+1)*n+2*k≤8*n^2 := by nlinarith
  apply (pow_le_pow_right₀ hn1 he).trans_eq
  rw [show 8*(n:ℝ)^2=((8*n^2:ℕ):ℝ) by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log hn0]

/-- The Taylor data are intrinsic to the initial Hermite root, independent
of the choice made in constructing the analytic continuation. -/
theorem powerCoefficient_eq (hn : 0<n) (g : HermiteDiskBranch n z) (i k : ℕ) :
    f.powerCoefficient i k=g.powerCoefficient i k := by
  have he : Set.EqOn f.value g.value (hermiteBranchDisk n) :=
    (hermiteAnalyticFamily n).analytic_roots_eq_of_eq hn Metric.isOpen_ball
      (isSimplyConnected_hermiteBranchDisk n)
      (fun v hv => hermiteAnalyticFamily_regular (mem_hermiteBranchDisk_iff.mp hv))
      f.analytic.continuousOn g.analytic.continuousOn f.isRoot g.isRoot
      (zero_mem_hermiteBranchDisk n) (f.at_zero.trans g.at_zero.symm)
  have hgerm : (fun v => (f.value v)^i)=ᶠ[𝓝 (0:ℂ)] (fun v => (g.value v)^i) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0<1/((n:ℝ)+1) by positivity)] with v hv
    rw [he hv]
  unfold powerCoefficient
  rw [hgerm.iteratedDeriv_eq k]

end HermiteDiskBranch
end Laguerre
