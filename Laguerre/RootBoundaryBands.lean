import Laguerre.RootBoundaryLeftGerm

/-!
# Propagation of the carried boundary-angle band

This module isolates the elementary logarithmic facts and the analytic
interval transport used to keep actual continued root arguments in
`(0,2π]`. Crossing roots have odd-multiple limiting angles, and the top
one becomes the positive branch by the resolved-germ uniqueness theorem.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- A complex exponential which is positive real equals the exponential
of the real part of its exponent. -/
theorem exp_eq_exp_re_of_positive {z : ℂ}
    (him : (Complex.exp z).im=0) (hre : 0<(Complex.exp z).re) :
    Complex.exp z=Complex.exp (z.re:ℂ) := by
  have hz : Complex.exp z=((Complex.exp z).re:ℂ) := Complex.ext rfl him
  have hr : (Complex.exp z).re=Real.exp z.re := by
    calc
      _ = ‖((Complex.exp z).re:ℂ)‖ := (Complex.norm_of_nonneg hre.le).symm
      _ = ‖Complex.exp z‖ := by rw [←hz]
      _ = _ := Complex.norm_exp z
  rw [hz,hr,Complex.ofReal_exp]

/-- An angle strictly between zero and `2π` cannot exponentiate to a
positive real number. -/
theorem exp_not_positive_of_im_mem_Ioo {z : ℂ}
    (hz : z.im∈Ioo (0:ℝ) (2*Real.pi)) :
    ¬((Complex.exp z).im=0 ∧ 0<(Complex.exp z).re) := by
  rintro ⟨hi,hr⟩
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (exp_eq_exp_re_of_positive hi hr)
  have him : z.im=(k:ℝ)*(2*Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have hkpos : (0:ℝ)<k := by nlinarith [Real.pi_pos,hz.1]
  have hklt : (k:ℝ)<1 := by nlinarith [Real.pi_pos,hz.2]
  have hi : (0:ℤ)<k := by exact_mod_cast hkpos
  have hj : k<(1:ℤ) := by exact_mod_cast hklt
  omega

/-- The imaginary part of a continuous logarithm of a positive real
function is constant on every connected parameter space. -/
theorem continuous_log_im_constant_of_positive {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {L : A → ℂ} (hL : Continuous L)
    (hpos : ∀ a, (Complex.exp (L a)).im=0 ∧ 0<(Complex.exp (L a)).re)
    (a₀ : A) : ∀ a, (L a).im=(L a₀).im := by
  let u : A → ℂ := fun a => L a-((L a).re:ℂ)
  have hu : Continuous u := hL.sub (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hL))
  have he (a : A) : Complex.exp (u a)=1 := by
    dsimp [u]
    rw [Complex.exp_sub,exp_eq_exp_re_of_positive (hpos a).1 (hpos a).2]
    exact div_self (Complex.exp_ne_zero _)
  have hc := continuous_log_unique hu (continuous_const (y:=u a₀))
    (fun a => (he a).trans (he a₀).symm) a₀ rfl
  intro a
  have hi := congrArg Complex.im (congr_fun hc a)
  simpa [u] using hi

/-- A crossing logarithm whose angle lies in the closed normalized band
is separated from both endpoints by exactly the half-step `π/N`. -/
theorem crossing_log_angle_bounds {N : ℕ} (hN : 0<N) {c : ℝ} (hc : 0<c) {l : ℂ}
    (hpow : (Complex.exp l)^N=-(c:ℂ))
    (hband : l.im∈Icc (0:ℝ) (2*Real.pi)) :
    Real.pi/(N:ℝ)≤l.im ∧ l.im≤2*Real.pi-Real.pi/(N:ℝ) := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have he : Complex.exp ((N:ℂ)*l)=Complex.exp ((Real.log c:ℂ)+(Real.pi:ℂ)*Complex.I) := by
    rw [Complex.exp_nat_mul,hpow,Complex.exp_add,←Complex.ofReal_exp,
      Real.exp_log hc,Complex.exp_pi_mul_I]
    ring
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hang : (N:ℝ)*l.im=Real.pi+(k:ℝ)*(2*Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have hkl : (-1:ℝ)<k := by nlinarith [Real.pi_pos,hband.1]
  have hku : (k:ℝ)<N := by nlinarith [Real.pi_pos,hband.2]
  have hk0 : (0:ℤ)≤k := by
    have : (-1:ℤ)<k := by exact_mod_cast hkl
    omega
  have hkN : k≤(N:ℤ)-1 := by
    have : k<(N:ℤ) := by exact_mod_cast hku
    omega
  have hk0r : (0:ℝ)≤k := by exact_mod_cast hk0
  have hkNr : (k:ℝ)≤(N:ℝ)-1 := by exact_mod_cast hkN
  have hmul : Real.pi/(N:ℝ)*(N:ℝ)=Real.pi := div_mul_cancel₀ _ hNr.ne'
  constructor <;> nlinarith [Real.pi_pos]

/-- The carried boundary logarithm is continuous on every real set of
regular parameters. -/
theorem continuousOn_upper_root_log_boundary {n : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {I : Set ℝ} (hI : ∀ t∈I, IsRegularRootParameter n (t:ℂ)) :
    ContinuousOn (fun t : ℝ => upperRootExtension L t) I := by
  have hc := continuousOn_upperExtension_of_real_limits (U:={s | IsRegularRootParameter n s})
    hL (fun t ht => exists_regular_upper_root_log_limit hn hF hL hFr he ht)
  exact hc.comp Complex.continuous_ofReal.continuousOn (fun t ht =>
    ⟨by simp [rootClosedUpperHalfPlane],hI t ht⟩)

end Laguerre
