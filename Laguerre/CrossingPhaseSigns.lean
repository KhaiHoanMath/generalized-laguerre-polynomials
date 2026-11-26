import Laguerre.RootBoundaryInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Phase signs for the singular crossings

These are elementary sign and grid consequences for the canonical
logarithms. The analytic identification of actual boundary phases with
these grids is supplied separately. In particular the negative-real
square-root ambiguity is excluded by the strict right-side phase range.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- In the canonical phase range, a nonnegative normalized sine is exactly
the lower bound of 2π on the sum of the two root arguments. -/
theorem sin_half_phase_nonneg_iff {a : ℝ} (hlo : 0 < a) (hhi : a < 4*Real.pi) :
    0 ≤ Real.sin ((a-2*Real.pi)/2) ↔ 2*Real.pi ≤ a := by
  constructor
  · intro hsin
    by_contra! hbad
    have hneg := Real.sin_neg_of_neg_of_neg_pi_lt
      (show (a-2*Real.pi)/2 < 0 by linarith)
      (show -Real.pi < (a-2*Real.pi)/2 by linarith)
    exact hneg.not_ge hsin
  · intro ha
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith

/-- Strictly interior phase sums give a strictly positive imaginary part
of the canonically normalized exponential. -/
theorem im_exp_half_logs_pos {u v : ℂ}
    (hlo : 2*Real.pi < u.im+v.im) (hhi : u.im+v.im < 4*Real.pi) :
    0 < (Complex.exp ((u+v-2*Real.pi*Complex.I)/2)).im := by
  rw [Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  have hphase : ((u+v-2*Real.pi*Complex.I)/2).im=(u.im+v.im-2*Real.pi)/2 := by
    simp [Complex.div_ofNat_im,Complex.mul_im,Complex.mul_re]
  rw [hphase]
  apply Real.sin_pos_of_pos_of_lt_pi <;> linarith

/-- The exponential has the same imaginary-part sign as its phase sine;
its real part contributes a strictly positive factor. -/
theorem im_exp_half_logs_nonneg_iff_sin {u v : ℂ} :
    0 ≤ (Complex.exp ((u+v-2*Real.pi*Complex.I)/2)).im ↔
      0 ≤ Real.sin ((u.im+v.im-2*Real.pi)/2) := by
  rw [Complex.exp_im]
  have hphase : ((u+v-2*Real.pi*Complex.I)/2).im=(u.im+v.im-2*Real.pi)/2 := by
    simp [Complex.div_ofNat_im,Complex.mul_im,Complex.mul_re]
  rw [hphase,mul_nonneg_iff_of_pos_left (Real.exp_pos _)]

/-- The sign on the preceding real interval passes to the limiting phase
sine even when the modulus itself tends to zero. -/
theorem sin_half_phase_limit_nonneg {A : Type*} {l : Filter A} [l.NeBot]
    {u v q : A → ℂ} {a : ℝ}
    (hphase : Tendsto (fun x => (u x).im+(v x).im) l (𝓝 a))
    (hq : ∀ᶠ x in l, q x=Complex.exp ((u x+v x-2*Real.pi*Complex.I)/2))
    (hsign : ∀ᶠ x in l, 0 ≤ (q x).im) :
    0 ≤ Real.sin ((a-2*Real.pi)/2) := by
  have ht : Tendsto (fun x => Real.sin (((u x).im+(v x).im-2*Real.pi)/2)) l
      (𝓝 (Real.sin ((a-2*Real.pi)/2))) :=
    Real.continuous_sin.continuousAt.tendsto.comp
      ((hphase.sub_const (2*Real.pi)).div_const 2)
  apply ge_of_tendsto ht
  filter_upwards [hq,hsign] with x hx hxs
  rw [hx] at hxs
  exact im_exp_half_logs_nonneg_iff_sin.mp hxs

/-- The canonical exponential sign determines the right-side phase sum,
with no unchosen square-root sign. -/
theorem im_exp_half_logs_nonneg_iff {u v : ℂ}
    (hlo : 0 < u.im+v.im) (hhi : u.im+v.im < 4*Real.pi) :
    0 ≤ (Complex.exp ((u+v-2*Real.pi*Complex.I)/2)).im ↔
      2*Real.pi ≤ u.im+v.im := by
  rw [Complex.exp_im]
  have hphase : ((u+v-2*Real.pi*Complex.I)/2).im=(u.im+v.im-2*Real.pi)/2 := by
    simp [Complex.div_ofNat_im,Complex.mul_im,Complex.mul_re]
  rw [hphase,mul_nonneg_iff_of_pos_left (Real.exp_pos _)]
  exact sin_half_phase_nonneg_iff hlo hhi

/-- A limiting phase sum in the strict upper-sign range gives positive
imaginary part near the boundary. No convergence of logarithm real parts
is required, so this applies when the roots themselves vanish. -/
theorem eventually_modulus_im_pos_of_argument_sum_limit {A : Type*} {l : Filter A}
    {u v q : A → ℂ} {a : ℝ}
    (hphase : Tendsto (fun x => (u x).im+(v x).im) l (𝓝 a))
    (hq : ∀ᶠ x in l, q x=Complex.exp ((u x+v x-2*Real.pi*Complex.I)/2))
    (hlo : 2*Real.pi < a) (hhi : a < 4*Real.pi) :
    ∀ᶠ x in l, 0 < (q x).im := by
  filter_upwards [hq,hphase.eventually (Ioo_mem_nhds hlo hhi)] with x hx hbounds
  rw [hx]
  exact im_exp_half_logs_pos hbounds.1 hbounds.2

/-- The canonical odd phase associated with a crossing root. -/
def crossingGridPhase {N : ℕ} (j : Fin N) : ℝ :=
  (2*(j.val:ℝ)+1)*Real.pi/(N:ℝ)

/-- Every odd crossing phase lies strictly between zero and 2π. -/
theorem crossingGridPhase_bounds {N : ℕ} (hN : 0 < N) (j : Fin N) :
    0 < crossingGridPhase j ∧ crossingGridPhase j < 2*Real.pi := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hj0 : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  have hjN : (j.val:ℝ)+1 ≤ N := by exact_mod_cast j.isLt
  constructor
  · unfold crossingGridPhase
    positivity
  · apply (div_lt_iff₀ hNR).mpr
    nlinarith [Real.pi_pos]

/-- The left-side phase after one upper semicircle is at most 2π; equality
occurs precisely for the maximal crossing root. -/
theorem crossingGridPhase_shift_bounds {N : ℕ} (hN : 0 < N) (j : Fin N) :
    0 < crossingGridPhase j+Real.pi/N ∧
    crossingGridPhase j+Real.pi/N ≤ 2*Real.pi ∧
    (crossingGridPhase j+Real.pi/N=2*Real.pi ↔ j.val+1=N) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hjN : (j.val:ℝ)+1 ≤ N := by exact_mod_cast j.isLt
  have hstep : 0 < Real.pi/(N:ℝ) := div_pos Real.pi_pos hNR
  have hmul : (crossingGridPhase j+Real.pi/N)*(N:ℝ)=
      2*((j.val:ℝ)+1)*Real.pi := by
    dsimp [crossingGridPhase]
    field_simp
    ring
  refine ⟨add_pos (crossingGridPhase_bounds hN j).1 hstep,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right hNR).mp
    rw [hmul]
    nlinarith [Real.pi_pos]
  · constructor
    · intro he
      rw [he] at hmul
      have hj : (j.val:ℝ)+1=N := by nlinarith [Real.pi_pos]
      exact_mod_cast hj
    · intro hj
      have hjR : (j.val:ℝ)+1=N := by exact_mod_cast hj
      rw [hjR] at hmul
      nlinarith

/-- With two vanishing branches, the previous nonnegative sign forces the
left phase sum into `(2π,4π]`. The endpoint can occur only when both branches
are the maximal germ, hence is exactly the real-root case. -/
theorem crossing_pair_left_phase_bounds {N : ℕ} (hN : 0 < N) (j k : Fin N)
    (hsign : 0 ≤ Real.sin ((crossingGridPhase j+crossingGridPhase k-2*Real.pi)/2)) :
    2*Real.pi < crossingGridPhase j+Real.pi/N+(crossingGridPhase k+Real.pi/N) ∧
    crossingGridPhase j+Real.pi/N+(crossingGridPhase k+Real.pi/N) ≤ 4*Real.pi ∧
    (crossingGridPhase j+Real.pi/N+(crossingGridPhase k+Real.pi/N)=4*Real.pi ↔
      j.val+1=N ∧ k.val+1=N) := by
  obtain ⟨hjlo,hjhi⟩ := crossingGridPhase_bounds hN j
  obtain ⟨hklo,hkhi⟩ := crossingGridPhase_bounds hN k
  have hright : 2*Real.pi ≤ crossingGridPhase j+crossingGridPhase k :=
    (sin_half_phase_nonneg_iff (by linarith) (by linarith)).mp hsign
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hstep : 0 < Real.pi/(N:ℝ) := div_pos Real.pi_pos hNR
  obtain ⟨_,hjleft,hjmax⟩ := crossingGridPhase_shift_bounds hN j
  obtain ⟨_,hkleft,hkmax⟩ := crossingGridPhase_shift_bounds hN k
  refine ⟨by linarith,by linarith,?_⟩
  constructor
  · intro he
    exact ⟨hjmax.mp (by linarith),hkmax.mp (by linarith)⟩
  · rintro ⟨hj,hk⟩
    rw [hjmax.mpr hj,hkmax.mpr hk]
    ring

/-- With one vanishing and one residual branch, the prior sign forces the
residual phase to be 2π. The left phase is strictly above 2π, and reaches
4π only for the maximal vanishing germ. -/
theorem crossing_single_left_phase_bounds {N : ℕ} (hN : 0 < N) (j : Fin N)
    {b : ℝ} (hb : b=0 ∨ b=2*Real.pi)
    (hsign : 0 ≤ Real.sin ((crossingGridPhase j+b-2*Real.pi)/2)) :
    b=2*Real.pi ∧
    2*Real.pi < crossingGridPhase j+Real.pi/N+b ∧
    crossingGridPhase j+Real.pi/N+b ≤ 4*Real.pi ∧
    (crossingGridPhase j+Real.pi/N+b=4*Real.pi ↔ j.val+1=N) := by
  obtain ⟨hjlo,hjhi⟩ := crossingGridPhase_bounds hN j
  have hbval : b=2*Real.pi := by
    rcases hb with hb | hb
    · rw [hb,add_zero] at hsign
      have hright := (sin_half_phase_nonneg_iff hjlo (by linarith)).mp hsign
      exact (hjhi.not_ge hright).elim
    · exact hb
  obtain ⟨hlo,hhi,heq⟩ := crossingGridPhase_shift_bounds hN j
  refine ⟨hbval,?_,?_,?_⟩
  · rw [hbval]
    linarith
  · rw [hbval]
    linarith
  · rw [hbval]
    constructor
    · intro h
      exact heq.mp (by linarith)
    · intro h
      rw [heq.mpr h]
      ring

/-- Except for two maximal germs, the left-side pair phase is strictly
inside the range giving positive imaginary part. -/
theorem crossing_pair_left_phase_strict {N : ℕ} (hN : 0 < N) (j k : Fin N)
    (hsign : 0 ≤ Real.sin ((crossingGridPhase j+crossingGridPhase k-2*Real.pi)/2))
    (hnot : ¬ (j.val+1=N ∧ k.val+1=N)) :
    2*Real.pi < crossingGridPhase j+Real.pi/N+(crossingGridPhase k+Real.pi/N) ∧
    crossingGridPhase j+Real.pi/N+(crossingGridPhase k+Real.pi/N) < 4*Real.pi := by
  obtain ⟨hlo,hhi,heq⟩ := crossing_pair_left_phase_bounds hN j k hsign
  exact ⟨hlo,lt_of_le_of_ne hhi (fun he => hnot (heq.mp he))⟩

/-- Except for the maximal vanishing germ, the one-vanishing-branch left
phase lies strictly inside the range giving positive imaginary part. -/
theorem crossing_single_left_phase_strict {N : ℕ} (hN : 0 < N) (j : Fin N)
    {b : ℝ} (hb : b=0 ∨ b=2*Real.pi)
    (hsign : 0 ≤ Real.sin ((crossingGridPhase j+b-2*Real.pi)/2))
    (hnot : j.val+1 ≠ N) :
    2*Real.pi < crossingGridPhase j+Real.pi/N+b ∧
    crossingGridPhase j+Real.pi/N+b < 4*Real.pi := by
  obtain ⟨_,hlo,hhi,heq⟩ := crossing_single_left_phase_bounds hN j hb hsign
  exact ⟨hlo,lt_of_le_of_ne hhi (fun he => hnot (heq.mp he))⟩

/-- A crossing root whose shifted canonical phase is 2π rotates to a
strictly positive real root. This fixes the endpoint case in the sign
argument by an exact exponential identity. -/
theorem crossing_rotation_mul_positive_of_phase {N : ℕ} {w : ℂ}
    (hw : w ≠ 0) (hphase : Complex.arg (-w)+Real.pi+Real.pi/N=2*Real.pi) :
    (Complex.exp ((Real.pi:ℂ)*Complex.I/(N:ℂ))*w).im=0 ∧
      0 < (Complex.exp ((Real.pi:ℂ)*Complex.I/(N:ℂ))*w).re := by
  let L : ℂ := Complex.log (-w)+(Real.pi:ℂ)*Complex.I
  have hLe : Complex.exp L=w := by
    dsimp [L]
    rw [Complex.exp_add,Complex.exp_log (neg_ne_zero.mpr hw),Complex.exp_pi_mul_I]
    ring
  let Z : ℂ := L+(Real.pi:ℂ)*Complex.I/(N:ℂ)
  have hZe : Complex.exp Z=Complex.exp ((Real.pi:ℂ)*Complex.I/(N:ℂ))*w := by
    dsimp [Z]
    rw [Complex.exp_add,hLe,mul_comm]
  have hZi : Z.im=2*Real.pi := by
    simpa [Z,L,Complex.log_im,Complex.mul_im,Complex.mul_re,Complex.div_natCast_im] using hphase
  rw [←hZe]
  constructor
  · rw [Complex.exp_im,hZi,Real.sin_two_pi,mul_zero]
  · rw [Complex.exp_re,hZi,Real.cos_two_pi,mul_one]
    exact Real.exp_pos _

/-- The maximal odd-grid crossing germ rotates to a positive real root. -/
theorem crossing_rotation_mul_positive_of_maximal {N : ℕ} (hN : 0 < N)
    (j : Fin N) {w : ℂ} (hw : w ≠ 0)
    (hphase : Complex.arg (-w)+Real.pi=crossingGridPhase j) (hj : j.val+1=N) :
    (Complex.exp ((Real.pi:ℂ)*Complex.I/(N:ℂ))*w).im=0 ∧
      0 < (Complex.exp ((Real.pi:ℂ)*Complex.I/(N:ℂ))*w).re := by
  apply crossing_rotation_mul_positive_of_phase hw
  rw [hphase]
  exact (crossingGridPhase_shift_bounds hN j).2.2.mpr hj

end Laguerre
