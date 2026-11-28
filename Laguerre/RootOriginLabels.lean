import Laguerre.RootBoundaryMonotone
import Laguerre.SingularRootArguments

/-!
# Identifying the ordered roots with the near-origin phase labels

The carried argument of label `i` tends to `(2*i+1)*π/n` as the positive
parameter tends to zero. Distinct singular phases form a strictly ordered
finite grid, so the order chosen at parameter one agrees with the paper's
near-origin labels.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- The carried logarithm of a negative real power has one of the
canonical odd grid phases when its imaginary part is in the closed band. -/
theorem exists_crossing_log_phase_index {n : ℕ} (hn : 0<n)
    {c : ℝ} (hc : 0<c) {l : ℂ}
    (hpow : (Complex.exp l)^n=-(c:ℂ))
    (hband : l.im∈Icc (0:ℝ) (2*Real.pi)) :
    ∃ j : Fin n, l.im=(2*(j.val:ℝ)+1)*Real.pi/(n:ℝ) := by
  have hb := crossing_log_angle_bounds hn hc hpow hband
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn
  have hstep : 0<Real.pi/(n:ℝ) := div_pos Real.pi_pos hnp
  have hlband : l.im∈Ioo (0:ℝ) (2*Real.pi) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hslit := neg_mem_slitPlane_of_power_eq_neg hc hpow
  have heq : l=positiveCutLog (Complex.exp l) :=
    exp_inj_of_im_mem_Ioo_zero_two_pi hlband (positiveCutLog_im_mem hslit)
      (exp_positiveCutLog (Complex.exp_ne_zero l)).symm
  obtain ⟨j,hj,_⟩ := exists_unique_crossing_argument_index hn hc hpow
  refine ⟨j,?_⟩
  calc
    l.im=(positiveCutLog (Complex.exp l)).im := congrArg Complex.im heq
    _ = Complex.arg (-Complex.exp l)+Real.pi := by simp [positiveCutLog,Complex.log_im]
    _ = _ := hj

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)
include B

/-- Every actual ordered branch tends to the unique root of `H n 0`. -/
theorem tendsto_root_at_origin_upper (hn : 0<n) (i : Fin n) :
    Tendsto (B.root i) (𝓝[rootUpperHalfPlane] (0:ℂ)) (𝓝 0) := by
  obtain ⟨z,hz,hlim⟩ := exists_upper_root_boundary_limit hn
    (B.root_continuous_upper i) (B.upper_isRoot i) (0:ℝ)
  have hz0 : z=0 := by
    simp only [Complex.ofReal_zero,H_param_zero,IsRoot.def,eval_pow,eval_X] at hz
    exact eq_zero_of_pow_eq_zero hz
  simpa only [Complex.ofReal_zero,hz0] using hlim

/-- The positive-axis phases of the globally ordered family have exactly
the manuscript's near-origin labeling. -/
theorem tendsto_log_im_at_origin (hn : 2≤n) (i : Fin n) :
    Tendsto (fun s : ℝ => (B.log i s).im) (𝓝[>] (0:ℝ))
      (𝓝 ((2*(i.val:ℝ)+1)*Real.pi/(n:ℝ))) := by
  have hn0 : 0<n := by omega
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn0
  have hexists (k : Fin n) : ∃ l : ℂ,
      (Complex.exp l)^n=-(crossingConstant n 0:ℂ) ∧
      Tendsto (normalizedCrossingLog (B.log k) n 0)
        (𝓝[rootUpperHalfPlane] (0:ℂ)) (𝓝 l) ∧
      Tendsto (fun s : ℝ => (B.log k s).im) (𝓝[>] (0:ℝ)) (𝓝 l.im) := by
    obtain ⟨l,hpow,hlim⟩ := exists_singular_root_log_asymptotic (m:=0) hn0
      (B.root_continuous_upper k) (B.log_continuous_upper k)
      (B.upper_isRoot k) (B.upper_exp_log k)
      (by simpa only [Nat.cast_zero,neg_zero] using B.tendsto_root_at_origin_upper hn0 k)
    have hnorm : Tendsto (normalizedCrossingLog (B.log k) n 0)
        (𝓝[rootUpperHalfPlane] (0:ℂ)) (𝓝 l) := by
      convert hlim using 1 <;> simp [normalizedCrossingLog,funext_iff]
    have hang := (singular_boundary_angle_limits_of_normalized_limit (m:=0) hn0
      (B.root_continuous_upper k) (B.log_continuous_upper k)
      (B.upper_isRoot k) (B.upper_exp_log k)
      (by simpa only [Nat.cast_zero,neg_zero] using hnorm)).1
    refine ⟨l,by simpa only [Nat.sub_zero] using hpow,hnorm,?_⟩
    apply (show Tendsto (fun s : ℝ => (upperRootExtension (B.log k) s).im)
        (𝓝[>] (0:ℝ)) (𝓝 l.im) by simpa only [Nat.cast_zero,neg_zero,zero_add] using hang).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [B.upper_log_eq_on_positive k hs]
  choose l hlpow hlnorm hlim using hexists
  have hband (k : Fin n) : (l k).im∈Icc (0:ℝ) (2*Real.pi) := by
    constructor
    · apply ge_of_tendsto (hlim k)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (B.positive_range hn0 k hs).1.le
    · apply le_of_tendsto (hlim k)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (B.positive_range hn0 k hs).2.le
  have hmono : Monotone (fun k : Fin n => (l k).im) := by
    intro j k hjk
    apply le_of_tendsto_of_tendsto (hlim j) (hlim k)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (B.positive_order hn hs).monotone hjk
  have hne {j k : Fin n} (hjk : j≠k) : (l j).im≠(l k).im := by
    apply singular_boundary_angles_ne (m:=0) hn0
      (B.root_continuous_upper j) (B.root_continuous_upper k)
      (B.upper_isRoot j) (B.upper_isRoot k) (B.upper_exp_log j) (B.upper_exp_log k)
    · simpa only [Nat.sub_zero] using hlpow j
    · simpa only [Nat.sub_zero] using hlpow k
    · simpa only [Nat.cast_zero,neg_zero] using hlnorm j
    · simpa only [Nat.cast_zero,neg_zero] using hlnorm k
    · refine ⟨Complex.I,by simp [rootUpperHalfPlane],?_⟩
      exact fun he => hjk (B.fiber_injective Complex.I
        (rootUpperHalfPlane_subset_slitPlane (by simp [rootUpperHalfPlane])) he)
  have hstrict : StrictMono (fun k : Fin n => (l k).im) :=
    fun j k hjk => lt_of_le_of_ne (hmono hjk.le) (hne hjk.ne)
  choose J hJ using (fun k : Fin n => exists_crossing_log_phase_index hn0
    (crossingConstant_pos (Nat.zero_le n)) (hlpow k) (hband k))
  have hJstrict : StrictMono J := by
    intro j k hjk
    have hh := hstrict hjk
    change (l j).im<(l k).im at hh
    rw [hJ j,hJ k] at hh
    have hnum := (div_lt_div_iff_of_pos_right hnp).mp hh
    have hcast : ((J j).val:ℝ)<(J k).val := by nlinarith [Real.pi_pos]
    exact_mod_cast hcast
  have hJid : J=id := hJstrict.eq_id
  have hJi : J i=i := congrFun hJid i
  have hphase := hJ i
  rw [hJi] at hphase
  simpa only [hphase] using hlim i

end OrderedRootLogFamily
end Laguerre
