import Laguerre.HermiteBranchBounds

/-!
# Simultaneous actual Hermite branches on a numerical disk

The common disk supports a complete family of actual upper roots and their
conjugate partners. Positivity and pairing hold throughout the numerical
real interval, rather than only at an unspecified sufficiently small scale.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

def hermiteBranchDisk (n : ℕ) : Set ℂ := Metric.ball 0 (1/((n:ℝ)+1))

theorem zero_mem_hermiteBranchDisk (n : ℕ) : (0:ℂ) ∈ hermiteBranchDisk n :=
  Metric.mem_ball_self (by positivity)

theorem isSimplyConnected_hermiteBranchDisk (n : ℕ) :
    IsSimplyConnected (hermiteBranchDisk n) := by
  let : ContractibleSpace (hermiteBranchDisk n) :=
    (convex_ball (0:ℂ) (1/((n:ℝ)+1))).contractibleSpace
    ⟨0, zero_mem_hermiteBranchDisk n⟩
  exact SimplyConnectedSpace.ofContractible _

theorem mem_hermiteBranchDisk_iff {n : ℕ} {v : ℂ} :
    v ∈ hermiteBranchDisk n ↔ ‖v‖ < 1/((n:ℝ)+1) := by simp [hermiteBranchDisk]

theorem neg_mem_hermiteBranchDisk {n : ℕ} {v : ℂ} (hv : v ∈ hermiteBranchDisk n) :
    -v ∈ hermiteBranchDisk n := by simpa [hermiteBranchDisk] using hv

theorem conj_mem_hermiteBranchDisk {n : ℕ} {v : ℂ} (hv : v ∈ hermiteBranchDisk n) :
    (starRingEnd ℂ) v ∈ hermiteBranchDisk n := by simpa [hermiteBranchDisk] using hv

/-- An actual branch through a specified Hermite root on the proved disk. -/
structure HermiteDiskBranch (n : ℕ) (z : ℂ) where
  value : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ value (hermiteBranchDisk n)
  at_zero : value 0 = z
  isRoot : ∀ v ∈ hermiteBranchDisk n, (hermiteScaling n v).IsRoot (value v)

theorem exists_hermiteDiskBranch {n : ℕ} (hn : 0<n) {z : ℂ}
    (hz : Hermite.hermiteValue z n = 0) : Nonempty (HermiteDiskBranch n z) := by
  obtain ⟨f, hf, hf0, hr⟩ := exists_hermite_root_on_explicit_disk hn hz
  exact ⟨⟨f, hf, hf0, hr⟩⟩

namespace HermiteDiskBranch
variable {n : ℕ} {z w : ℂ}

theorem initial_eq_of_value_eq (hn : 0<n) (f : HermiteDiskBranch n z)
    (g : HermiteDiskBranch n w) {v : ℂ} (hv : v ∈ hermiteBranchDisk n)
    (hfg : f.value v = g.value v) : z = w := by
  have he := (hermiteAnalyticFamily n).analytic_roots_eq_of_eq hn Metric.isOpen_ball
    (isSimplyConnected_hermiteBranchDisk n)
    (fun v hv => hermiteAnalyticFamily_regular (mem_hermiteBranchDisk_iff.mp hv))
    f.analytic.continuousOn g.analytic.continuousOn f.isRoot g.isRoot hv hfg
      (zero_mem_hermiteBranchDisk n)
  simpa only [f.at_zero, g.at_zero] using he

/-- Reflection of the scaling parameter gives the opposite initial root. -/
def reflected (f : HermiteDiskBranch n z) : HermiteDiskBranch n (-z) where
  value := fun v => -f.value (-v)
  analytic := by
    intro v hv
    exact ((f.analytic (-v) (neg_mem_hermiteBranchDisk hv)).comp
      analyticAt_id.neg).neg
  at_zero := by simp [f.at_zero]
  isRoot := by
    intro v hv
    have he := hermiteScaling_eval_reflection n (-v) (f.value (-v))
    simpa only [IsRoot.def, neg_neg, (f.isRoot (-v) (neg_mem_hermiteBranchDisk hv)).eq_zero,
      mul_zero] using he

/-- The real reflection identity holds on the entire numerical interval. -/
theorem real_reflection (hn : 0<n) (f : HermiteDiskBranch n z) (hz : z.re=0)
    {v : ℝ} (hv : (v:ℂ) ∈ hermiteBranchDisk n) :
    f.value (-(v:ℂ)) = -(starRingEnd ℂ) (f.value (v:ℂ)) := by
  let g : ℂ → ℂ := fun u => -(starRingEnd ℂ) (f.value (-(starRingEnd ℂ) u))
  have hg : ContinuousOn g (hermiteBranchDisk n) := by
    apply ContinuousOn.neg
    apply Complex.continuous_conj.comp_continuousOn
    exact f.analytic.continuousOn.comp (Complex.continuous_conj.neg.continuousOn)
      (fun u hu => neg_mem_hermiteBranchDisk (conj_mem_hermiteBranchDisk hu))
  have hroot : ∀ u ∈ hermiteBranchDisk n, (hermiteScaling n u).IsRoot (g u) := by
    intro u hu
    have hr := f.isRoot (-(starRingEnd ℂ) u)
      (neg_mem_hermiteBranchDisk (conj_mem_hermiteBranchDisk hu))
    have hc := hermiteScaling_eval_conj n (-(starRingEnd ℂ) u)
      (f.value (-(starRingEnd ℂ) u))
    have he := hermiteScaling_eval_reflection n (-u)
      ((starRingEnd ℂ) (f.value (-(starRingEnd ℂ) u)))
    simp only [map_neg, starRingEnd_self_apply, hr.eq_zero, map_zero] at hc
    simpa only [IsRoot.def, g, neg_neg, hc, mul_zero] using he
  have hg0 : g 0 = z := by
    apply Complex.ext <;> simp [g, f.at_zero, hz]
  have he := (hermiteAnalyticFamily n).analytic_roots_eq_of_eq hn Metric.isOpen_ball
    (isSimplyConnected_hermiteBranchDisk n)
    (fun u hu => hermiteAnalyticFamily_regular (mem_hermiteBranchDisk_iff.mp hu))
    f.analytic.continuousOn hg f.isRoot hroot (zero_mem_hermiteBranchDisk n)
    (f.at_zero.trans hg0.symm) (neg_mem_hermiteBranchDisk hv)
  simpa [g] using he

theorem im_ne_zero_real (hn : 0<n) (f : HermiteDiskBranch n z)
    (hzre : z.re=0) (hzpos : 0<z.im) {v : ℝ}
    (hv : (v:ℂ) ∈ hermiteBranchDisk n) : (f.value (v:ℂ)).im ≠ 0 := by
  intro he
  have href := f.real_reflection hn hzre hv
  have hval : f.value (v:ℂ) = f.reflected.value (v:ℂ) := by
    simp only [reflected, href, neg_neg]
    exact (Complex.conj_eq_iff_im.mpr he).symm
  have hinit := f.initial_eq_of_value_eq hn f.reflected hv hval
  have h := congrArg Complex.im hinit
  simp only [neg_im] at h
  linarith

/-- A branch starting at a positive imaginary Hermite node remains in the
upper half-plane for every real parameter in the common disk. -/
theorem im_pos_real (hn : 0<n) (f : HermiteDiskBranch n z)
    (hzre : z.re=0) (hzpos : 0<z.im) {v : ℝ}
    (hv : (v:ℂ) ∈ hermiteBranchDisk n) : 0 < (f.value (v:ℂ)).im := by
  let R : ℝ := 1/((n:ℝ)+1)
  let J : Set ℝ := Ioo (-R) R
  have hR : 0<R := by dsimp [R]; positivity
  let := Subtype.preconnectedSpace (isPreconnected_Ioo : IsPreconnected J)
  have hmem (u : J) : (u.val:ℂ) ∈ hermiteBranchDisk n := by
    rw [mem_hermiteBranchDisk_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr u.property
  have hcont : Continuous (fun u : J => (f.value (u.val:ℂ)).im) :=
    Complex.continuous_im.comp (f.analytic.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp continuous_subtype_val) hmem)
  have hvJ : v ∈ J := by
    apply abs_lt.mp
    simpa only [mem_hermiteBranchDisk_iff, Complex.norm_real, Real.norm_eq_abs] using hv
  have hzero : (0:ℝ) ∈ J := ⟨by linarith, hR⟩
  by_contra hnot
  obtain ⟨u, hu⟩ := intermediate_value_univ (⟨v,hvJ⟩ : J) ⟨0,hzero⟩ hcont
    (show (0:ℝ) ∈ Icc (f.value (v:ℂ)).im (f.value (0:ℂ)).im from
      ⟨le_of_not_gt hnot, by rw [f.at_zero]; exact hzpos.le⟩)
  exact f.im_ne_zero_real hn hzre hzpos (hmem u) hu

theorem uncentered_pair_conjugate (hn : 0<n) (f : HermiteDiskBranch n z)
    (hzre : z.re=0) {v : ℝ} (hv : (v:ℂ) ∈ hermiteBranchDisk n) :
    hermiteUncentered f.value (-(v:ℂ)) =
      (starRingEnd ℂ) (hermiteUncentered f.value (v:ℂ)) := by
  simp [hermiteUncentered, f.real_reflection hn hzre hv]

theorem norm_lt (f : HermiteDiskBranch n z) {v : ℂ} (hv : v ∈ hermiteBranchDisk n) :
    ‖f.value v‖ < (n.factorial:ℝ)*2^n+1 := by
  apply hermiteScaling_root_norm_lt ?_ (f.isRoot v hv)
  have hh := mem_hermiteBranchDisk_iff.mp hv
  have hden : 1/((n:ℝ)+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  exact hh.le.trans hden

end HermiteDiskBranch

/-- A complete ordered positive Hermite family on the same explicit disk.
For every positive real scale in that disk its uncentered values are the
distinct upper Laguerre roots, and reflection gives their conjugates. -/
theorem exists_ordered_upper_hermite_branches_on_disk {b : ℕ} (hb : 0<b) :
    ∃ node : Fin b → ℝ, ∃ f : Fin b → ℂ → ℂ,
      StrictMono node ∧ (∀ j, 0<node j) ∧
      (∀ j, Hermite.hermiteValue ((node j:ℂ)*I) (2*b)=0) ∧
      (∀ j, AnalyticOnNhd ℂ (f j) (hermiteBranchDisk (2*b))) ∧
      (∀ j, f j 0=(node j:ℂ)*I) ∧
      (∀ v ∈ hermiteBranchDisk (2*b), Function.Injective (fun j => f j v) ∧
        ∀ j, (hermiteScaling (2*b) v).IsRoot (f j v)) ∧
      (∀ v : ℝ, 0<v → (v:ℂ) ∈ hermiteBranchDisk (2*b) →
        Function.Injective (fun j => hermiteUncentered (f j) (v:ℂ)) ∧
        (∀ j, (H (2*b) (((v:ℂ)⁻¹)^2)).IsRoot (hermiteUncentered (f j) (v:ℂ)) ∧
          0<(hermiteUncentered (f j) (v:ℂ)).im ∧
          hermiteUncentered (f j) (-(v:ℂ))=
            (starRingEnd ℂ) (hermiteUncentered (f j) (v:ℂ))) ∧
        ∀ w : ℂ, (H (2*b) (((v:ℂ)⁻¹)^2)).IsRoot w → ∃ j,
          w=hermiteUncentered (f j) (v:ℂ) ∨
            w=(starRingEnd ℂ) (hermiteUncentered (f j) (v:ℂ))) := by
  obtain ⟨node, hmono, hpos, hnodes, _⟩ := Hermite.exists_ordered_positive_nodes b
  have hn : 0<2*b := by omega
  let B : ∀ j : Fin b, HermiteDiskBranch (2*b) ((node j:ℂ)*I) :=
    fun j => Classical.choice (exists_hermiteDiskBranch hn (hnodes j))
  let f : Fin b → ℂ → ℂ := fun j => (B j).value
  have hi {v : ℂ} (hv : v ∈ hermiteBranchDisk (2*b)) :
      Function.Injective (fun j => f j v) := by
    intro i j he
    apply hmono.injective
    have he0 := (B i).initial_eq_of_value_eq hn (B j) hv he
    have hi := congrArg Complex.im he0
    simpa using hi
  refine ⟨node,f,hmono,hpos,hnodes,(fun j => (B j).analytic),
    (fun j => (B j).at_zero),(fun v hv => ⟨hi hv,fun j => (B j).isRoot v hv⟩),?_⟩
  intro v hv hvD
  have hvC : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  have huinj : Function.Injective (fun j => hermiteUncentered (f j) (v:ℂ)) := by
    intro i j he
    apply hi hvD
    exact (div_left_inj' hvC).mp (sub_left_injective he)
  have hr (j : Fin b) :
      (H (2*b) (((v:ℂ)⁻¹)^2)).IsRoot (hermiteUncentered (f j) (v:ℂ)) :=
    (hermiteScaling_isRoot_iff hvC).mp ((B j).isRoot (v:ℂ) hvD)
  have hp (j : Fin b) : 0<(hermiteUncentered (f j) (v:ℂ)).im := by
    have him := (B j).im_pos_real hn (by simp) (by simpa using hpos j) hvD
    have he : (hermiteUncentered (f j) (v:ℂ)).im=(f j v).im/v := by
      simp [hermiteUncentered, ←Complex.ofReal_inv, ←Complex.ofReal_pow]
    rw [he]
    exact div_pos him hv
  refine ⟨huinj, (fun j => ⟨hr j, hp j,
    (B j).uncentered_pair_conjugate hn (by simp) hvD⟩), ?_⟩
  intro w hw
  apply upper_half_root_family_exhausts (b:=b) (s:=(v⁻¹)^2)
    (by positivity) (fun j => hermiteUncentered (f j) (v:ℂ)) huinj hp
  · intro j
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv] using hr j
  · simpa only [Complex.ofReal_pow, Complex.ofReal_inv] using hw

end Laguerre
