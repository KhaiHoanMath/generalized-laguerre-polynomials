import Laguerre.RootBoundaryOrder
import Laguerre.RootBoundaryLabels
import Laguerre.RootModulusContinuation
import Mathlib.Data.Finset.Sort

/-!
# A globally labelled family of actual roots and logarithms

Sort the roots at parameter one by their arguments in `(0,2π)`, then
continue each root and its specified logarithm over the slit plane. The
continued roots exhaust every regular fiber. Their argument order and
normalization persist on the positive parameter axis.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set
open scoped Classical Topology

/-- The logarithm with its cut on the positive real axis and imaginary
part between zero and `2π`. -/
def positiveCutLog (z : ℂ) : ℂ := Complex.log (-z)+(Real.pi:ℂ)*Complex.I

theorem exp_positiveCutLog {z : ℂ} (hz : z≠0) :
    Complex.exp (positiveCutLog z)=z := by
  rw [positiveCutLog,Complex.exp_add,Complex.exp_log (neg_ne_zero.mpr hz),
    Complex.exp_pi_mul_I]
  ring

theorem positiveCutLog_im_mem {z : ℂ} (hz : -z∈Complex.slitPlane) :
    (positiveCutLog z).im∈Ioo (0:ℝ) (2*Real.pi) := by
  have hlo := Complex.neg_pi_lt_arg (-z)
  have hhi := lt_of_le_of_ne (Complex.arg_le_pi (-z)) (Complex.slitPlane_arg_ne_pi hz)
  simp only [positiveCutLog,Complex.add_im,Complex.log_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
  exact ⟨by linarith,by linarith⟩

theorem exp_inj_of_im_mem_Ioo_zero_two_pi {L M : ℂ}
    (hL : L.im∈Ioo (0:ℝ) (2*Real.pi))
    (hM : M.im∈Ioo (0:ℝ) (2*Real.pi)) (he : Complex.exp L=Complex.exp M) : L=M := by
  have hshift (z : ℂ) : (z-(Real.pi:ℂ)*I).im=z.im-Real.pi := by simp
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x:=L-(Real.pi:ℂ)*I) (y:=M-(Real.pi:ℂ)*I)
    (by rw [hshift]; linarith [hL.1]) (by rw [hshift]; linarith [hL.2])
    (by rw [hshift]; linarith [hM.1]) (by rw [hshift]; linarith [hM.2])
    (by rw [Complex.exp_sub,Complex.exp_sub,he])
  exact sub_left_inj.mp h

theorem positiveCutLog_conjugate_im {z : ℂ} (hz : -z∈Complex.slitPlane) :
    (positiveCutLog (starRingEnd ℂ z)).im=2*Real.pi-(positiveCutLog z).im := by
  unfold positiveCutLog
  rw [←map_neg,Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hz)]
  simp only [Complex.add_im,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
  ring

theorem root_neg_mem_slitPlane {n : ℕ} {s : ℝ} (hs : 0<s) {z : ℂ}
    (hz : (H n (s:ℂ)).IsRoot z) : -z∈Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases him : z.im=0
  · left
    have hre : z.re<0 := by
      by_contra! hnonneg
      have he : z=(z.re:ℂ) := Complex.ext rfl him
      have hmap := Polynomial.eval_map_apply (p:=H n s) Complex.ofRealHom z.re
      rw [map_H] at hmap
      change (H n (s:ℂ)).eval (z.re:ℂ)=Complex.ofReal ((H n s).eval z.re) at hmap
      exact (Complex.ofReal_ne_zero.mpr (eval_H_pos_of_nonneg n hs hnonneg).ne')
        (hmap.symm.trans (he ▸ hz.eq_zero))
    simpa using neg_pos.mpr hre
  · right
    simpa using him

/-- A finite set can be enumerated in the order of any injective real
label, with its cardinality specified independently. -/
theorem exists_ordered_finite_enumeration {α : Type*} [Fintype α]
    {n : ℕ} (hn : Fintype.card α=n) {a : α → ℝ} (ha : Function.Injective a) :
    ∃ e : Fin n ≃ α, StrictMono (fun i => a (e i)) := by
  let : LinearOrder α := LinearOrder.lift' a ha
  let e := Fintype.orderIsoFinOfCardEq α hn
  exact ⟨e.toEquiv,e.strictMono⟩

/-- A common global enumeration of the roots with carried logarithms.
The ordering is fixed once, at the positive parameter one. -/
structure OrderedRootLogFamily (n : ℕ) where
  root : Fin n → ℂ → ℂ
  log : Fin n → ℂ → ℂ
  root_analytic : ∀ i, AnalyticOnNhd ℂ (root i) Complex.slitPlane
  log_analytic : ∀ i, AnalyticOnNhd ℂ (log i) Complex.slitPlane
  isRoot : ∀ i, ∀ s∈Complex.slitPlane, (H n s).IsRoot (root i s)
  exp_log : ∀ i, ∀ s∈Complex.slitPlane, Complex.exp (log i s)=root i s
  fiber_injective : ∀ s∈Complex.slitPlane, Function.Injective (fun i => root i s)
  fiber_surjective : ∀ s∈Complex.slitPlane, ∀ z : ℂ, (H n s).IsRoot z →
    ∃ i, root i s=z
  initial_range : ∀ i, (log i 1).im∈Ioo (0:ℝ) (2*Real.pi)
  initial_order : StrictMono (fun i => (log i 1).im)

/-- The ordered global root/log family exists in every degree at least two.
Its fiber-exhaustion property is proved by distinctness and degree. -/
theorem exists_orderedRootLogFamily {n : ℕ} (hn : 2≤n) :
    Nonempty (OrderedRootLogFamily n) := by
  let R := (H n (1:ℂ)).rootSet ℂ
  let a : R → ℝ := fun z => (positiveCutLog z.val).im
  have hr (z : R) : (H n (1:ℂ)).IsRoot z.val := by
    simpa [Polynomial.IsRoot.def] using
      Polynomial.aeval_eq_zero_of_mem_rootSet z.property
  have hz0 (z : R) : z.val≠0 := by
    exact neg_ne_zero.mp (Complex.slitPlane_ne_zero (root_neg_mem_slitPlane (by norm_num) (hr z)))
  have ha : Function.Injective a := by
    intro z w he
    apply Subtype.ext
    by_contra hne
    have hzexp := exp_positiveCutLog (hz0 z)
    have hwexp := exp_positiveCutLog (hz0 w)
    apply root_logs_im_ne hn (s:=1)
      (by simpa only [Complex.ofReal_one,hzexp] using hr z)
      (by simpa only [Complex.ofReal_one,hwexp] using hr w) ?_ ?_ he
    · rw [hzexp]
      intro hpos
      have hslit := root_neg_mem_slitPlane (by norm_num) (hr z)
      rcases Complex.mem_slitPlane_iff.mp hslit with h | h
      · simp only [Complex.neg_re] at h
        linarith [hpos.2]
      · exact h (by simpa using hpos.1)
    · simpa only [hzexp,hwexp] using hne
  have hcard : Fintype.card R=n := by
    rw [Polynomial.card_rootSet_eq_natDegree
      (separable_H_of_regular_parameter (isRegularRootParameter_of_mem_slitPlane n
        Complex.one_mem_slitPlane)) (IsAlgClosed.splits _),natDegree_H]
  obtain ⟨e,he⟩ := exists_ordered_finite_enumeration hcard ha
  choose F L hF hL hFbase hLbase hdata using
    (fun i : Fin n => exists_analytic_root_log_on_slitPlane (by omega : 0<n)
      (s₀:=1) (by norm_num) (hr (e i)) (exp_positiveCutLog (hz0 (e i))))
  simp only [Complex.ofReal_one] at hFbase hLbase
  have hroot (i : Fin n) (s : ℂ) (hs : s∈Complex.slitPlane) := (hdata i s hs).1
  have hinj (s : ℂ) (hs : s∈Complex.slitPlane) : Function.Injective (fun i => F i s) := by
    intro i j hij
    have heq := global_root_branch_unique (by omega : 0<n) Complex.isOpen_slitPlane
      isSimplyConnected_slitPlane (fun t ht => isRegularRootParameter_of_mem_slitPlane n ht)
      (hF i).continuousOn (hF j).continuousOn (hroot i) (hroot j) hs hij
    have h₁ := heq Complex.one_mem_slitPlane
    rw [hFbase i,hFbase j] at h₁
    exact e.injective (Subtype.ext h₁)
  refine ⟨{
    root := F
    log := L
    root_analytic := hF
    log_analytic := hL
    isRoot := hroot
    exp_log := fun i s hs => (hdata i s hs).2.2
    fiber_injective := hinj
    fiber_surjective := ?_
    initial_range := ?_
    initial_order := ?_ }⟩
  · intro s hs z hz
    let W : Fin n → (H n s).rootSet ℂ := fun i =>
      ⟨F i s,(monic_H n s).mem_rootSet.mpr (by simpa using (hroot i s hs).eq_zero)⟩
    have hWi : Function.Injective W := fun i j h => hinj s hs (congrArg Subtype.val h)
    have hWcard : Fintype.card ((H n s).rootSet ℂ)=n := by
      rw [Polynomial.card_rootSet_eq_natDegree
        (separable_H_of_regular_parameter (isRegularRootParameter_of_mem_slitPlane n hs))
        (IsAlgClosed.splits _),natDegree_H]
    have hWs : Function.Surjective W :=
      ((Fintype.bijective_iff_injective_and_card W).mpr
        ⟨hWi,by rw [Fintype.card_fin,hWcard]⟩).2
    obtain ⟨i,hi⟩ := hWs ⟨z,(monic_H n s).mem_rootSet.mpr (by simpa using hz.eq_zero)⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · intro i
    rw [hLbase i]
    exact positiveCutLog_im_mem (root_neg_mem_slitPlane (by norm_num) (hr (e i)))
  · simpa only [hLbase,a] using he

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

theorem root_ne_zero (i : Fin n) {s : ℂ} (hs : s∈Complex.slitPlane) : B.root i s≠0 := by
  rw [←B.exp_log i s hs]
  exact Complex.exp_ne_zero _

/-- Every carried argument retains its normalization on the entire
positive parameter axis. -/
theorem positive_range (hn : 0<n) (i : Fin n) {s : ℝ} (hs : 0<s) :
    (B.log i s).im∈Ioo (0:ℝ) (2*Real.pi) := by
  have : PreconnectedSpace (Ioi (0:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  let p : Ioi (0:ℝ) → ℝ := fun s => s.val
  have hp : Continuous p := continuous_subtype_val
  have hmem (s : Ioi (0:ℝ)) : (p s:ℂ)∈Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr s.property
  have hcast : Continuous (fun s : Ioi (0:ℝ) => (p s:ℂ)) := Complex.continuous_ofReal.comp hp
  apply real_root_log_im_mem_Ioo hn hp
    (fun t => isRegularRootParameter_of_mem_slitPlane n (hmem t))
    ((B.root_analytic i).continuousOn.comp_continuous hcast hmem)
    ((B.log_analytic i).continuousOn.comp_continuous hcast hmem)
    (fun t => B.isRoot i _ (hmem t)) (fun t => B.exp_log i _ (hmem t))
    (⟨1,by norm_num⟩:Ioi (0:ℝ)) ?_ (B.initial_range i) ⟨s,hs⟩
  intro hpos
  simp only [p] at hpos
  have hslit := root_neg_mem_slitPlane (by norm_num) (B.isRoot i 1 Complex.one_mem_slitPlane)
  rcases Complex.mem_slitPlane_iff.mp hslit with h | h
  · simp only [Complex.neg_re] at h
    change (B.root i 1).im=0 ∧ 0<(B.root i 1).re at hpos
    linarith [hpos.2]
  · exact h (by simpa using hpos.1)

/-- The initial argument order remains strict on every positive fiber. -/
theorem positive_order (hn : 2≤n) {s : ℝ} (hs : 0<s) :
    StrictMono (fun i => (B.log i s).im) := by
  have : PreconnectedSpace (Ioi (0:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  let p : Ioi (0:ℝ) → ℝ := fun s => s.val
  have hp : Continuous p := continuous_subtype_val
  have hmem (s : Ioi (0:ℝ)) : (p s:ℂ)∈Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr s.property
  have hcast : Continuous (fun s : Ioi (0:ℝ) => (p s:ℂ)) := Complex.continuous_ofReal.comp hp
  intro i j hij
  apply real_root_log_im_order hn hp
    (fun t => isRegularRootParameter_of_mem_slitPlane n (hmem t))
    ((B.root_analytic i).continuousOn.comp_continuous hcast hmem)
    ((B.root_analytic j).continuousOn.comp_continuous hcast hmem)
    ((B.log_analytic i).continuousOn.comp_continuous hcast hmem)
    ((B.log_analytic j).continuousOn.comp_continuous hcast hmem)
    (fun t => B.isRoot i _ (hmem t)) (fun t => B.isRoot j _ (hmem t))
    (fun t => B.exp_log i _ (hmem t)) (fun t => B.exp_log j _ (hmem t))
    (⟨1,by norm_num⟩:Ioi (0:ℝ)) ?_ ?_ (B.initial_order hij) ⟨s,hs⟩
  · intro hpos
    simp only [p] at hpos
    have hslit := root_neg_mem_slitPlane (by norm_num) (B.isRoot i 1 Complex.one_mem_slitPlane)
    rcases Complex.mem_slitPlane_iff.mp hslit with h | h
    · simp only [Complex.neg_re] at h
      change (B.root i 1).im=0 ∧ 0<(B.root i 1).re at hpos
      linarith [hpos.2]
    · exact h (by simpa using hpos.1)
  · intro he
    exact (ne_of_lt hij) (B.fiber_injective 1 Complex.one_mem_slitPlane he)

/-- On the positive axis the carried logarithm equals the positive-cut
normalization of the actual root. -/
theorem positive_log_eq (hn : 0<n) (i : Fin n) {s : ℝ} (hs : 0<s) :
    B.log i s=positiveCutLog (B.root i s) := by
  have hslit := Complex.ofReal_mem_slitPlane.mpr hs
  apply exp_inj_of_im_mem_Ioo_zero_two_pi (B.positive_range hn i hs)
    (positiveCutLog_im_mem (root_neg_mem_slitPlane hs (B.isRoot i _ hslit)))
  rw [B.exp_log i _ hslit,exp_positiveCutLog (B.root_ne_zero i hslit)]

/-- Conjugation pairs opposite labels on every positive fiber. -/
theorem positive_angle_pairing (hn : 2≤n) {s : ℝ} (hs : 0<s) :
    ∀ i, (B.log i s).im+(B.log (Fin.rev i) s).im=2*Real.pi := by
  apply ordered_angles_reflect (B.positive_order hn hs)
  intro i
  have hslit := Complex.ofReal_mem_slitPlane.mpr hs
  obtain ⟨j,hj⟩ := B.fiber_surjective s hslit (starRingEnd ℂ (B.root i s))
    (conjugate_root_of_real_parameter (B.isRoot i _ hslit))
  refine ⟨j,?_⟩
  rw [B.positive_log_eq (by omega) j hs,B.positive_log_eq (by omega) i hs,hj]
  exact positiveCutLog_conjugate_im (root_neg_mem_slitPlane hs (B.isRoot i _ hslit))

theorem positive_conjugate (hn : 2≤n) (i : Fin n) {s : ℝ} (hs : 0<s) :
    B.root (Fin.rev i) s=starRingEnd ℂ (B.root i s) := by
  have hslit := Complex.ofReal_mem_slitPlane.mpr hs
  obtain ⟨j,hj⟩ := B.fiber_surjective s hslit (starRingEnd ℂ (B.root i s))
    (conjugate_root_of_real_parameter (B.isRoot i _ hslit))
  have hang : (B.log j s).im=2*Real.pi-(B.log i s).im := by
    rw [B.positive_log_eq (by omega) j hs,B.positive_log_eq (by omega) i hs,hj]
    exact positiveCutLog_conjugate_im (root_neg_mem_slitPlane hs (B.isRoot i _ hslit))
  have hp := B.positive_angle_pairing hn hs i
  have he : j=Fin.rev i := (B.positive_order hn hs).injective (by linarith)
  simpa only [he] using hj

/-- The root modulus specified by the carried logarithms, with its sign
fixed on the positive axis. It also treats the middle real-root label. -/
def modulus (i : Fin n) (s : ℂ) : ℂ :=
  Complex.exp ((B.log i s+B.log (Fin.rev i) s-(2*Real.pi:ℝ)*I)/2)

theorem modulus_analytic (i : Fin n) : AnalyticOnNhd ℂ (B.modulus i) Complex.slitPlane :=
  (((B.log_analytic i).add (B.log_analytic (Fin.rev i))).sub analyticOnNhd_const).div_const.cexp

theorem modulus_ne_zero (i : Fin n) (s : ℂ) : B.modulus i s≠0 := Complex.exp_ne_zero _

theorem modulus_square (i : Fin n) {s : ℂ} (hs : s∈Complex.slitPlane) :
    (B.modulus i s)^2=B.root i s*B.root (Fin.rev i) s := by
  rw [modulus,←Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  have he : (2:ℂ)*((B.log i s+B.log (Fin.rev i) s-(2*Real.pi:ℝ)*I)/2)=
      B.log i s+B.log (Fin.rev i) s-(2*Real.pi:ℝ)*I := by ring
  rw [he,Complex.exp_sub,Complex.exp_add,B.exp_log i s hs,B.exp_log (Fin.rev i) s hs]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,div_one]

/-- The explicitly normalized logarithmic formula is the actual root
norm at every positive parameter. -/
theorem modulus_positive_axis (hn : 2≤n) (i : Fin n) {s : ℝ} (hs : 0<s) :
    B.modulus i s=(‖B.root i s‖:ℂ) := by
  have hslit := Complex.ofReal_mem_slitPlane.mpr hs
  have hre (j : Fin n) : (B.log j s).re=Real.log ‖B.root j s‖ := by
    rw [←B.exp_log j _ hslit,Complex.norm_exp,Real.log_exp]
  have hconj := B.positive_conjugate hn i hs
  have hnorm : ‖B.root (Fin.rev i) s‖=‖B.root i s‖ := by rw [hconj]; simp
  have hpair := B.positive_angle_pairing hn hs i
  have he : (B.log i s+B.log (Fin.rev i) s-(2*Real.pi:ℝ)*I)/2=
      (Real.log ‖B.root i s‖:ℂ) := by
    apply Complex.ext
    · simp only [Complex.div_ofNat_re,Complex.sub_re,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
        zero_mul,sub_zero,hre,hnorm]
      ring
    · simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
        Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,
        mul_zero,add_zero]
      linarith
  rw [modulus,he,←Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (B.root_ne_zero i hslit))]

end OrderedRootLogFamily
end Laguerre
