import Laguerre.RootBoundaryMonotone
import Laguerre.RootBoundarySign
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ordered boundary labels and the actual modulus sign

The active angles of the actual global family form an initial segment
because the carried label order is monotone. Ray separation makes their
order strict, and conjugation of the real fiber pairs opposite active
labels. These proved facts instantiate the finite label argument and
supply the required nonnegative imaginary part of every family modulus
on every regular interval between the singular fibers.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology Classical

/-- A monotone finite family bounded above has an initial segment of
values strictly below its upper endpoint. -/
theorem exists_initial_segment_of_monotone {n : ℕ} {θ : Fin n → ℝ} {C : ℝ}
    (hmono : Monotone θ) :
    ∃ N : ℕ, N≤n ∧ ∀ i : Fin n, i.val<N ↔ θ i<C := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i => θ i<C)
  refine ⟨A.card,?_,?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
  · intro i
    constructor
    · intro hi
      by_contra hge
      have hsub : A⊆Finset.Iio i := by
        intro j hj
        have hjlt : θ j<C := (Finset.mem_filter.mp hj).2
        apply Finset.mem_Iio.mpr
        by_contra hji
        have hle := hmono (le_of_not_gt hji)
        exact (not_lt_of_ge (le_trans (le_of_not_gt hge) hle)) hjlt
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      omega
    · intro hi
      have hsub : Finset.Iic i⊆A := by
        intro j hj
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,lt_of_le_of_lt (hmono (Finset.mem_Iic.mp hj)) hi⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      omega

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

/-- The actual carried angles satisfy all finite ordered-label
conditions on every intervening regular negative interval. -/
theorem exists_boundary_angle_labels (hn : 2≤n) {m : ℕ} (hm : m≤n)
    {t : ℝ} (ht : t∈Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    ∃ N : ℕ, BoundaryAngleLabels n N (fun i => B.boundaryAngle i t) := by
  have hn0 : 0<n := by omega
  have hreg := regular_parameter_of_mem_rootRegularStrip n m (s:=(t:ℂ)) ht
  have hmono := B.boundary_monotone hn hm ht
  obtain ⟨N,hN,hcut⟩ := exists_initial_segment_of_monotone hmono (C:=2*Real.pi)
  have hactive (i : Fin N) : B.boundaryAngle (i.castLE hN) t∈Ioo (0:ℝ) (2*Real.pi) :=
    ⟨(B.boundary_angle_mem hn0 _ hm ht).1,(hcut _).mp i.isLt⟩
  have horder : StrictMono (fun i : Fin N => B.boundaryAngle (i.castLE hN) t) := by
    intro i j hij
    exact lt_of_le_of_ne (hmono (show i.castLE hN≤j.castLE hN from hij.le))
      (B.boundary_angles_ne hn (by intro he; exact (ne_of_lt hij) (Fin.castLE_injective _ he)) hreg (hactive i))
  have hreflect : ∀ i : Fin N, ∃ j : Fin N,
      B.boundaryAngle (j.castLE hN) t=2*Real.pi-B.boundaryAngle (i.castLE hN) t := by
    intro i
    let ii := i.castLE hN
    have hi : B.boundaryAngle ii t∈Ioo (0:ℝ) (2*Real.pi) := hactive i
    have hiroot := B.boundary_isRoot hn0 ii t
    obtain ⟨j,hj⟩ := B.boundary_fiber_surjective hn0 hreg
      (conjugate_root_of_real_parameter hiroot)
    have hioff : ¬((upperRootExtension (B.root ii) t).im=0 ∧
        0<(upperRootExtension (B.root ii) t).re) := by
      rw [←B.boundary_exp_log hn0 ii hreg]
      exact exp_not_positive_of_im_mem_Ioo hi
    have hjne : B.boundaryAngle j t≠2*Real.pi := by
      intro hang
      have hp := (B.boundary_angle_eq_two_pi_iff_positive hn0 j hm ht).mp hang
      rw [hj] at hp
      simp only [Complex.conj_im,Complex.conj_re] at hp
      exact hioff ⟨neg_eq_zero.mp hp.1,hp.2⟩
    have hjband : B.boundaryAngle j t∈Ioo (0:ℝ) (2*Real.pi) :=
      ⟨(B.boundary_angle_mem hn0 j hm ht).1,lt_of_le_of_ne (B.boundary_angle_mem hn0 j hm ht).2 hjne⟩
    have hjN : j.val<N := (hcut j).mpr hjband.2
    refine ⟨⟨j.val,hjN⟩,?_⟩
    have hshift : (starRingEnd ℂ (upperRootExtension (B.log ii) t)+(2*Real.pi:ℝ)*Complex.I).im=
        2*Real.pi-B.boundaryAngle ii t := by simp [boundaryAngle]; ring
    have hshiftband : (starRingEnd ℂ (upperRootExtension (B.log ii) t)+(2*Real.pi:ℝ)*Complex.I).im∈
        Ioo (0:ℝ) (2*Real.pi) := by rw [hshift]; constructor <;> linarith [hi.1,hi.2]
    have heq : upperRootExtension (B.log j) t=
        starRingEnd ℂ (upperRootExtension (B.log ii) t)+(2*Real.pi:ℝ)*Complex.I := by
      apply exp_inj_of_im_mem_Ioo_zero_two_pi hjband hshiftband
      rw [B.boundary_exp_log hn0 j hreg,Complex.exp_add,Complex.exp_conj,
        B.boundary_exp_log hn0 ii hreg]
      simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]
      exact hj
    have hiangle := congrArg Complex.im heq
    rw [hshift] at hiangle
    exact hiangle
  refine ⟨N,⟨hN,hactive,horder,ordered_angles_reflect horder hreflect,?_⟩⟩
  intro i hi
  have hnot : ¬B.boundaryAngle i t<2*Real.pi := by
    intro hlt
    exact (not_lt_of_ge hi) ((hcut i).mpr hlt)
  exact le_antisymm (B.boundary_angle_mem hn0 i hm ht).2 (le_of_not_gt hnot)

/-- The actual normalized root modulus has nonnegative imaginary part
on every regular interval between the singular fibers. -/
theorem modulus_boundary_im_nonneg_on_interval (hn : 2≤n) (i : Fin n)
    {m : ℕ} (hm : m≤n) {t : ℝ} (ht : t∈Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    0≤(upperRootExtension (B.modulus i) t).im := by
  obtain ⟨N,hlabels⟩ := B.exists_boundary_angle_labels hn hm ht
  rw [B.boundary_modulus_eq (by omega) i (regular_parameter_of_mem_rootRegularStrip n m ht)]
  exact hlabels.paired_modulus_im_nonneg (i:=i) (j:=Fin.rev i) (by
    simp only [Fin.val_rev]
    omega)

end OrderedRootLogFamily
end Laguerre
