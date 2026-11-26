import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordered boundary labels and the sign of the modulus

This file isolates the finite order argument in the modulus-continuation
proof. A conjugation-symmetric ordered family pairs opposite labels. When
the largest labels have escaped to argument `2π`, the sum of two originally
complementary arguments lies in `[2π,4π]`, giving the required sign of their
normalized square root. The hypotheses concern the actual carried angles;
their construction across singular fibers is a separate analytic step.
-/

namespace Laguerre
open Complex Set

/-- Reflection symmetry of the values of a strictly ordered finite family
forces pairing of opposite indices. -/
theorem ordered_angles_reflect {N : ℕ} {θ : Fin N → ℝ} {C : ℝ}
    (hθ : StrictMono θ) (hreflect : ∀ i, ∃ j, θ j=C-θ i) :
    ∀ i, θ i+θ (Fin.rev i)=C := by
  classical
  choose c hc using hreflect
  have hanti : StrictAnti c := by
    intro i j hij
    apply hθ.lt_iff_lt.mp
    rw [hc j,hc i]
    linarith [hθ hij]
  have hmono : StrictMono (fun i => c (Fin.rev i)) := hanti.comp Fin.rev_strictAnti
  have hid := hmono.eq_id
  intro i
  have he : c i=Fin.rev i := by
    simpa only [Fin.rev_rev,Function.comp_apply,id_eq] using congrFun hid (Fin.rev i)
  have hi := hc i
  rw [he] at hi
  linarith

/-- The ordered-angle information on a negative real regular interval.
The first `N` roots avoid the positive ray and the remaining roots have
carried argument `2π`. -/
structure BoundaryAngleLabels (n N : ℕ) (θ : Fin n → ℝ) : Prop where
  remaining_le : N≤n
  active_range : ∀ i : Fin N, θ (i.castLE remaining_le) ∈ Ioo 0 (2*Real.pi)
  active_order : StrictMono (fun i : Fin N => θ (i.castLE remaining_le))
  active_pairing : ∀ i : Fin N,
    θ (i.castLE remaining_le)+θ ((Fin.rev i).castLE remaining_le)=2*Real.pi
  escaped_angle : ∀ i : Fin n, N ≤ i.val → θ i=2*Real.pi

namespace BoundaryAngleLabels
variable {n N : ℕ} {θ : Fin n → ℝ} (h : BoundaryAngleLabels n N θ)
include h

theorem angle_pos (i : Fin n) : 0<θ i := by
  by_cases hi : i.val<N
  · exact (h.active_range ⟨i.val,hi⟩).1
  · rw [h.escaped_angle i (le_of_not_gt hi)]
    positivity

theorem angle_le_two_pi (i : Fin n) : θ i≤2*Real.pi := by
  by_cases hi : i.val<N
  · exact (h.active_range ⟨i.val,hi⟩).2.le
  · rw [h.escaped_angle i (le_of_not_gt hi)]

theorem monotone : Monotone θ := by
  intro i j hij
  by_cases hj : j.val<N
  · have hi : i.val<N := lt_of_le_of_lt hij hj
    exact h.active_order.monotone (show (⟨i.val,hi⟩:Fin N)≤⟨j.val,hj⟩ from hij)
  · rw [h.escaped_angle j (le_of_not_gt hj)]
    exact h.angle_le_two_pi i

/-- Original conjugate labels remain on the correct side of the argument
sum `2π`, even after some labels have become positive real roots. -/
theorem complementary_sum {i j : Fin n} (hij : i.val+j.val+1=n) :
    2*Real.pi≤θ i+θ j ∧ θ i+θ j≤4*Real.pi := by
  constructor
  · by_cases hi : i.val<N
    · let i' : Fin N := ⟨i.val,hi⟩
      have hr : ((Fin.rev i').castLE h.remaining_le).val≤j.val := by
        simp only [Fin.val_castLE,Fin.val_rev,i']
        have := h.remaining_le
        omega
      have hm := h.monotone hr
      have hp := h.active_pairing i'
      change θ i+θ ((Fin.rev i').castLE h.remaining_le)=2*Real.pi at hp
      linarith
    · rw [h.escaped_angle i (le_of_not_gt hi)]
      linarith [h.angle_pos j]
  · linarith [h.angle_le_two_pi i,h.angle_le_two_pi j]

/-- In odd degree, the originally real root has a carried angle between
`π` and `2π`. -/
theorem middle_angle {i : Fin n} (hi : 2*i.val+1=n) :
    Real.pi≤θ i ∧ θ i≤2*Real.pi := by
  have hs := h.complementary_sum (i:=i) (j:=i) (by omega)
  exact ⟨by linarith [hs.1],h.angle_le_two_pi i⟩

end BoundaryAngleLabels

/-- The branch-normalized square root has nonnegative imaginary part
whenever the carried argument sum lies between `2π` and `4π`. -/
theorem paired_modulus_im_nonneg {L M : ℂ}
    (hlo : 2*Real.pi≤L.im+M.im) (hhi : L.im+M.im≤4*Real.pi) :
    0≤(Complex.exp ((L+M-(2*Real.pi:ℝ)*Complex.I)/2)).im := by
  rw [Complex.exp_im]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
    linarith
  · simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
    linarith

/-- The ordered-label data suffice for the boundary sign of an originally
conjugate pair, including pairs for which one or both roots have escaped. -/
theorem BoundaryAngleLabels.paired_modulus_im_nonneg {n N : ℕ} {L : Fin n → ℂ}
    (h : BoundaryAngleLabels n N (fun i => (L i).im)) {i j : Fin n}
    (hij : i.val+j.val+1=n) :
    0≤(Complex.exp ((L i+L j-(2*Real.pi:ℝ)*Complex.I)/2)).im := by
  have hs := h.complementary_sum hij
  exact Laguerre.paired_modulus_im_nonneg hs.1 hs.2

/-- The single real-root normalization has the same boundary sign. -/
theorem real_modulus_im_nonneg {L : ℂ}
    (hlo : Real.pi≤L.im) (hhi : L.im≤2*Real.pi) : 0≤(-Complex.exp L).im := by
  rw [Complex.neg_im,Complex.exp_im]
  have hs : Real.sin L.im≤0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0≤L.im-Real.pi by linarith) (show L.im-Real.pi≤Real.pi by linarith)
    rw [Real.sin_sub_pi] at h
    exact neg_nonneg.mp h
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs)

end Laguerre
