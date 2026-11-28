import Laguerre.RootBoundaryLabels
import Mathlib.Tactic.Ring

/-!
# Strict signs from complementary boundary angles

Complementary original labels have angle sum strictly between `2π` and
`4π` precisely while at least one label remains active. This gives the
strict imaginary-part sign of the normalized paired modulus.
-/

namespace Laguerre
open Complex Set

namespace BoundaryAngleLabels
variable {n N : ℕ} {θ : Fin n → ℝ} (h : BoundaryAngleLabels n N θ)
include h

/-- Once at least one label has escaped, every originally complementary
angle sum lies strictly above `2π`. -/
theorem complementary_sum_gt_two_pi (hNn : N<n) {i j : Fin n}
    (hij : i.val+j.val+1=n) :
    2*Real.pi<θ i+θ j := by
  by_cases hi : i.val<N
  · by_cases hj : j.val<N
    · let i' : Fin N := ⟨i.val,hi⟩
      let j' : Fin N := ⟨j.val,hj⟩
      have hr : Fin.rev i'<j' := by
        change N-(i.val+1)<j.val
        omega
      have hm := h.active_order hr
      have hp := h.active_pairing i'
      change θ i+θ ((Fin.rev i').castLE h.remaining_le)=2*Real.pi at hp
      change θ ((Fin.rev i').castLE h.remaining_le)<θ j at hm
      linarith
    · rw [h.escaped_angle j (le_of_not_gt hj)]
      linarith [h.angle_pos i]
  · rw [h.escaped_angle i (le_of_not_gt hi)]
    linarith [h.angle_pos j]

/-- A pair has sum below `4π` whenever its smaller label is still active. -/
theorem sum_lt_four_pi {i j : Fin n} (hactive : min i.val j.val<N) :
    θ i+θ j<4*Real.pi := by
  rcases min_lt_iff.mp hactive with hi | hj
  · have hi' := (h.active_range ⟨i.val,hi⟩).2
    change θ i<2*Real.pi at hi'
    linarith [h.angle_le_two_pi j]
  · have hj' := (h.active_range ⟨j.val,hj⟩).2
    change θ j<2*Real.pi at hj'
    linarith [h.angle_le_two_pi i]

/-- The strict interval for the carried argument sum of a pair with at
least one active label. -/
theorem complementary_sum_strict (hNn : N<n) {i j : Fin n}
    (hij : i.val+j.val+1=n) (hactive : min i.val j.val<N) :
    2*Real.pi<θ i+θ j ∧ θ i+θ j<4*Real.pi :=
  ⟨h.complementary_sum_gt_two_pi hNn hij,h.sum_lt_four_pi hactive⟩

/-- When both labels have escaped, the carried argument sum is `4π`. -/
theorem complementary_sum_eq_four_pi {i j : Fin n}
    (hescaped : N≤min i.val j.val) : θ i+θ j=4*Real.pi := by
  rw [h.escaped_angle i (hescaped.trans (min_le_left _ _)),
    h.escaped_angle j (hescaped.trans (min_le_right _ _))]
  ring

end BoundaryAngleLabels

/-- Strict angle bounds imply strict positivity for the normalized
paired modulus. -/
theorem paired_modulus_im_pos {L M : ℂ}
    (hlo : 2*Real.pi<L.im+M.im) (hhi : L.im+M.im<4*Real.pi) :
    0<(Complex.exp ((L+M-(2*Real.pi:ℝ)*Complex.I)/2)).im := by
  rw [Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
    linarith
  · simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
    linarith

/-- At angle sum `4π` the normalized paired modulus has zero imaginary part. -/
theorem paired_modulus_im_eq_zero_of_sum_eq_four_pi {L M : ℂ}
    (hsum : L.im+M.im=4*Real.pi) :
    (Complex.exp ((L+M-(2*Real.pi:ℝ)*Complex.I)/2)).im=0 := by
  have him : ((L+M-(2*Real.pi:ℝ)*Complex.I)/2).im=Real.pi := by
    simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
    linarith
  rw [Complex.exp_im,him,Real.sin_pi,mul_zero]

theorem BoundaryAngleLabels.paired_modulus_im_pos {n N : ℕ} {L : Fin n → ℂ}
    (h : BoundaryAngleLabels n N (fun i => (L i).im)) (hNn : N<n)
    {i j : Fin n} (hij : i.val+j.val+1=n) (hactive : min i.val j.val<N) :
    0<(Complex.exp ((L i+L j-(2*Real.pi:ℝ)*Complex.I)/2)).im := by
  have hs := h.complementary_sum_strict hNn hij hactive
  exact Laguerre.paired_modulus_im_pos hs.1 hs.2

theorem BoundaryAngleLabels.paired_modulus_im_eq_zero {n N : ℕ} {L : Fin n → ℂ}
    (h : BoundaryAngleLabels n N (fun i => (L i).im))
    {i j : Fin n} (hescaped : N≤min i.val j.val) :
    (Complex.exp ((L i+L j-(2*Real.pi:ℝ)*Complex.I)/2)).im=0 :=
  Laguerre.paired_modulus_im_eq_zero_of_sum_eq_four_pi
    (h.complementary_sum_eq_four_pi hescaped)

/-- Strict positivity detects exactly those complementary pairs whose
smaller original label is still active. -/
theorem BoundaryAngleLabels.paired_modulus_im_pos_iff {n N : ℕ} {L : Fin n → ℂ}
    (h : BoundaryAngleLabels n N (fun i => (L i).im)) (hNn : N<n)
    {i j : Fin n} (hij : i.val+j.val+1=n) :
    0<(Complex.exp ((L i+L j-(2*Real.pi:ℝ)*Complex.I)/2)).im ↔
      min i.val j.val<N := by
  constructor
  · intro hpos
    by_contra hnot
    rw [h.paired_modulus_im_eq_zero (le_of_not_gt hnot)] at hpos
    exact lt_irrefl _ hpos
  · exact h.paired_modulus_im_pos hNn hij

end Laguerre
