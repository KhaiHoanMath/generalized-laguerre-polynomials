import Laguerre.HalfPlaneCompactification
import Laguerre.DiskSchwarzRepresentation

/-!
# Schwarz reconstruction in the upper half-plane

The disk formula is transported through the Cayley map, including the
filled boundary value at infinity. The elementary kernel identity
isolates the Stieltjes kernel on the negative real boundary. All
analytic representation hypotheses are proved from `DiffContOnCl` and
the finite infinity limit.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter Metric Real
open scoped Topology

/-- The inverse Cayley coordinate on the upper half-plane. -/
def diskCayley (w : ℂ) : ℂ := (w-I)/(w+I)

theorem diskCayley_ne_one {w : ℂ} (hw : w+I≠0) : diskCayley w≠1 := by
  intro h
  have he : w-I=w+I := (div_eq_one_iff_eq hw).mp h
  have hh := congrArg Complex.im he
  simp only [sub_im,add_im,I_im] at hh
  linarith

theorem upperCayley_diskCayley {w : ℂ} (hw : w+I≠0) :
    upperCayley (diskCayley w)=w := by
  have hne : 1-diskCayley w≠0 := sub_ne_zero.mpr (Ne.symm (diskCayley_ne_one hw))
  apply (div_eq_iff hne).mpr
  dsimp [diskCayley]
  field_simp
  ring_nf

theorem diskCayley_upperCayley {ζ : ℂ} (hζ : ζ≠1) :
    diskCayley (upperCayley ζ)=ζ := by
  have hden : 1-ζ≠0 := sub_ne_zero.mpr hζ.symm
  have hne : upperCayley ζ+I≠0 := by
    intro he
    have he' := (eq_neg_iff_add_eq_zero.mpr he)
    dsimp [upperCayley] at he'
    have hx := (div_eq_iff hden).mp he'
    have hi : (2 : ℂ)*I=0 := by linear_combination hx
    norm_num at hi
  apply (div_eq_iff hne).mpr
  dsimp [upperCayley]
  field_simp
  ring

theorem diskCayley_mem_ball {w : ℂ} (hw : 0<w.im) : diskCayley w∈ball (0 : ℂ) 1 := by
  have hden : w+I≠0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [add_im,I_im,zero_im] at hi
    linarith
  rw [mem_ball,dist_zero_right,diskCayley,norm_div]
  apply (div_lt_one (norm_pos_iff.mpr hden)).mpr
  have hn : ‖w-I‖^2<‖w+I‖^2 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,sub_re,sub_im,add_re,add_im,I_re,I_im,
      sub_zero,add_zero]
    nlinarith
  nlinarith [norm_nonneg (w-I),norm_nonneg (w+I)]

/-- Every continuous holomorphic upper-half-plane function with a finite
infinity limit has this boundary-integral representation. -/
theorem upperHalfPlane_schwarz_formula {f : ℂ → ℂ} {a : ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0<z.im})
    (hlim : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0<z.im}) (𝓝 a))
    {w : ℂ} (hw : 0<w.im) :
    f w = (f I).re + I * circleAverage
      (fun ζ => herglotzRieszKernel 0 (diskCayley w) ζ *
        ((upperCayleyExtension f a ζ).im : ℂ)) 0 1 := by
  have hden : w+I≠0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [add_im,I_im,zero_im] at hh
    linarith
  have h := disk_schwarz_formula_im (diffContOnCl_upperCayleyExtension hf hlim)
    (diskCayley_mem_ball hw)
  simpa only [upperCayleyExtension_zero,upperCayleyExtension,
    if_neg (diskCayley_ne_one hden),upperCayley_diskCayley hden,
    zero_ne_one,if_false,upperCayley_zero] using h

/-- On the negative real boundary, the transformed Schwarz kernel is a
constant minus the Stieltjes kernel. The hypotheses exclude just its
actual denominators. -/
theorem cayley_schwarz_kernel {w : ℂ} {t : ℝ}
    (hw : w+I≠0) (htw : w+(t : ℂ)≠0) :
    I*herglotzRieszKernel 0 (diskCayley w) (diskCayley (-(t : ℂ))) =
      (t : ℂ)-(1+(t : ℂ)^2)/(w+(t : ℂ)) := by
  have ht : -(t : ℂ)+I≠0 := by
    intro he
    have hh := congrArg Complex.im he
    norm_num at hh
  have hz : diskCayley (-(t : ℂ))-diskCayley w≠0 := by
    intro he
    have hh : diskCayley (-(t : ℂ))=diskCayley w := sub_eq_zero.mp he
    have hc := congrArg upperCayley hh
    rw [upperCayley_diskCayley ht,upperCayley_diskCayley hw] at hc
    apply htw
    rw [←hc]
    ring
  unfold herglotzRieszKernel
  simp only [sub_zero]
  rw [←mul_div_assoc]
  apply (div_eq_iff hz).mpr
  dsimp [diskCayley]
  field_simp [hw,ht,htw]
  ring_nf
  simp only [I_pow_three]
  ring

end Laguerre
