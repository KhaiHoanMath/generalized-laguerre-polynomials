import Laguerre.AppellConvolutionFamily
import Laguerre.Traces

/-!
# The root and factor-trace strips for the two-scale Appell family

Walsh convolution transfers the established Laguerre root strip to the
actual two-scale polynomial.  The factor-trace estimate sums the roots
with multiplicity and therefore makes no separability assumption.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset Complex

/-- The two-scale root strip, uniformly in every positive real parameter
and positive real scale. -/
theorem family_centered_root_strip (n : ℕ) (hn : 2 ≤ n) (s c : ℝ)
    (hs : 0 < s) (hc : 0 < c) {z : ℂ}
    (hz : (family n (s : ℂ) (c : ℂ)).IsRoot z) :
    |z.re+(1+c)*s| ≤ (1+c)*(n-1) := by
  have hp (w : ℂ) (hw : (H n (s : ℂ)).IsRoot w) :
      |w.re-(-s)| ≤ n-1 := by
    simpa using (Laguerre.centered_root_strip n hn s hs hw).le
  have hq (w : ℂ) (hw : ((H n (s : ℂ)).scaleRoots (c : ℂ)).IsRoot w) :
      |w.re-(-c*s)| ≤ c*(n-1) := by
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    have hm := (mem_roots (scaleRoots_ne_zero (monic_H n (s : ℂ)).ne_zero (c : ℂ))).mpr hw
    rw [roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hc0)] at hm
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hm
    have hvroot := (mem_roots (monic_H n (s : ℂ)).ne_zero).mp hv
    have hh := mul_le_mul_of_nonneg_left (hp v hvroot) hc.le
    simpa [re_ofReal_mul, sub_neg_eq_add, ← mul_add, abs_mul, abs_of_pos hc] using hh
  rw [family_eq_convolution] at hz
  have hh := convolution_root_strip n (-s) (-c*s) (n-1) (c*(n-1))
    (by simp) (scaleRoots_ne_zero (monic_H n (s : ℂ)).ne_zero (c : ℂ))
    (by simp [natDegree_scaleRoots]) hp hq hz
  convert hh using 1 <;> congr 1 <;> ring

/-- A monic rational factor has the centered trace bound required by the
finite-fiber argument.  Repeated roots are counted with multiplicity. -/
theorem family_centered_factor_trace_rat (n : ℕ) (hn : 2 ≤ n) (s c : ℚ)
    (hs : 0 < s) (hc : 0 < c) {f : ℚ[X]} (hf : f.Monic)
    (hd : f ∣ family n s c) :
    |-f.nextCoeff + (f.natDegree : ℚ)*(1+c)*s| ≤
      (f.natDegree : ℚ)*(1+c)*(n-1) := by
  classical
  let g := f.map (algebraMap ℚ ℂ)
  have hg : g.Monic := hf.map _
  have hdeg : g.natDegree = f.natDegree := hf.natDegree_map _
  have hdiv : g ∣ family n ((s : ℝ) : ℂ) ((c : ℝ) : ℂ) := by
    simpa [g] using map_dvd (algebraMap ℚ ℂ) hd
  have hroots (r : g.roots) :
      (family n ((s : ℝ) : ℂ) ((c : ℝ) : ℂ)).IsRoot (r : ℂ) :=
    (isRoot_of_mem_roots (Multiset.coe_mem (x := r))).dvd hdiv
  have hbound (r : g.roots) :
      |(r : ℂ).re+(1+(c : ℝ))*(s : ℝ)| ≤ (1+(c : ℝ))*(n-1) :=
    family_centered_root_strip n hn s c (by exact_mod_cast hs) (by exact_mod_cast hc) (hroots r)
  have hsum : (∑ r : g.roots, (r : ℂ)) = -g.nextCoeff := by
    change ((univ : Finset g.roots).val.map (fun r : g.roots => (r : ℂ))).sum = _
    rw [Multiset.map_univ_coe, (IsAlgClosed.splits g).nextCoeff_eq_neg_sum_roots_of_monic hg,
      neg_neg]
  have hh : |∑ r : g.roots, ((r : ℂ).re+(1+(c : ℝ))*(s : ℝ))| ≤
      ∑ _r : g.roots, (1+(c : ℝ))*(n-1) := by
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => hbound r)
  rw [sum_add_distrib, ← re_sum, hsum] at hh
  simp only [sum_const, card_univ, Multiset.card_coe, nsmul_eq_mul] at hh
  rw [← (IsAlgClosed.splits g).natDegree_eq_card_roots, hdeg] at hh
  have hnext : g.nextCoeff = (f.nextCoeff : ℂ) := nextCoeff_map_of_monic _ hf
  rw [hnext] at hh
  simp only [← mul_assoc] at hh
  exact_mod_cast hh

end Laguerre.Appell
