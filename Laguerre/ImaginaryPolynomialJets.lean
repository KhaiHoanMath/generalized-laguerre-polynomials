import Laguerre.IntegralPolynomialJetBounds

/-!
# The imaginary block bound from finite integral polynomial jets

This file removes the analytic assumptions from the integral-jet block
argument. The branches are actual Hermite branches on the proved common
disk. A bounded integer coefficient array, cancellation of finitely many
negative odd coefficients, and the prescribed first positive coefficient
give the holomorphic functions, numerical circle bounds, integer
specializations, and conjugate-root norm identities used in the argument.

The existence of those bounded integer arrays is a separate finite
interpolation problem. No rank or lifting assertion for that problem is
postulated here.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set
open scoped Topology

namespace RootBlock

/-- The actual analytic and arithmetic side conditions in the imaginary
quadratic argument follow from finite polynomial-jet data. The scale is
assumed to lie in the proved common disk in this intermediate lemma. -/
theorem imaginary_block_height_of_polynomial_jets_on_disk {n s : ℕ}
    (hs : 0<s) (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count=2) (him : ¬ B.HasRealEmbedding)
    (node : Fin B.size → ℝ) (hpos : ∀j,0<node j) (hnode : Function.Injective node)
    (hroots : ∀j,Hermite.hermiteValue ((node j:ℂ)*I) n=0)
    (f : ∀j : Fin B.size,HermiteDiskBranch n ((node j:ℂ)*I))
    (P : Fin B.size → Interpolation.WeightedJetPolynomial n (2*n^2))
    (c : ℤ) (hc₀ : c≠0)
    (hheight : ∀ k i j, |((P k).coefficient i j:ℝ)|≤
      Real.exp (80*(n:ℝ)^4*Real.log n))
    (hcancel : ∀ k j ℓ, ℓ<2*n^2 → Odd ℓ →
      iteratedDeriv ℓ ((P k).clearedOdd (f j).value) 0=0)
    (htarget : ∀ k j,
      iteratedDeriv (2*n^2+1) ((P k).clearedOdd (f j).value) 0 /
        ((2*n^2+1).factorial:ℂ)=(c:ℂ)*((node j:ℂ)*I)^(2*k.val+1))
    {v : ℝ} (hv : 0<v) (hvs : v^2*(s:ℝ)=1)
    (hvD : (v:ℂ) ∈ hermiteBranchDisk n) :
    Real.log s<1000*(n:ℝ)^4*Real.log n := by
  have hn₂ : n=2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc,natDegree_H,Nat.mul_comm] using h.symm
  have hn : 4≤n := by have := B.size_ge_two; omega
  have hn0 : 0<n := by omega
  have hn2 : 2≤n := by omega
  have hD : Even (2*n^2) := even_two_mul _
  have hvC : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  have hvsC : (v:ℂ)^2*(s:ℂ)=1 := by exact_mod_cast hvs
  have hparam : ((v:ℂ)⁻¹)^2=(s:ℂ) := by
    field_simp
    linear_combination -hvsC
  have hr (j : Fin B.size) :
      (H n (s:ℂ)).IsRoot (hermiteUncentered (f j).value (v:ℂ)) := by
    rw [←hparam]
    exact (hermiteScaling_isRoot_iff hvC).mp ((f j).isRoot _ hvD)
  have hp (j : Fin B.size) :
      0<(hermiteUncentered (f j).value (v:ℂ)).im := by
    have hi := (f j).im_pos_real hn0 (by simp) (by simpa using hpos j) hvD
    have he : (hermiteUncentered (f j).value (v:ℂ)).im=((f j).value (v:ℂ)).im / v := by
      simp [hermiteUncentered, ←Complex.ofReal_inv, ←Complex.ofReal_pow]
    rw [he]
    exact div_pos hi hv
  have hi : Function.Injective (fun j => hermiteUncentered (f j).value (v:ℂ)) := by
    intro i j he
    apply hnode
    have hval : (f i).value (v:ℂ)=(f j).value (v:ℂ) :=
      (div_left_inj' hvC).mp (sub_left_injective he)
    have hinit := (f i).initial_eq_of_value_eq hn0 (f j) hvD hval
    have him := congrArg Complex.im hinit
    simpa using him
  have hz (j : Fin B.size) :
      hermiteUncentered (f j).value (v:ℂ) ∈ (H n (s:ℚ)).rootSet ℂ := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n (s:ℚ)).ne_zero).mpr
    simpa only [←Polynomial.eval_map_algebraMap,map_H,map_natCast] using (hr j).eq_zero
  let z : Fin B.size → (H n (s:ℚ)).rootSet ℂ := fun j => ⟨_,hz j⟩
  apply B.imaginary_block_height_of_integral_jets hs hf hc him
    (M := Real.exp (90*(n:ℝ)^4*Real.log n)) (Real.exp_pos _).le hv hvs le_rfl
    node (fun k j => (P k).oddPart (f j).value) c hc₀ hpos hnode hroots
    (fun k j => (P k).oddPart_diffContOnCl hn2 hD (f j).analytic (hcancel k j))
    (fun k j w hw => (P k).actual_oddPart_bound hn (f j)
      (Real.exp_pos _).le le_rfl (hheight k) hw)
    (fun k j w _ => (P k).oddPart_odd hD (f j).value w)
    (fun k j => ((P k).oddPart_analytic_derivative hD
      (f j).analytic (hcancel k j)).2.deriv.trans (htarget k j))
    z hp (fun i j he => hi (congrArg Subtype.val he))
    (fun k => (P k).specialize (s:ℤ))
  intro k j
  have he := (P k).twice_oddPart_eq_specialize hD (f j).value hvC
    (s := (s:ℤ)) (by simpa using hparam)
  rw [(f j).uncentered_pair_conjugate hn0 (by simp) hvD] at he
  exact he

/-- A scale outside the common disk already gives a much smaller
parameter than the target imaginary-quadratic height bound. -/
theorem log_parameter_lt_of_scale_outside_disk {n : ℕ} (hn : 4≤n)
    {s v : ℝ} (hs : 0<s) (hv : 0<v) (hvs : v^2*s=1)
    (houtside : ¬(v:ℂ) ∈ hermiteBranchDisk n) :
    Real.log s<1000*(n:ℝ)^4*Real.log n := by
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hlog : 0<Real.log n := Real.log_pos (by linarith)
  have hvge : 1/((n:ℝ)+1)≤v := by
    apply le_of_not_gt
    intro hh
    apply houtside
    rw [mem_hermiteBranchDisk_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
    exact hh
  have hprod : 1≤v*((n:ℝ)+1) := (div_le_iff₀ (by positivity)).mp hvge
  have hsbound : s≤((n:ℝ)+1)^2 := by
    have hsq : 1≤v^2*((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (v*((n:ℝ)+1)-1)]
    have hm := mul_le_mul_of_nonneg_right hsq hs.le
    nlinarith [hvs]
  have hpow : ((n:ℝ)+1)^2≤(n:ℝ)^4 := by
    have hsq : (n:ℝ)+1≤(n:ℝ)^2 := by nlinarith
    nlinarith [sq_nonneg ((n:ℝ)^2-((n:ℝ)+1))]
  have hls : Real.log s≤4*Real.log n := by
    have hh := Real.log_le_log hs (hsbound.trans hpow)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  apply hls.trans_lt
  have h4 : 4<1000*(n:ℝ)^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hn' 4
    norm_num at hh
    linarith
  exact mul_lt_mul_of_pos_right h4 hlog

/-- The complete analytic reduction: only finite bounded integer
coefficient arrays, finite cancellation, and the prescribed jet values
remain as hypotheses. There is no analytic, root-norm, parameter-radius,
conjugate-pair, or block-integrality hypothesis. -/
theorem imaginary_block_height_of_finite_polynomial_jets {n s : ℕ}
    (hs : 0<s) (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count=2) (him : ¬ B.HasRealEmbedding)
    (node : Fin B.size → ℝ) (hpos : ∀j,0<node j) (hnode : Function.Injective node)
    (hroots : ∀j,Hermite.hermiteValue ((node j:ℂ)*I) n=0)
    (f : ∀j : Fin B.size,HermiteDiskBranch n ((node j:ℂ)*I))
    (P : Fin B.size → Interpolation.WeightedJetPolynomial n (2*n^2))
    (c : ℤ) (hc₀ : c≠0)
    (hheight : ∀ k i j, |((P k).coefficient i j:ℝ)|≤
      Real.exp (80*(n:ℝ)^4*Real.log n))
    (hcancel : ∀ k j ℓ, ℓ<2*n^2 → Odd ℓ →
      iteratedDeriv ℓ ((P k).clearedOdd (f j).value) 0=0)
    (htarget : ∀ k j,
      iteratedDeriv (2*n^2+1) ((P k).clearedOdd (f j).value) 0 /
        ((2*n^2+1).factorial:ℂ)=(c:ℂ)*((node j:ℂ)*I)^(2*k.val+1)) :
    Real.log s<1000*(n:ℝ)^4*Real.log n := by
  have hn₂ : n=2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc,natDegree_H,Nat.mul_comm] using h.symm
  have hn : 4≤n := by have := B.size_ge_two; omega
  let v : ℝ := (Real.sqrt (s:ℝ))⁻¹
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hv : 0<v := inv_pos.mpr (Real.sqrt_pos.mpr hsR)
  have hvs : v^2*(s:ℝ)=1 := by
    dsimp [v]
    rw [inv_pow,Real.sq_sqrt hsR.le,inv_mul_cancel₀ hsR.ne']
  by_cases hvD : (v:ℂ) ∈ hermiteBranchDisk n
  · exact B.imaginary_block_height_of_polynomial_jets_on_disk hs hf hc him
      node hpos hnode hroots f P c hc₀ hheight hcancel htarget hv hvs hvD
  · exact log_parameter_lt_of_scale_outside_disk hn hsR hv hvs hvD

end RootBlock
end Laguerre
