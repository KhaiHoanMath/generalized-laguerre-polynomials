import Laguerre.HermiteCoverage
import Laguerre.RootBoundaryModulus
import Laguerre.RootModulusMonotone

/-!
# The arithmetic root gap from a single boundary-sign input

Every positive-parameter root has a holomorphic modulus continuation, a
continuous extension from above to the whole real axis, and a real limit
for its excess at infinity.  These are proved facts.  The only geometric
input retained below is the nonnegative imaginary part of that modulus
on the negative boundary axis.

The extension is patched with the original analytic function on the slit
plane.  This is necessary: `extendFrom` alone prescribes no values below
the axis and therefore does not by itself give a complex derivative at
a positive real parameter.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology Classical

/-- The continuous upper extension, retaining the original function
wherever it is defined analytically on the slit plane. -/
def upperSlitExtension (q : ℂ → ℂ) (s : ℂ) : ℂ :=
  if s ∈ Complex.slitPlane then q s else upperRootExtension q s

theorem upperSlitExtension_eqOn (q : ℂ → ℂ) :
    EqOn (upperSlitExtension q) q Complex.slitPlane := by
  intro s hs
  simp [upperSlitExtension,hs]

theorem analyticOnNhd_upperSlitExtension {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane) :
    AnalyticOnNhd ℂ (upperSlitExtension q) Complex.slitPlane :=
  AnalyticOnNhd.congr Complex.isOpen_slitPlane hq (upperSlitExtension_eqOn q).symm

theorem upperSlitExtension_eqOn_closed {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane) :
    EqOn (upperSlitExtension q) (upperRootExtension q) rootClosedUpperHalfPlane := by
  intro s hs
  by_cases hslit : s ∈ Complex.slitPlane
  · rw [upperSlitExtension,if_pos hslit]
    have hclosure : s ∈ closure rootUpperHalfPlane := by
      rw [closure_rootUpperHalfPlane]
      exact hs
    exact (extendFrom_eq hclosure
      (hq s hslit).continuousAt.continuousWithinAt).symm
  · simp [upperSlitExtension,hslit]

/-- The patched continuation is holomorphic above the axis and continuous
on its closure, including singular boundary parameters. -/
theorem diffContOnCl_upperSlitExtension {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s) :
    DiffContOnCl ℂ (upperSlitExtension q) rootUpperHalfPlane := by
  have hsub := rootUpperHalfPlane_subset_slitPlane
  obtain ⟨hcont,_,_⟩ := continuousOn_upperModulusExtension hn
    (hf.continuousOn.mono hsub) (hg.continuousOn.mono hsub)
    (hq.continuousOn.mono hsub) (fun s hs => (hr s (hsub hs)).1)
    (fun s hs => (hr s (hsub hs)).2.1) (fun s hs => (hr s (hsub hs)).2.2.2)
  refine ⟨(analyticOnNhd_upperSlitExtension hq).differentiableOn.mono hsub,?_⟩
  rw [closure_rootUpperHalfPlane]
  exact hcont.congr (upperSlitExtension_eqOn_closed hq)

/-- The boundary sign still needed for the Laguerre modulus.  All the
objects quantified here are actual analytic root continuations and the
square root normalized to the root norm on the positive axis. -/
def ModulusBoundarySign (n : ℕ) : Prop :=
  ∀ f g q : ℂ → ℂ,
    AnalyticOnNhd ℂ f Complex.slitPlane →
    AnalyticOnNhd ℂ g Complex.slitPlane →
    AnalyticOnNhd ℂ q Complex.slitPlane →
    (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s) →
    (∀ s : ℝ, 0<s → q s=(‖f s‖:ℂ)) →
    ∀ x : ℝ, x≤0 → 0≤(upperRootExtension q x).im

/-- The boundary sign, combined with the proved Hermite asymptotics and
boundary continuity, implies the Schur-strength root gap at every real
parameter at least one. -/
theorem root_gap_of_modulus_boundary_sign {n : ℕ}
    (hsign : ModulusBoundarySign n) {s : ℝ} (hs : 1≤s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) :
    schurConstant*((n:ℝ)+1) < ‖z‖-s+1 := by
  have hn : 0<n := by
    by_contra h
    have he : n=0 := by omega
    simp [he,IsRoot.def] at hz
  have hs0 : 0<s := by linarith
  obtain ⟨w,f,g,q,_,hf,hg,hq,hbase,hr,hreal,hlim,_⟩ :=
    exists_root_modulus_through_with_hermite_asymptotics hs0 hz
  have hq' := diffContOnCl_upperSlitExtension hn hf hg hq hr
  have hboundary (x : ℝ) : 0≤(upperSlitExtension q x).im := by
    by_cases hx : 0<x
    · rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx),hreal x hx]
      simp
    · rw [upperSlitExtension_eqOn_closed hq (by simp [rootClosedUpperHalfPlane])]
      exact hsign f g q hf hg hq hr hreal x (le_of_not_gt hx)
  have hlim' : Tendsto (fun z => upperSlitExtension q z-z)
      (cocompact ℂ ⊓ 𝓟 rootUpperHalfPlane)
      (𝓝 ((((n:ℝ)-1)/3+w.im^2/6:ℝ):ℂ)) := by
    apply (hlim.mono_left (inf_le_inf_left _
      (Filter.principal_mono.mpr rootUpperHalfPlane_subset_slitPlane))).congr'
    have hm : ∀ᶠ t in cocompact ℂ ⊓ 𝓟 rootUpperHalfPlane, t∈rootUpperHalfPlane :=
      eventually_inf_principal.mpr (Eventually.of_forall (fun _ ht => ht))
    filter_upwards [hm] with t ht
    rw [upperSlitExtension_eqOn q (rootUpperHalfPlane_subset_slitPlane ht)]
  have hpos (x : ℝ) (hx : 0<x) :
      DifferentiableAt ℂ (upperSlitExtension q) (x:ℂ) :=
    (analyticOnNhd_upperSlitExtension hq x (Complex.ofReal_mem_slitPlane.mpr hx)).differentiableAt
  have hreal' (x : ℝ) (hx : 0<x) : (upperSlitExtension q x).im=0 := by
    rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hx),hreal x hx]
    rfl
  have hr₁ : (H n (1:ℂ)).IsRoot (f 1) := (hr 1 Complex.one_mem_slitPlane).1
  have hq₁ : (upperSlitExtension q 1).re=‖f 1‖ := by
    rw [upperSlitExtension_eqOn q Complex.one_mem_slitPlane]
    simpa only [Complex.ofReal_one,Complex.ofReal_re] using
      congrArg Complex.re (hreal 1 (by norm_num))
  have hgap := root_gap_of_modulus_boundary hq' hboundary hlim' hpos hreal' hr₁ hq₁ hs
  rw [upperSlitExtension_eqOn q (Complex.ofReal_mem_slitPlane.mpr hs0),hreal s hs0,
    Complex.ofReal_re,hbase] at hgap
  exact hgap

/-- The weaker quarter-degree gap used by the arithmetic, now reduced
to just the actual modulus boundary sign. -/
theorem quarter_root_gap_of_modulus_boundary_sign {n s : ℕ}
    (hsign : ModulusBoundarySign n) (hs : 0<s) {z : ℂ}
    (hz : (H n (s:ℂ)).IsRoot z) : (n:ℝ)/4 < ‖z‖-(s:ℝ)+1 := by
  have h := root_gap_of_modulus_boundary_sign hsign
    (s:=(s:ℝ)) (by exact_mod_cast hs) (by simpa using hz)
  have hc := quarter_lt_schurConstant
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  nlinarith

end Laguerre
