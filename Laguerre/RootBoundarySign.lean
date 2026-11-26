import Laguerre.RootBoundaryFamilyLimits
import Laguerre.RootBoundaryAngles
import Laguerre.RootModulusGap

/-!
# Passing from the labelled family to every actual modulus

The normalized modulus of any pair of actual root branches agrees with
one member of the ordered family. A sign proved for this family at
regular negative parameters therefore suffices for every modulus, and
continuity supplies the finitely many singular boundary parameters.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Classical Topology

/-- Arbitrarily close to the left of any real parameter, all parameters
are regular. This includes a singular parameter itself. -/
theorem eventually_regular_parameter_left (n : ℕ) (x : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[<] x, IsRegularRootParameter n (t:ℂ) := by
  have hj (j : Fin n) : ∀ᶠ t : ℝ in 𝓝[<] x, (t:ℂ)+(j.val:ℂ)≠0 := by
    by_cases h : x+(j.val:ℝ)=0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro he
      have hre := congrArg Complex.re he
      simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re,Complex.zero_re] at hre
      change t<x at ht
      linarith
    · have he : (x:ℂ)+(j.val:ℂ)≠0 := by
        intro he
        apply h
        simpa using congrArg Complex.re he
      exact ((Complex.continuous_ofReal.continuousAt.add_const (j.val:ℂ)).eventually_ne he).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [Filter.eventually_all.mpr hj] with t ht j hj
  exact ht ⟨j,hj⟩

/-- A continuous real boundary function nonnegative at all regular
nonpositive parameters is nonnegative at every nonpositive parameter. -/
theorem boundary_nonneg_of_regular {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t : ℝ, IsRegularRootParameter n (t:ℂ) → t≤0 → 0≤f t)
    {x : ℝ} (hx : x≤0) : 0≤f x := by
  have hlim : Tendsto f (𝓝[<] x) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [eventually_regular_parameter_left n x,self_mem_nhdsWithin] with t ht htx
  exact h t ht (le_trans (le_of_lt htx) hx)

/-- Every regular parameter between the last singular fiber and zero
belongs to one of the finite crossing intervals. -/
theorem regular_nonpositive_parameter_interval {n : ℕ} {t : ℝ}
    (ht : IsRegularRootParameter n (t:ℂ)) (ht0 : t≤0) (hleft : -(n:ℝ)<t) :
    ∃ m : ℕ, m≤n ∧ t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) := by
  have hnonneg : 0≤-t := by linarith
  have hfloor := Nat.floor_le hnonneg
  have hceil := Nat.lt_floor_add_one (-t)
  have hfn : ⌊-t⌋₊<n := (Nat.floor_lt hnonneg).mpr (by linarith)
  have hne : t+(⌊-t⌋₊:ℝ)≠0 := by
    intro he
    apply ht ⌊-t⌋₊ hfn
    exact_mod_cast he
  refine ⟨⌊-t⌋₊+1,by omega,?_⟩
  push_cast
  constructor
  · linarith
  · have hstrict : t+(⌊-t⌋₊:ℝ)<0 := lt_of_le_of_ne (by linarith) hne
    linarith

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

/-- Every positively normalized actual modulus is a member of the
explicit logarithmic family on the entire slit plane. -/
theorem modulus_exhaustive (hn : 2≤n) {f g q : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s∈Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hpositive : ∀ s : ℝ, 0<s → q s=(‖f s‖:ℂ)) :
    ∃ i, EqOn q (B.modulus i) Complex.slitPlane := by
  obtain ⟨i,hi⟩ := B.fiber_surjective 1 Complex.one_mem_slitPlane (f 1)
    (hr 1 Complex.one_mem_slitPlane).1
  have hfeq : EqOn (B.root i) f Complex.slitPlane :=
    global_root_branch_unique (by omega) Complex.isOpen_slitPlane isSimplyConnected_slitPlane
      (fun s hs => isRegularRootParameter_of_mem_slitPlane n hs)
      (B.root_analytic i).continuousOn hf.continuousOn (B.isRoot i)
      (fun s hs => (hr s hs).1) Complex.one_mem_slitPlane hi
  have hqone : q 1=(‖f 1‖:ℂ) := by simpa using hpositive 1 (by norm_num)
  have hfzero : f 1≠0 := by rw [←hi]; exact B.root_ne_zero i Complex.one_mem_slitPlane
  have hgone : g 1=starRingEnd ℂ (f 1) := by
    apply mul_left_cancel₀ hfzero
    rw [←(hr 1 Complex.one_mem_slitPlane).2.2.2,hqone,Complex.mul_conj']
  have hgbase : B.root (Fin.rev i) 1=g 1 := by
    simpa only [Complex.ofReal_one,hi,hgone] using
      B.positive_conjugate hn i (s:=1) (by norm_num)
  have hgeq : EqOn (B.root (Fin.rev i)) g Complex.slitPlane :=
    global_root_branch_unique (by omega) Complex.isOpen_slitPlane isSimplyConnected_slitPlane
      (fun s hs => isRegularRootParameter_of_mem_slitPlane n hs)
      (B.root_analytic (Fin.rev i)).continuousOn hg.continuousOn (B.isRoot (Fin.rev i))
      (fun s hs => (hr s hs).2.1) Complex.one_mem_slitPlane hgbase
  refine ⟨i,?_⟩
  have hsq : EqOn (q^2) ((B.modulus i)^2) Complex.slitPlane := by
    intro s hs
    change (q s)^2=(B.modulus i s)^2
    rw [(hr s hs).2.2.2,B.modulus_square i hs,hfeq hs,hgeq hs]
  have hbase : q 1=B.modulus i 1 := by
    rw [hqone]
    simpa only [Complex.ofReal_one,hi] using
      (B.modulus_positive_axis hn i (s:=1) (by norm_num)).symm
  exact isSimplyConnected_slitPlane.isPathConnected.isConnected.isPreconnected.eq_of_sq_eq
    hq.continuousOn (B.modulus_analytic i).continuousOn hsq
    (fun {s} _ => B.modulus_ne_zero i s) Complex.one_mem_slitPlane hbase

/-- The actual family modulus has a continuous boundary function on
the entire real axis, including the singular parameters. -/
theorem continuous_boundary_modulus (hn : 0<n) (i : Fin n) :
    Continuous (fun t : ℝ => upperRootExtension (B.modulus i) t) := by
  have hc := (continuousOn_upperModulusExtension hn
    ((B.root_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    ((B.root_analytic (Fin.rev i)).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    ((B.modulus_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    (fun s hs => B.isRoot i s (rootUpperHalfPlane_subset_slitPlane hs))
    (fun s hs => B.isRoot (Fin.rev i) s (rootUpperHalfPlane_subset_slitPlane hs))
    (fun s hs => B.modulus_square i (rootUpperHalfPlane_subset_slitPlane hs))).1
  exact hc.comp_continuous Complex.continuous_ofReal
    (fun t => by simp [rootClosedUpperHalfPlane])

/-- The actual boundary modulus is given by the boundary values of the
carried logarithms at each regular real parameter. -/
theorem boundary_modulus_eq (hn : 0<n) (i : Fin n) {t : ℝ}
    (ht : IsRegularRootParameter n (t:ℂ)) :
    upperRootExtension (B.modulus i) t=
      Complex.exp ((upperRootExtension (B.log i) t+
        upperRootExtension (B.log (Fin.rev i)) t-(2*Real.pi:ℝ)*I)/2) := by
  have hlim (j : Fin n) : Tendsto (B.log j) (𝓝[rootUpperHalfPlane] (t:ℂ))
      (𝓝 (upperRootExtension (B.log j) t)) :=
    tendsto_extendFrom (exists_regular_upper_root_log_limit hn
      ((B.root_analytic j).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      ((B.log_analytic j).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      (fun s hs => B.isRoot j s (rootUpperHalfPlane_subset_slitPlane hs))
      (fun s hs => B.exp_log j s (rootUpperHalfPlane_subset_slitPlane hs)) ht)
  apply extendFrom_eq
  · rw [closure_rootUpperHalfPlane]
    simp [rootClosedUpperHalfPlane]
  · exact (((hlim i).add (hlim (Fin.rev i))).sub_const ((2*Real.pi:ℝ)*I) |>.div_const (2:ℂ)).cexp

/-- Beyond the last singular fiber both roots are positive real, so
their continued square root has zero imaginary part. -/
theorem boundary_modulus_im_eq_zero_on_tail (hn : 0<n) (i : Fin n) {t : ℝ}
    (ht : t≤-(n:ℝ)) : (upperRootExtension (B.modulus i) t).im=0 := by
  have hsub := rootUpperHalfPlane_subset_slitPlane
  have hc := continuousOn_upperModulusExtension hn
    ((B.root_analytic i).continuousOn.mono hsub)
    ((B.root_analytic (Fin.rev i)).continuousOn.mono hsub)
    ((B.modulus_analytic i).continuousOn.mono hsub)
    (fun s hs => B.isRoot i s (hsub hs))
    (fun s hs => B.isRoot (Fin.rev i) s (hsub hs))
    (fun s hs => B.modulus_square i (hsub hs))
  have hi := root_positive_of_parameter_le_neg_degree ht (B.boundary_isRoot hn i t)
  have hj := root_positive_of_parameter_le_neg_degree ht (B.boundary_isRoot hn (Fin.rev i) t)
  apply Complex.sq_nonneg_iff.mp
  rw [hc.2.2 t (by simp [rootClosedUpperHalfPlane])]
  apply Complex.nonneg_iff.mpr
  simp only [Complex.mul_re,Complex.mul_im,hi.1,hj.1,mul_zero,zero_mul,add_zero,sub_zero]
  exact ⟨mul_nonneg hi.2.le hj.2.le,True.intro⟩

/-- It is enough to prove the boundary sign for the ordered family at
regular nonpositive parameters. No sign at a singular fiber is assumed. -/
theorem modulusBoundarySign_of_regular_family (hn : 2≤n)
    (hsign : ∀ i (t : ℝ), IsRegularRootParameter n (t:ℂ) → t≤0 →
      0≤(upperRootExtension (B.modulus i) t).im) : ModulusBoundarySign n := by
  intro f g q hf hg hq hr hpositive x hx
  obtain ⟨i,hi⟩ := B.modulus_exhaustive hn hf hg hq hr hpositive
  have hsub := rootUpperHalfPlane_subset_slitPlane
  have hcont := continuousOn_upperModulusExtension (by omega : 0<n)
    (hf.continuousOn.mono hsub) (hg.continuousOn.mono hsub) (hq.continuousOn.mono hsub)
    (fun s hs => (hr s (hsub hs)).1) (fun s hs => (hr s (hsub hs)).2.1)
    (fun s hs => (hr s (hsub hs)).2.2.2)
  have hcx : (x:ℂ)∈closure rootUpperHalfPlane := by
    rw [closure_rootUpperHalfPlane]
    simp [rootClosedUpperHalfPlane]
  have hext : upperRootExtension (B.modulus i) x=upperRootExtension q x := by
    apply extendFrom_eq hcx
    have hlim := (hcont.1 x (by simp [rootClosedUpperHalfPlane] : (x:ℂ)∈rootClosedUpperHalfPlane)).mono
      (by intro z hz; exact le_of_lt (show 0<z.im from hz) : rootUpperHalfPlane⊆rootClosedUpperHalfPlane)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hcont.2.1 hs).trans (hi (hsub hs))
  rw [←hext]
  exact boundary_nonneg_of_regular (Complex.continuous_im.comp (B.continuous_boundary_modulus (by omega) i))
    (hsign i) hx

end OrderedRootLogFamily
end Laguerre
