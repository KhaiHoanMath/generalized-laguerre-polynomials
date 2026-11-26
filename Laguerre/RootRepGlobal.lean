import Laguerre.RootRepContinuation
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Global continuation of the Laguerre roots

The parameter--value map is proper because its fibers are roots of monic
polynomials of fixed degree. Cauchy's root bound is uniform over every compact
set of parameter--value pairs. The inverse function theorem therefore upgrades
the local root branches to a covering over the regular zero fibers.
-/

noncomputable section
namespace Laguerre

open Polynomial Finset Set Filter Complex
open scoped Topology NNReal

private theorem continuous_rising_fst (k : ℕ) :
    Continuous (fun w : ℂ × ℂ => rising w.1 k) := by
  induction k with
  | zero => simpa using (continuous_const : Continuous (fun _ : ℂ × ℂ => (1 : ℂ)))
  | succ k ih =>
    simp only [rising_succ]
    exact ih.mul (continuous_fst.add
      (continuous_const : Continuous (fun _ : ℂ × ℂ => (k : ℂ))))

private theorem rootFiber_monic {n : ℕ} (hn : 0 < n) (y : ℂ × ℂ) :
    (H n y.1 - C y.2).Monic := by
  simp [Monic, leadingCoeff, coeff_C, hn.ne']

private theorem continuous_rootFiber_coeff (n k : ℕ) :
    Continuous (fun y : ℂ × ℂ => (H n y.1 - C y.2).coeff k) := by
  simp only [coeff_sub, coeff_H, coeff_C]
  apply (continuous_const.mul (continuous_rising_fst (n-k))).sub
  by_cases hk : k = 0
  · simp only [hk, ite_true]; exact continuous_snd
  · simp only [hk, ite_false]; exact continuous_const

/-- A continuous bound for the roots in each parameter--value fiber. -/
def rootFiberBound (n : ℕ) (y : ℂ × ℂ) : ℝ≥0 :=
  (H n y.1 - C y.2).cauchyBound

theorem continuous_rootFiberBound {n : ℕ} (hn : 0 < n) :
    Continuous (rootFiberBound n) := by
  have he (y : ℂ × ℂ) : rootFiberBound n y =
      (range n).sup (fun k => ‖(H n y.1 - C y.2).coeff k‖₊) + 1 := by
    simp [rootFiberBound, cauchyBound, (rootFiber_monic hn y).leadingCoeff]
  change Continuous (fun y => rootFiberBound n y)
  simp_rw [he]
  exact (Continuous.finset_sup_apply fun k _ =>
    (continuous_rootFiber_coeff n k).nnnorm).add continuous_const

theorem continuous_rootValueMap (n : ℕ) : Continuous (rootValueMap n) :=
  continuous_iff_continuousAt.mpr fun w => (analyticAt_rootValueMap n w).continuousAt

/-- The fixed-degree monic family cannot have an escaping root above a
compact set of parameter--value pairs. -/
theorem isProperMap_rootValueMap {n : ℕ} (hn : 0 < n) :
    IsProperMap (rootValueMap n) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_rootValueMap n, ?_⟩
  intro K hK
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage (continuous_rootValueMap n), ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_rootFiberBound hn).continuousOn
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max R (M : ℝ), ?_⟩
  intro w hw
  have hfst : ‖w.1‖ ≤ R :=
    (norm_fst_le (rootValueMap n w)).trans (hR _ hw)
  have hroot : (H n w.1 - C ((H n w.1).eval w.2)).IsRoot w.2 := by
    simp [IsRoot.def]
  have hnorm := hroot.norm_lt_cauchyBound
    (rootFiber_monic hn (rootValueMap n w)).ne_zero
  change ‖w.2‖₊ < rootFiberBound n (rootValueMap n w) at hnorm
  have hsnd : ‖w.2‖₊ ≤ M := hnorm.le.trans (hM ⟨_, hw, rfl⟩)
  rw [Prod.norm_def]
  exact max_le (hfst.trans (le_max_left _ _))
    ((show ‖w.2‖ ≤ (M : ℝ) from hsnd).trans (le_max_right _ _))

theorem finite_rootValueMap_fiber {n : ℕ} (hn : 0 < n) (y : ℂ × ℂ) :
    ((rootValueMap n) ⁻¹' {y}).Finite := by
  apply ((finite_singleton y.1).prod
    (finite_setOfPred_isRoot (rootFiber_monic hn y).ne_zero)).subset
  rintro ⟨s,z⟩ h
  change rootValueMap n (s,z) = y at h
  have hs := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  change s = y.1 at hs
  change (H n s).eval z = y.2 at hz
  refine ⟨hs, ?_⟩
  change (H n y.1 - C y.2).eval z = 0
  simp only [eval_sub, eval_C]
  rw [← hs, hz, sub_self]

/-- The regular zero fibers in the two-dimensional target. -/
def regularZeroValues (n : ℕ) : Set (ℂ × ℂ) :=
  {y | y.2 = 0 ∧ IsRegularRootParameter n y.1}

/-- Properness and the local analytic inverse give the actual root covering. -/
theorem isCoveringMapOn_rootValueMap {n : ℕ} (hn : 0 < n) :
    IsCoveringMapOn (rootValueMap n) (regularZeroValues n) := by
  apply (isProperMap_rootValueMap hn).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_rootValueMap_fiber hn y)
  intro w hw
  have hregular : IsRegularRootParameter n w.1 := hw.2
  have hroot : (H n w.1).IsRoot w.2 := hw.1
  have hd := (separable_H_of_regular_parameter hregular).eval₂_derivative_ne_zero
    (RingHom.id ℂ) (by simpa using hroot.eq_zero)
  have ha : AnalyticAt ℂ (fun v : ℂ × ℂ => (H n v.1).eval v.2) w := by
    simpa only [rootValueMap, Function.comp_def] using
      analyticAt_snd.comp (analyticAt_rootValueMap n w)
  obtain ⟨e, he, hw, _⟩ := polynomialValueMap_local_inverse ha (by simpa using hd)
  exact ⟨e, hw, he.symm⟩

/-- Every root extends to a single-valued holomorphic, nonvanishing root
function on any simply connected open domain of regular parameters. -/
theorem exists_global_analytic_root_branch {n : ℕ} (hn : 0 < n)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hregular : ∀ s ∈ U, IsRegularRootParameter n s)
    {s₀ z₀ : ℂ} (hs₀ : s₀ ∈ U) (hz₀ : (H n s₀).IsRoot z₀) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ f s₀ = z₀ ∧
      ∀ s ∈ U, (H n s).IsRoot (f s) ∧ f s ≠ 0 := by
  classical
  have := hUc.simplyConnectedSpace
  have := hUo.locallyPathConnectedSpace
  let g : C(U, ℂ × ℂ) := ⟨fun s => (s.val, 0), by fun_prop⟩
  have he : rootValueMap n (s₀,z₀) = g ⟨s₀,hs₀⟩ := Prod.ext rfl hz₀.eq_zero
  obtain ⟨F, ⟨hF₀, hFlift⟩, _⟩ :=
    (isCoveringMapOn_rootValueMap hn).existsUnique_continuousMap_lifts g he
      (fun s => ⟨rfl, hregular s.val s.property⟩)
  let f : ℂ → ℂ := fun s => if hs : s ∈ U then (F ⟨s,hs⟩).2 else 0
  have hf (s : U) : f s.val = (F s).2 := by simp [f]
  have hcont : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_snd.comp F.continuous using 1
    ext s
    exact hf s
  have hroots (s : ℂ) (hs : s ∈ U) : (H n s).IsRoot (f s) := by
    have heq := congr_fun hFlift (⟨s,hs⟩ : U)
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    change (F ⟨s,hs⟩).1 = s at hfst
    change (H n (F ⟨s,hs⟩).1).eval (F ⟨s,hs⟩).2 = 0 at hsnd
    change (H n s).eval (f s) = 0
    rwa [hfst, ← hf ⟨s,hs⟩] at hsnd
  refine ⟨f, ?_, ?_, fun s hs =>
    ⟨hroots s hs, root_ne_zero_of_regular_parameter (hregular s hs) (hroots s hs)⟩⟩
  · intro s hs
    obtain ⟨g, hga, _, _, hgu⟩ := analytic_root_branch (hregular s hs) (hroots s hs)
    have hp : ContinuousAt (fun t : ℂ => (t,f t)) s :=
      continuousAt_id.prodMk (hcont.continuousAt (hUo.mem_nhds hs))
    apply hga.congr
    filter_upwards [hUo.mem_nhds hs, hp.tendsto.eventually hgu] with t ht htu
    exact (htu.mp (hroots t ht)).symm
  · rw [hf ⟨s₀,hs₀⟩]
    exact congrArg Prod.snd hF₀

/-- Two continuous root branches on a simply connected regular domain which
agree at one point agree throughout the domain. -/
theorem global_root_branch_unique {n : ℕ} (hn : 0 < n)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hregular : ∀ s ∈ U, IsRegularRootParameter n s)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfr : ∀ s ∈ U, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ U, (H n s).IsRoot (g s))
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h₀ : f s₀ = g s₀) : EqOn f g U := by
  have := hUc.simplyConnectedSpace
  have := hUo.locallyPathConnectedSpace
  let p : C(U, ℂ × ℂ) := ⟨fun s => (s.val, 0), by fun_prop⟩
  let F : C(U, ℂ × ℂ) := ⟨fun s => (s.val, f s.val),
    continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hf)⟩
  let G : C(U, ℂ × ℂ) := ⟨fun s => (s.val, g s.val),
    continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hg)⟩
  have he : rootValueMap n (s₀, f s₀) = p ⟨s₀, hs₀⟩ :=
    Prod.ext rfl (hfr s₀ hs₀).eq_zero
  obtain ⟨L, _, hL⟩ :=
    (isCoveringMapOn_rootValueMap hn).existsUnique_continuousMap_lifts p he
      (fun s => ⟨rfl, hregular s.val s.property⟩)
  have hF : F = L := hL F ⟨rfl, funext fun s =>
    Prod.ext rfl (hfr s.val s.property).eq_zero⟩
  have hG : G = L := hL G ⟨Prod.ext rfl h₀.symm, funext fun s =>
    Prod.ext rfl (hgr s.val s.property).eq_zero⟩
  intro s hs
  exact congrArg (fun q : C(U, ℂ × ℂ) => (q ⟨s,hs⟩).2) (hF.trans hG.symm)

/-- Distinct initial roots give disjoint global root branches. -/
theorem global_root_branches_ne {n : ℕ} (hn : 0 < n)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hregular : ∀ s ∈ U, IsRegularRootParameter n s)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfr : ∀ s ∈ U, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ U, (H n s).IsRoot (g s))
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h₀ : f s₀ ≠ g s₀) :
    ∀ s ∈ U, f s ≠ g s := by
  intro s hs he
  exact h₀ (global_root_branch_unique hn hUo hUc hregular hf hg hfr hgr hs he hs₀)

/-- A continuous logarithm of a holomorphic function is holomorphic.  The
continuity chooses the local inverse of the exponential; no assertion about
the principal logarithm away from its slit domain is used. -/
theorem analyticOnNhd_of_continuous_log {U : Set ℂ} (hUo : IsOpen U)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : AnalyticOnNhd ℂ g U)
    (he : EqOn (Complex.exp ∘ f) g U) : AnalyticOnNhd ℂ f U := by
  change ∀ s ∈ U, Complex.exp (f s) = g s at he
  intro s hs
  have hgs : g s ≠ 0 := by
    rw [← he s hs]
    exact Complex.exp_ne_zero _
  have ha : AnalyticAt ℂ (fun t => f s + Complex.log (g t / g s)) s :=
    analyticAt_const.add ((hg s hs).div_const.clog (by simp [hgs]))
  have hc : ContinuousAt (fun t => (f t - f s).im) s :=
    Complex.continuous_im.continuousAt.comp
      ((hf.continuousAt (hUo.mem_nhds hs)).sub continuousAt_const)
  have hnear : ∀ᶠ t in 𝓝 s,
      -Real.pi < (f t - f s).im ∧ (f t - f s).im < Real.pi := by
    exact hc.tendsto.eventually (isOpen_Ioo.mem_nhds (by simpa using
      (show -Real.pi < (0 : ℝ) ∧ 0 < Real.pi from
        ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩)))
  apply ha.congr
  filter_upwards [hUo.mem_nhds hs, hnear] with t ht hti
  have hr : g t / g s = Complex.exp (f t - f s) := by
    rw [Complex.exp_sub, he t ht, he s hs]
  rw [hr, Complex.log_exp hti.1 hti.2.le]
  abel

/-- Holomorphic root branches admit holomorphic logarithms, with any
prescribed compatible logarithm at the base point. -/
theorem exists_global_analytic_root_log {n : ℕ} (hn : 0 < n)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hregular : ∀ s ∈ U, IsRegularRootParameter n s)
    {s₀ z₀ w₀ : ℂ} (hs₀ : s₀ ∈ U) (hz₀ : (H n s₀).IsRoot z₀)
    (hw₀ : Complex.exp w₀ = z₀) :
    ∃ f L : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ AnalyticOnNhd ℂ L U ∧
      f s₀ = z₀ ∧ L s₀ = w₀ ∧
      ∀ s ∈ U, (H n s).IsRoot (f s) ∧ f s ≠ 0 ∧ Complex.exp (L s) = f s := by
  obtain ⟨f, hfa, hf₀, hfr⟩ :=
    exists_global_analytic_root_branch hn hUo hUc hregular hs₀ hz₀
  have h0 : 0 ∉ f '' U := by
    rintro ⟨s, hs, hfs⟩
    exact (hfr s hs).2 hfs
  obtain ⟨L, hLc, hLe⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hfa.continuousOn h0
  have hLa := analyticOnNhd_of_continuous_log hUo hLc hfa hLe
  change ∀ s ∈ U, Complex.exp (L s) = f s at hLe
  refine ⟨f, fun s => L s - L s₀ + w₀, hfa, ?_, hf₀, by simp, ?_⟩
  · exact (hLa.sub analyticOnNhd_const).add analyticOnNhd_const
  · intro s hs
    refine ⟨(hfr s hs).1, (hfr s hs).2, ?_⟩
    rw [Complex.exp_add, Complex.exp_sub, hLe s hs, hLe s₀ hs₀, hw₀, hf₀]
    exact div_mul_cancel₀ _ (hf₀ ▸ (hfr s₀ hs₀).2)

/-- Every parameter in the slit plane avoids all singular fibers. -/
theorem isRegularRootParameter_of_mem_slitPlane (n : ℕ) {s : ℂ}
    (hs : s ∈ Complex.slitPlane) : IsRegularRootParameter n s := by
  rcases Complex.mem_slitPlane_iff.mp hs with hr | hi
  · intro j _ he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact isRegularRootParameter_of_im_ne_zero n hi

/-- The slit plane is a simply connected domain containing the positive
axis and both open half-planes. -/
theorem isSimplyConnected_slitPlane : IsSimplyConnected Complex.slitPlane := by
  have := Complex.starConvex_one_slitPlane.contractibleSpace
    (show Complex.slitPlane.Nonempty from ⟨1, Complex.one_mem_slitPlane⟩)
  exact SimplyConnectedSpace.ofContractible Complex.slitPlane

/-- Each root at any positive parameter belongs to a holomorphic root branch
and a compatible holomorphic logarithm on the entire slit parameter plane. -/
theorem exists_analytic_root_log_on_slitPlane {n : ℕ} (hn : 0 < n)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {z₀ w₀ : ℂ}
    (hz₀ : (H n (s₀ : ℂ)).IsRoot z₀) (hw₀ : Complex.exp w₀ = z₀) :
    ∃ f L : ℂ → ℂ, AnalyticOnNhd ℂ f Complex.slitPlane ∧
      AnalyticOnNhd ℂ L Complex.slitPlane ∧ f s₀ = z₀ ∧ L s₀ = w₀ ∧
      ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧ f s ≠ 0 ∧
        Complex.exp (L s) = f s :=
  exists_global_analytic_root_log hn Complex.isOpen_slitPlane
    isSimplyConnected_slitPlane (fun _ hs => isRegularRootParameter_of_mem_slitPlane n hs)
    (Complex.ofReal_mem_slitPlane.mpr hs₀) hz₀ hw₀

end Laguerre
