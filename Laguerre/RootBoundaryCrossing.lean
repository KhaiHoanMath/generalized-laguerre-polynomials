import Laguerre.RootRepSingular
import Laguerre.NegativeIntervalExact
import Laguerre.RootBoundaryRootLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Complete local root systems at the singular fibers

The ramified implicit germs at `-m` and the analytic nonzero residual
roots together give all `n` roots at every sufficiently small nonzero
ramified parameter. This makes the local crossing construction exhaustive,
so it can be applied to a prescribed global branch.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology Classical

/-- Enumeration of the simple roots of the limiting crossing equation. -/
theorem boundary_crossing_root_enumeration {n m : ℕ} (hm : m<n) :
    ∃ w : Fin (n-m) → ℂ, Function.Injective w ∧
      ∀ i, (w i)^(n-m)=-(crossingConstant n m:ℂ) := by
  obtain ⟨hnd,hcard⟩ := crossingScaling_zero_roots hm
  let S := (crossingScaling n m 0).roots.toFinset
  have hS : Fintype.card S=n-m := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_of_nodup hnd).trans hcard
  let e : S ≃ Fin (n-m) := Fintype.equivFinOfCardEq hS
  refine ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,?_⟩
  intro i
  apply (crossingScaling_zero_isRoot_iff hm _).mp
  exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e.symm i).property)

private theorem eventually_injective_crossing_family {ι : Type*} [Finite ι]
    {f : ι → ℂ → ℂ} (hf : ∀ i, ContinuousAt (f i) 0)
    (hinj : Function.Injective (fun i => f i 0)) :
    ∀ᶠ ρ in 𝓝 (0:ℂ), Function.Injective (fun i => f i ρ) := by
  have hne (i j : ι) : ∀ᶠ ρ in 𝓝 (0:ℂ), i≠j → f i ρ≠f j ρ := by
    by_cases hij : i=j
    · subst j
      exact Filter.Eventually.of_forall (fun _ h => (h rfl).elim)
    · exact ((hf i).ne_iff_eventually_ne (hf j)).mp
        (fun h => hij (hinj h)) |>.mono (fun _ h _ => h)
  have h := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hne i))
  exact h.mono (fun ρ hρ i j he => by_contra fun hij => hρ i j hij he)

/-- A family of distinct roots whose cardinality equals the degree is
exhaustive. -/
theorem root_eq_member_of_full_family {ι : Type*} [Fintype ι] (P : ℂ[X])
    (hP : P≠0) (x : ι → ℂ) (hx : Function.Injective x)
    (hr : ∀ i, P.IsRoot (x i)) (hcard : Fintype.card ι=P.natDegree)
    {z : ℂ} (hz : P.IsRoot z) : ∃ i, z=x i := by
  let S : Finset ℂ := Finset.univ.image x
  have hScard : S.card=P.natDegree := by
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ,hcard]
  have hroots : P.roots=S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero _ hScard.ge hP
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact (hr i).eq_zero
  have hzmem := (Polynomial.mem_roots hP).mpr hz
  rw [hroots] at hzmem
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hzmem
  exact ⟨i,he.symm⟩

/-- Near each singular parameter, the `n-m` ramified zero germs and
`m` nonzero analytic residual germs form a complete, pairwise distinct
root system at every sufficiently small nonzero complex ramified parameter. -/
theorem exists_complete_singular_root_germs {n m : ℕ} (hm : m<n) :
    ∃ w : Fin (n-m) → ℂ, ∃ f : Fin (n-m) → ℂ → ℂ,
      ∃ z : Fin m → ℂ, ∃ g : Fin m → ℂ → ℂ,
      Function.Injective w ∧ Function.Injective z ∧
      (∀ i, (w i)^(n-m)=-(crossingConstant n m:ℂ) ∧
        AnalyticAt ℂ (f i) 0 ∧ f i 0=w i) ∧
      (∀ j, AnalyticAt ℂ (g j) 0 ∧ g j 0=z j ∧ (z j).im=0 ∧ 0<(z j).re) ∧
      ∀ᶠ ρ in 𝓝[≠] (0:ℂ),
        (∀ i, (H n (ρ^(n-m)-(m:ℂ))).IsRoot (ρ*f i ρ)) ∧
        (∀ j, (H n (ρ^(n-m)-(m:ℂ))).IsRoot (g j ρ)) ∧
        Function.Injective (Sum.elim (fun i => ρ*f i ρ) (fun j => g j ρ)) ∧
        ∀ x : ℂ, (H n (ρ^(n-m)-(m:ℂ))).IsRoot x ↔
          (∃ i, x=ρ*f i ρ) ∨ ∃ j, x=g j ρ := by
  obtain ⟨w,hwinj,hw⟩ := boundary_crossing_root_enumeration hm
  choose f hfa hf0 hfnz hfr _ using fun i => exists_analytic_singular_root_germ hm
    ((crossingScaling_zero_isRoot_iff hm _).mpr (hw i))
  obtain ⟨z,hzinj,hz⟩ := negative_fiber_residual_enumeration n m hm.le
  have hzr (j : Fin m) : (H n (-(m:ℂ))).IsRoot (z j) := by
    rw [Polynomial.IsRoot.def,H_negative_fiber n m hm.le,eval_mul]
    simp only [(hz j).1.eq_zero,mul_zero]
  have hznz (j : Fin m) : z j≠0 := by
    intro he
    have hp := (hz j).2.2
    simp [he] at hp
  choose G hGa hG0 hGr _ using fun j => analytic_root_branch_of_simple (hzr j)
    (derivative_ne_zero_at_nonzero_root n (-(m:ℂ)) (hznz j) (hzr j))
  let g : Fin m → ℂ → ℂ := fun j ρ => G j (ρ^(n-m)-(m:ℂ))
  have hN : n-m≠0 := by omega
  have hga (j : Fin m) : AnalyticAt ℂ (g j) 0 := by
    exact (hGa j).comp_of_eq ((analyticAt_id.pow (n-m)).sub analyticAt_const) (by simp [hN])
  have hg0 (j : Fin m) : g j 0=z j := by simp [g,hN,hG0]
  have hgr (j : Fin m) : ∀ᶠ ρ in 𝓝 (0:ℂ),
      (H n (ρ^(n-m)-(m:ℂ))).IsRoot (g j ρ) := by
    have hparam : Tendsto (fun ρ : ℂ => ρ^(n-m)-(m:ℂ)) (𝓝 0) (𝓝 (-(m:ℂ))) := by
      simpa [hN] using! ((continuous_id.pow (n-m)).sub continuous_const).tendsto (0:ℂ)
    exact hparam.eventually (hGr j)
  have hfinj : ∀ᶠ ρ in 𝓝 (0:ℂ), Function.Injective (fun i => f i ρ) :=
    eventually_injective_crossing_family (fun i => (hfa i).continuousAt)
      (by intro i j he; apply hwinj; simpa only [hf0] using he)
  have hginj : ∀ᶠ ρ in 𝓝 (0:ℂ), Function.Injective (fun j => g j ρ) :=
    eventually_injective_crossing_family (fun j => (hga j).continuousAt)
      (by intro i j he; apply hzinj; simpa only [hg0] using he)
  have hcross (i : Fin (n-m)) (j : Fin m) :
      ∀ᶠ ρ in 𝓝 (0:ℂ), ρ*f i ρ≠g j ρ := by
    exact ((continuousAt_id.mul (hfa i).continuousAt).ne_iff_eventually_ne
      (hga j).continuousAt).mp (by simpa only [Pi.mul_apply,id_eq,zero_mul,hg0] using (hznz j).symm)
  have hcrossall : ∀ᶠ ρ in 𝓝 (0:ℂ), ∀ i j, ρ*f i ρ≠g j ρ :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hcross i))
  refine ⟨w,f,z,g,hwinj,hzinj,fun i => ⟨hw i,hfa i,hf0 i⟩,
    fun j => ⟨hga j,hg0 j,(hz j).2⟩,?_⟩
  filter_upwards [(Filter.eventually_all.mpr hfr).filter_mono nhdsWithin_le_nhds,
    (Filter.eventually_all.mpr hgr).filter_mono nhdsWithin_le_nhds,
    hfinj.filter_mono nhdsWithin_le_nhds,hginj.filter_mono nhdsWithin_le_nhds,
    hcrossall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with ρ hρr hρg hρi hρj hρc hρ0
  have hρnz : ρ≠0 := hρ0
  let X : Sum (Fin (n-m)) (Fin m) → ℂ := Sum.elim (fun i => ρ*f i ρ) (fun j => g j ρ)
  have hXi : Function.Injective X := by
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hρi (mul_left_cancel₀ hρnz he))
      | inr j => exact False.elim (hρc i j he)
    | inr i =>
      cases j with
      | inl j => exact False.elim (hρc j i he.symm)
      | inr j => exact congrArg Sum.inr (hρj he)
  refine ⟨hρr,hρg,hXi,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := root_eq_member_of_full_family (H n (ρ^(n-m)-(m:ℂ)))
      (monic_H n _).ne_zero X hXi (fun i => by cases i with
        | inl i => exact hρr i
        | inr j => exact hρg j)
      (by simp only [Fintype.card_sum,Fintype.card_fin,natDegree_H]; omega) hx
    cases i with
    | inl i => exact Or.inl ⟨i,hi⟩
    | inr j => exact Or.inr ⟨j,hi⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact hρr i
    · exact hρg j

end Laguerre
