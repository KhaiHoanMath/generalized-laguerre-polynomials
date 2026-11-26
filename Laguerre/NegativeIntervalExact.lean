import Laguerre.RootRepRealContinuation
import Laguerre.NegativeIntervals

/-!
# Exact positive-root counts between negative integers

For `m ≤ n` and `-m < s < 1-m`, the polynomial `H n s` has exactly
`m` positive real roots, counted with multiplicity. Regularity throughout
the interval also supplies simplicity from the existing discriminant theorem.

The positive simple residual roots at `s = -m` persist simultaneously
at a nearby real parameter. Each then extends through the convex vertical
strip by the actual Laguerre root covering. Realness, positivity, and
pairwise distinction are preserved by uniqueness of continuation. This
gives the lower bound, and the previously proved Descartes bound gives
equality. The constant-polynomial and empty-family cases are included.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset
open scoped Classical

/-- Distinct positive real roots supply a lower bound for the positive-root
multiset count, without any separability assumption. -/
theorem card_le_positive_root_count {ι : Type*} [Fintype ι]
    (P : ℝ[X]) (hP : P ≠ 0) (f : ι → ℝ) (hf : Function.Injective f)
    (hpos : ∀ i, 0 < f i) (hroot : ∀ i, P.IsRoot (f i)) :
    Fintype.card ι ≤ P.roots.countP (0 < ·) := by
  let S : Finset ℝ := Finset.univ.image f
  have hcard : S.card = Fintype.card ι := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  rw [← hcard, Multiset.countP_eq_card_filter]
  apply Multiset.card_le_card
  apply Finset.val_le_iff_val_subset.mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hP).mpr (hroot i),hpos i⟩

/-- The negative integral residual roots can be enumerated by `Fin m`,
with injectivity, positivity, and the actual complex polynomial equation. -/
theorem negative_fiber_residual_enumeration (n m : ℕ) (hm : m ≤ n) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧
      ∀ i, (H m (-(n:ℂ))).IsRoot (z i) ∧ (z i).im = 0 ∧ 0 < (z i).re := by
  obtain ⟨hnd,hcard,hpos⟩ := negative_fiber_residual_roots n m hm
  let S := (H m (-(n:ℂ))).roots.toFinset
  have hS : Fintype.card S = m := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_of_nodup hnd).trans hcard
  let e : S ≃ Fin m := Fintype.equivFinOfCardEq hS
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro i
    have hi : (e.symm i).val ∈ (H m (-(n:ℂ))).roots :=
      Multiset.mem_toFinset.mp (e.symm i).property
    exact ⟨(Polynomial.mem_roots (monic_H _ _).ne_zero).mp hi,hpos _ hi⟩

/-- A distinct positive real root family transports throughout an open
interval between consecutive negative integral parameters. -/
theorem positive_root_family_transport_negative_interval {ι : Type*}
    {n m : ℕ} (hn : 0 < n) {s₀ s : ℝ}
    (hs₀ : s₀ ∈ Set.Ioo (-(m:ℝ)) (1-(m:ℝ)))
    (hs : s ∈ Set.Ioo (-(m:ℝ)) (1-(m:ℝ)))
    (z : ι → ℂ) (hz : Function.Injective z)
    (hroot : ∀ i, (H n (s₀:ℂ)).IsRoot (z i))
    (hreal : ∀ i, (z i).im = 0) (hpos : ∀ i, 0 < (z i).re) :
    ∃ r : ι → ℝ, Function.Injective r ∧
      ∀ i, (H n s).IsRoot (r i) ∧ 0 < r i := by
  let I : Set ℝ := Set.Ioo (-(m:ℝ)) (1-(m:ℝ))
  let U : Set ℂ := Complex.re ⁻¹' I
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUconv : Convex ℝ U :=
    (convex_halfSpace_re_gt (-(m:ℝ))).inter
      (convex_halfSpace_re_lt (1-(m:ℝ)))
  have hbase : (s₀:ℂ) ∈ U := hs₀
  have htarget : (s:ℂ) ∈ U := hs
  have hUc : IsSimplyConnected U := by
    have := hUconv.contractibleSpace ⟨s₀,hbase⟩
    exact SimplyConnectedSpace.ofContractible U
  have hregular : ∀ t ∈ U, IsRegularRootParameter n t := by
    intro t ht j hj he
    have hre : t.re+(j:ℝ) = 0 := by simpa using congrArg Complex.re he
    change -(m:ℝ)<t.re ∧ t.re<1-(m:ℝ) at ht
    by_cases hjm : j < m
    · have hcast : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm
      linarith [ht.2]
    · have hcast : (m:ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hjm)
      linarith [ht.1]
  choose f hfa hfbase hfroot using
    (fun i => exists_global_analytic_root_branch hn hUo hUc hregular hbase (hroot i))
  have hpositive (i : ι) : (f i (s:ℂ)).im = 0 ∧ 0 < (f i (s:ℂ)).re := by
    apply continuousOn_real_root_branch_positive hn isPreconnected_Ioo
      (fun t ht => isRegularRootParameter_of_negative_interval n m ht.1 ht.2)
      ((hfa i).continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun t ht => ht))
      (fun t ht => (hfroot i t ht).1) hs₀
    · simpa only [Function.comp_apply,hfbase i] using hreal i
    · simpa only [Function.comp_apply,hfbase i] using hpos i
    · exact hs
  refine ⟨fun i => (f i (s:ℂ)).re, ?_, ?_⟩
  · intro i j hij
    apply hz
    by_contra hne
    have hinit : f i (s₀:ℂ) ≠ f j (s₀:ℂ) := by simpa only [hfbase] using hne
    have hne' := global_root_branches_ne hn hUo hUc hregular
      (hfa i).continuousOn (hfa j).continuousOn
      (fun t ht => (hfroot i t ht).1) (fun t ht => (hfroot j t ht).1)
      hbase hinit (s:ℂ) htarget
    apply hne'
    exact Complex.ext hij ((hpositive i).1.trans (hpositive j).1.symm)
  · intro i
    refine ⟨?_,(hpositive i).2⟩
    apply Polynomial.IsRoot.of_map (f := Complex.ofRealHom) _ Complex.ofReal_injective
    rw [map_H]
    have heq : ((f i (s:ℂ)).re:ℂ) = f i (s:ℂ) :=
      Complex.ext rfl (by simpa using (hpositive i).1.symm)
    change (H n (s:ℂ)).IsRoot (((f i (s:ℂ)).re:ℂ))
    rw [heq]
    exact (hfroot i (s:ℂ) htarget).1

end Laguerre

namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology Classical

/-- A positive simple root persists as a positive real root for nearby
real parameters, including at a singular parameter of the other roots. -/
theorem exists_local_positive_root_germ {n : ℕ} {s : ℝ} {z : ℂ}
    (hz : (H n (s:ℂ)).IsRoot z) (hreal : z.im = 0) (hpos : 0 < z.re) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (s:ℂ) ∧ f (s:ℂ) = z ∧
      ∀ᶠ t : ℝ in 𝓝 s,
        (H n (t:ℂ)).IsRoot (f (t:ℂ)) ∧ (f (t:ℂ)).im = 0 ∧ 0 < (f (t:ℂ)).re := by
  have hz0 : z ≠ 0 := fun he => hpos.ne' (congrArg Complex.re he)
  obtain ⟨f,hfa,hf0,hfr,hgu⟩ := analytic_root_branch_of_simple hz
    (derivative_ne_zero_at_nonzero_root n (s:ℂ) hz0 hz)
  have hfc : ContinuousAt (fun t : ℝ => f (t:ℂ)) s :=
    hfa.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hzc : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr hreal
  have htp : Tendsto (fun t : ℝ => ((t:ℂ),starRingEnd ℂ (f (t:ℂ))))
      (𝓝 s) (𝓝 ((s:ℂ),z)) := by
    simpa only [Function.comp_def,hf0,hzc] using! (Complex.continuous_ofReal.continuousAt.prodMk
      (Complex.continuous_conj.continuousAt.comp hfc)).tendsto
  have ht := Complex.continuous_ofReal.tendsto s
  have hpositive : ∀ᶠ t : ℝ in 𝓝 s, 0 < (f (t:ℂ)).re :=
    (Complex.continuous_re.continuousAt.comp hfc).tendsto.eventually
      (Ioi_mem_nhds (by simpa only [Function.comp_def,hf0] using hpos))
  refine ⟨f,hfa,hf0,?_⟩
  filter_upwards [ht.eventually hfr,htp.eventually hgu,hpositive] with t hrt hut hpt
  refine ⟨hrt,?_,hpt⟩
  exact Complex.conj_eq_iff_im.mp (hut.mp (conjugate_root_of_real_parameter hrt))

/-- A finite family of distinct positive roots persists simultaneously
just to the right of its parameter. -/
theorem exists_nearby_positive_root_family {ι : Type*} [Fintype ι] {n : ℕ}
    {s : ℝ} (z : ι → ℂ) (hinj : Function.Injective z)
    (hz : ∀ i, (H n (s:ℂ)).IsRoot (z i) ∧ (z i).im = 0 ∧ 0 < (z i).re)
    {b : ℝ} (hsb : s < b) :
    ∃ t : ℝ, s < t ∧ t < b ∧ ∃ w : ι → ℂ, Function.Injective w ∧
      ∀ i, (H n (t:ℂ)).IsRoot (w i) ∧ (w i).im = 0 ∧ 0 < (w i).re := by
  choose f hfa hf0 hfr using fun i => exists_local_positive_root_germ
    (hz i).1 (hz i).2.1 (hz i).2.2
  have hrall : ∀ᶠ t : ℝ in 𝓝 s, ∀ i,
      (H n (t:ℂ)).IsRoot (f i (t:ℂ)) ∧ (f i (t:ℂ)).im=0 ∧ 0<(f i (t:ℂ)).re :=
    Filter.eventually_all.mpr hfr
  have hne (i j : ι) : ∀ᶠ t : ℝ in 𝓝 s, i ≠ j → f i (t:ℂ) ≠ f j (t:ℂ) := by
    by_cases hij : i=j
    · subst j
      exact Filter.Eventually.of_forall (fun _ h => (h rfl).elim)
    · have h₁ : ContinuousAt (fun t : ℝ => f i (t:ℂ)) s :=
        (hfa i).continuousAt.comp Complex.continuous_ofReal.continuousAt
      have h₂ : ContinuousAt (fun t : ℝ => f j (t:ℂ)) s :=
        (hfa j).continuousAt.comp Complex.continuous_ofReal.continuousAt
      have hbase : f i (s:ℂ) ≠ f j (s:ℂ) := by
        rw [hf0 i,hf0 j]
        exact fun h => hij (hinj h)
      exact ((h₁.ne_iff_eventually_ne h₂).mp hbase).mono (fun _ ht _ => ht)
  have hinjall : ∀ᶠ t : ℝ in 𝓝 s, Function.Injective (fun i => f i (t:ℂ)) := by
    have hh : ∀ᶠ t : ℝ in 𝓝 s, ∀ i j, i ≠ j → f i (t:ℂ) ≠ f j (t:ℂ) :=
      Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hne i))
    exact hh.mono (fun t ht i j he => by_contra fun hij => ht i j hij he)
  have hhi : ∀ᶠ t : ℝ in 𝓝 s, t < b := Iio_mem_nhds hsb
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] s,
      t < b ∧ Function.Injective (fun i => f i (t:ℂ)) ∧
        ∀ i, (H n (t:ℂ)).IsRoot (f i (t:ℂ)) ∧ (f i (t:ℂ)).im=0 ∧ 0<(f i (t:ℂ)).re :=
    (hhi.and (hinjall.and hrall)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,htt⟩ := (hevent.and self_mem_nhdsWithin).exists
  exact ⟨t,htt,ht.1,fun i => f i (t:ℂ),ht.2.1,ht.2.2⟩

end Laguerre

namespace Laguerre
open Polynomial Complex Set

/-- The positive residual roots at a negative integral fiber persist
simultaneously at one regular real parameter immediately to its right. -/
theorem exists_negative_interval_positive_root_family_base (n m : ℕ) (hm : m ≤ n) :
    ∃ s₀ : ℝ, s₀ ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)) ∧
      ∃ z : Fin m → ℂ, Function.Injective z ∧
        ∀ i, (H n (s₀:ℂ)).IsRoot (z i) ∧ (z i).im=0 ∧ 0<(z i).re := by
  obtain ⟨z,hzinj,hz⟩ := negative_fiber_residual_enumeration n m hm
  have hfull (i : Fin m) : (H n ((-(m:ℝ)):ℂ)).IsRoot (z i) ∧
      (z i).im=0 ∧ 0<(z i).re := by
    refine ⟨?_,(hz i).2⟩
    have hroot : (H n (-(m:ℂ))).IsRoot (z i) := by
      rw [Polynomial.IsRoot.def,H_negative_fiber n m hm,eval_mul]
      simp only [(hz i).1.eq_zero,mul_zero]
    simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using hroot
  obtain ⟨s₀,hlo,hhi,w,hwinj,hw⟩ := exists_nearby_positive_root_family (n := n) (s := -(m:ℝ)) (b := 1-(m:ℝ))
    z hzinj (by intro i; simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using hfull i)
    (show -(m:ℝ)<1-(m:ℝ) by linarith)
  exact ⟨s₀,⟨hlo,hhi⟩,w,hwinj,hw⟩

/-- Between consecutive negative integral parameters, the number of
positive real roots is exactly the interval index, counted with multiplicity. -/
theorem positive_root_count_eq_negative_interval {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hlo : -(m:ℝ)<s) (hhi : s<1-(m:ℝ)) :
    (H n s).roots.countP (0<·) = m := by
  apply le_antisymm (positive_root_count_le_negative_interval hm hlo hhi)
  by_cases hn : n=0
  · subst n
    have hm0 : m=0 := by omega
    simp [hm0]
  have hn0 : 0<n := Nat.pos_of_ne_zero hn
  obtain ⟨s₀,hs₀,z,hzinj,hz⟩ := exists_negative_interval_positive_root_family_base n m hm
  obtain ⟨r,hrinj,hr⟩ := positive_root_family_transport_negative_interval hn0 hs₀
    (show s∈Ioo (-(m:ℝ)) (1-(m:ℝ)) from ⟨hlo,hhi⟩) z hzinj
    (fun i => (hz i).1) (fun i => (hz i).2.1) (fun i => (hz i).2.2)
  have hc := card_le_positive_root_count (H n s) (monic_H n s).ne_zero r hrinj
    (fun i => (hr i).2) (fun i => (hr i).1)
  simpa only [Fintype.card_fin] using hc

end Laguerre
