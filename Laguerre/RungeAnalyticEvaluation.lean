import Laguerre.RungeAnalyticLaurent

/-!
# Evaluation of formal Laurent identities as analytic germs

`Represents x f` records a convergent local realization of a formal
Laurent series. The relation is closed under ring operations and detects
equality of punctured germs. Thus a formal polynomial identity yields
an identity of the actual local branch values.
-/

noncomputable section
namespace Laguerre.RungeAnalytic

open Filter Polynomial
open scoped Topology PowerSeries LaurentSeries

/-- A function represents a Laurent series if multiplication by a finite
power of the local parameter gives an actual analytic Taylor numerator. -/
def Represents (x : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (g : analyticAtZero),
    x * taylorHom AnalyticTaylor.identity ^ m = taylorHom g ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z * z ^ m = g.val z

theorem represents_analytic (f : analyticAtZero) : Represents (taylorHom f) f.val := by
  refine ⟨0, f, by simp, ?_⟩
  exact Filter.Eventually.of_forall (by simp)

theorem represents_const (c : ℂ) :
    Represents (HahnSeries.single (0 : ℤ) c) (fun _ => c) := by
  rw [← taylor_constant]
  exact represents_analytic (AnalyticTaylor.constant c)

theorem represents_identity :
    Represents (HahnSeries.single (1 : ℤ) (1 : ℂ)) id := by
  rw [← taylor_identity]
  exact represents_analytic AnalyticTaylor.identity

theorem represents_inverse_square :
    Represents (HahnSeries.single (-2 : ℤ) (1 : ℂ)) (fun z => z⁻¹ ^ 2) := by
  refine ⟨2, 1, ?_, ?_⟩
  · simp [taylor_identity, HahnSeries.single_pow, HahnSeries.single_mul_single]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    change z⁻¹ ^ 2 * z ^ 2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]

theorem exists_represents {x : ℂ⸨X⸩} (hx : x ∈ convergentLaurent) :
    ∃ f : ℂ → ℂ, Represents x f := by
  obtain ⟨m, g, he⟩ := exists_analytic_numerator hx
  refine ⟨fun z => g.val z / z ^ m, m, g, ?_, ?_⟩
  · rw [he, taylor_identity, HahnSeries.single_pow]
    simp only [nsmul_eq_mul, mul_one, one_pow]
    rw [mul_right_comm, HahnSeries.single_mul_single]
    simp
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_mul_cancel₀ _ (pow_ne_zero m (show z ≠ 0 from hz))

namespace Represents

theorem congr {x : ℂ⸨X⸩} {f g : ℂ → ℂ} (hf : Represents x f)
    (hfg : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : Represents x g := by
  obtain ⟨m, a, ha, hf⟩ := hf
  refine ⟨m, a, ha, ?_⟩
  filter_upwards [hf, hfg] with z hz hfg
  rwa [← hfg]

theorem add {x y : ℂ⸨X⸩} {f g : ℂ → ℂ}
    (hf : Represents x f) (hg : Represents y g) : Represents (x + y) (f + g) := by
  obtain ⟨m, a, ha, hf⟩ := hf
  obtain ⟨n, b, hb, hg⟩ := hg
  refine ⟨m + n, a * AnalyticTaylor.identity ^ n + b * AnalyticTaylor.identity ^ m, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb, pow_add]
    ring
  · filter_upwards [hf, hg] with z hf hg
    change (f z + g z) * z ^ (m + n) = a.val z * z ^ n + b.val z * z ^ m
    rw [pow_add, ← hf, ← hg]
    ring

theorem mul {x y : ℂ⸨X⸩} {f g : ℂ → ℂ}
    (hf : Represents x f) (hg : Represents y g) : Represents (x * y) (f * g) := by
  obtain ⟨m, a, ha, hf⟩ := hf
  obtain ⟨n, b, hb, hg⟩ := hg
  refine ⟨m + n, a * b, ?_, ?_⟩
  · rw [map_mul, ← ha, ← hb, pow_add]
    ring
  · filter_upwards [hf, hg] with z hf hg
    change (f z * g z) * z ^ (m + n) = a.val z * b.val z
    rw [pow_add, ← hf, ← hg]
    ring

theorem neg {x : ℂ⸨X⸩} {f : ℂ → ℂ} (hf : Represents x f) :
    Represents (-x) (-f) := by
  obtain ⟨m, a, ha, hf⟩ := hf
  refine ⟨m, -a, ?_, ?_⟩
  · rw [map_neg, ← ha]
    ring
  · filter_upwards [hf] with z hz
    change -f z * z ^ m = -a.val z
    rw [neg_mul, hz]

theorem sub {x y : ℂ⸨X⸩} {f g : ℂ → ℂ}
    (hf : Represents x f) (hg : Represents y g) : Represents (x - y) (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow {x : ℂ⸨X⸩} {f : ℂ → ℂ} (hf : Represents x f) (m : ℕ) :
    Represents (x ^ m) (f ^ m) := by
  induction m with
  | zero => simpa using represents_analytic (1 : analyticAtZero)
  | succ m ih => simpa only [pow_succ] using ih.mul hf

/-- A represented formal zero is the zero function on a punctured
neighborhood. -/
theorem zero {f : ℂ → ℂ} (hf : Represents 0 f) :
    f =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
  obtain ⟨m, a, ha, hf⟩ := hf
  have ha0 : taylorHom a = 0 := by simpa using ha.symm
  have hg : a.val =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
    ((taylor_eq_zero_iff a).mp ha0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hf, hg, self_mem_nhdsWithin] with z hz hz0 hne
  exact (mul_eq_zero.mp (hz.trans hz0)).resolve_right
    (pow_ne_zero m (show z ≠ 0 from hne))

/-- Two representations of the same formal Laurent series agree as
actual punctured germs. -/
theorem eventuallyEq {x : ℂ⸨X⸩} {f g : ℂ → ℂ}
    (hf : Represents x f) (hg : Represents x g) : f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  have h := hf.sub hg
  rw [sub_self] at h
  filter_upwards [h.zero] with z hz
  exact sub_eq_zero.mp hz

/-- Polynomial evaluation respects actual local realization. -/
theorem eval₂ {R : Type*} [CommRing R] (c : R →+* ℂ⸨X⸩)
    (a : R →+* (ℂ → ℂ)) (hca : ∀ r, Represents (c r) (a r))
    {x : ℂ⸨X⸩} {f : ℂ → ℂ} (hf : Represents x f) (P : R[X]) :
    Represents (P.eval₂ c x) (P.eval₂ a f) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hQ
  | monomial k r =>
    simpa only [Polynomial.eval₂_monomial] using (hca r).mul (hf.pow k)

/-- Positive Laurent order makes every represented branch tend to zero. -/
theorem tendsto_zero_of_valuation_lt_one {x : ℂ⸨X⸩} {f : ℂ → ℂ}
    (hf : Represents x f) (hx : x ∈ convergentLaurent)
    (hv : Valued.v x < (1 : WithZero (Multiplicative ℤ))) :
    Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨g, rfl, hg0⟩ := exists_analytic_zero_of_valuation_lt_one hx hv
  have hfg := hf.eventuallyEq (represents_analytic g)
  apply Tendsto.congr' hfg.symm
  have ht : Tendsto g.val (𝓝[≠] (0 : ℂ)) (𝓝 (g.val 0)) :=
    g.property.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [hg0] using ht

end Represents
end Laguerre.RungeAnalytic
