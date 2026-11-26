import Laguerre.UniformArithmeticPrimes
import Laguerre.ParameterCap
import Laguerre.PadeBudget
import Laguerre.Uniformity

/-!
# The tangent factor-degree bound

For every positive integral parameter in the range of Lemma 3.15, the
Padé tangent inequality forces a lower bound on the degree of every
nonconstant rational factor. The proof uses only the upper root annulus
and the elementary factorial estimates for the prime support of its
constant term.
-/

namespace Laguerre
open Polynomial Finset Real

/-- The upper annulus controls the absolute constant coefficient of any
monic rational divisor, including the entire polynomial. -/
theorem factor_log_constant_le {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    {f : ℚ[X]} (hf : f.Monic) (hd : f ∣ H n (s:ℚ)) :
    Real.log (f.coeff 0).num.natAbs ≤ f.natDegree * Real.log ((s:ℝ)+n) := by
  obtain ⟨g,gm,gd,rfl⟩ := integral_lift_of_factor hf hd
  let φ := Int.castRingHom ℂ
  let F := g.map φ
  have fm : F.Monic := gm.map _
  have fs : F.Splits := IsAlgClosed.splits _
  have hcard : F.roots.card = g.natDegree :=
    fs.natDegree_eq_card_roots.symm.trans (gm.natDegree_map _)
  have hr (z : ℂ) (hz : z ∈ F.roots) : ‖z‖ ≤ (s : ℝ)+n := by
    have h := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd φ gd) ((mem_roots fm.ne_zero).mp hz)
    have hzH : (H n ((s:ℝ):ℂ)).IsRoot z := by simpa [φ] using h
    linarith [(root_annulus n hn (s:ℝ) (by exact_mod_cast hs) hzH).2]
  let v := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hK : (F.roots.map fun x => ‖x‖).prod = ((g.coeff 0).natAbs:ℝ) := by
    have he := congrArg v (fs.eval_eq_prod_roots_of_monic fm 0)
    rw [map_multiset_prod] at he
    simpa [F,φ, ← coeff_zero_eq_eval_zero, Multiset.map_map, Function.comp_def,
      v, IsAbsoluteValue.toAbsoluteValue, Complex.norm_intCast, Nat.cast_natAbs] using he.symm
  have hprod := Multiset.prod_map_le_prod_map₀ (s := F.roots) (fun x => ‖x‖)
    (fun _ => (s:ℝ)+n) (fun _ _ => norm_nonneg _) hr
  rw [hK,Multiset.map_const',Multiset.prod_replicate,hcard] at hprod
  rw [coeff_map,gm.natDegree_map]
  change Real.log (((g.coeff 0 : ℤ) : ℚ).num.natAbs : ℝ) ≤ _
  simp only [Rat.num_intCast]
  by_cases hz : g.coeff 0 = 0
  · simp only [hz,Int.natAbs_zero,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by
      have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
      have hn' : (0:ℝ) ≤ n := by positivity
      linarith))
  · have hh := Real.log_le_log (show (0:ℝ) < (g.coeff 0).natAbs by
        exact_mod_cast Int.natAbs_pos.mpr hz) hprod
    rwa [Real.log_pow] at hh

/-- Elementary upper bound for the truncated Padé sum in the range used to
rule out a factor of degree at most `n/(16A)`. -/
theorem tangent_prime_budget {n k d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hu : 10000 ≤ Real.log n) (hk : Real.log k ≤ (n:ℝ) * Real.log n / 16) :
    truncatedPrimeSum d k / d ≤ 11 / 10 * Real.log n := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hterm (p : ℕ) (hp : p ∈ k.primeFactors) :
      min (k.factorization p : ℝ) ((d:ℝ)/((p:ℝ)-1)) * Real.log p ≤
      (d:ℝ) * (Real.log p/((p:ℝ)-1)) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (k.factorization p : ℝ)
      ((d:ℝ)/((p:ℝ)-1))) (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    calc
      _ ≤ ((d:ℝ)/((p:ℝ)-1)) * Real.log p := h
      _ = _ := by ring
  have hsum := sum_le_sum (s := k.primeFactors) hterm
  rw [← mul_sum] at hsum
  have hS : truncatedPrimeSum d k / d ≤ ∑ p ∈ k.primeFactors, Real.log p/((p:ℝ)-1) :=
    (div_le_iff₀ hd').mpr (by simpa only [truncatedPrimeSum, mul_comm] using hsum)
  have hkn : Real.log k / n ≤ Real.log n / 16 := (div_le_iff₀ hn').mpr (by linarith)
  have h := primeSupport_log_div_pred_le k n hn
  linarith

/-- Lemma 3.15. Every nonconstant monic rational factor in the tangent
range has degree strictly greater than `n / (16 A)`, with
`A = log (s+n) / log n`. -/
theorem tangent_factor_degree {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log n) (hsbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ)) (hd : 0 < f.natDegree) :
    (n:ℝ) / (16*(Real.log ((s:ℝ)+n) / Real.log n)) < f.natDegree := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hlogn : 0 < Real.log n := by linarith
  have hn2 : 2 ≤ n := by
    by_contra! ht
    have h : n = 1 := by omega
    norm_num [h] at hu
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hsn : n+2 ≤ s := by
    have h₁ : (n:ℝ)^ (2:ℕ) ≤ (n:ℝ)^(5/2:ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h₂ : (n:ℝ) + 2 ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (show 0 ≤ (n:ℝ)-2 by linarith)]
    exact_mod_cast h₂.trans (h₁.trans hsbig)
  have hlogs : (5/2:ℝ) * Real.log n ≤ Real.log s := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hsbig
    rwa [Real.log_rpow hn'] at h
  have hlogsn : 0 < Real.log ((s:ℝ)+n) := Real.log_pos (by linarith)
  let k := (f.coeff 0).num.natAbs
  by_contra! hfalse
  have hpos : 0 < 16*(Real.log ((s:ℝ)+n) / Real.log n) := by positivity
  have hdeg := (le_div_iff₀ hpos).mp hfalse
  have hdeg' : (f.natDegree:ℝ) * Real.log ((s:ℝ)+n) ≤ (n:ℝ)*Real.log n/16 := by
    have he : (f.natDegree:ℝ) * (16*(Real.log ((s:ℝ)+n)/Real.log n)) =
        ((f.natDegree:ℝ)*16*Real.log ((s:ℝ)+n))/Real.log n := by ring
    rw [he] at hdeg
    have := (div_le_iff₀ hlogn).mp hdeg
    linarith
  have hk : Real.log k ≤ (n:ℝ)*Real.log n/16 := (factor_log_constant_le hn2 hs hf hdiv).trans hdeg'
  have hT := tangent_prime_budget hn hd hu hk
  have hw := primeSupport_card_le_quarter hn hu hk
  have hw' : (k.primeFactors.card:ℝ) * Real.log s / ((n:ℝ)+1) ≤ Real.log s/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hls : 0 ≤ Real.log s := by linarith
    have := mul_le_mul_of_nonneg_right hw hls
    linarith
  have h := pade_tangent_budget_rational n s hn2 hsn f hf hdiv hd
  change (Real.log s + Real.log n)/2 - (Real.log 2 + 1/2) <
      truncatedPrimeSum f.natDegree k / f.natDegree +
      (k.primeFactors.card:ℝ)*Real.log s/((n:ℝ)+1) at h
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith

/-- Proposition 3.21 with its tangent input discharged. The three
remaining hypotheses are the small-parameter, height, and energy estimates. -/
theorem irreducible_from_three_estimates (n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ))
    (hsmall : (s:ℝ) < (n:ℝ)^(5/2:ℝ) → Irreducible (H n (s:ℚ)))
    (hheight : ¬ Irreducible (H n (s:ℚ)) → Real.log (s:ℝ) < (n:ℝ)^(1/8:ℝ))
    (hfarey : (n:ℝ)^(5/2:ℝ) ≤ s → ∀ d, SmallFactor n s d →
      d < 4800 ∨ ((n:ℝ)/4800)^(1/4:ℝ) < Real.log ((s:ℝ)+n) / Real.log n) :
    Irreducible (H n (s:ℚ)) := by
  apply irreducible_of_four_estimates n s hn hs hu hsmall hheight _ hfarey
  rintro hsbig d ⟨hd,_,f,hf,rfl,hdiv⟩
  exact tangent_factor_degree hn hs hu hsbig hf hdiv hd

end Laguerre
