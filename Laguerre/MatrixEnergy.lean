import Laguerre.AdelicValuation
import Laguerre.EnergyArchimedean

/-!
# The adelic matrix energy theorem

The local valuation inequality, the rational product formula and the
logarithmic circle inequality apply to the same roots, matrix and extensions
of the prime norms. The local energies are nonnegative and have finite support.
-/

noncomputable section
namespace Laguerre.Adelic

open Finset Energy
open scoped BigOperators

variable (E : Type*) [Field E] [Algebra ℚ E]

/-- An arbitrary choice of one nonarchimedean extension of each prime norm. -/
structure PrimeNorms where
  norm : Nat.Primes → E →*₀ ℝ
  nonneg : ∀ p x, 0 ≤ norm p x
  nonarchimedean : ∀ p x y, norm p (x+y) ≤ max (norm p x) (norm p y)
  on_rat : ∀ p q, norm p (algebraMap ℚ E q) = (padicNorm p.val q : ℝ)

namespace PrimeNorms
variable {E}

/-- The normalized additive valuations associated to this choice. -/
def place (v : PrimeNorms E) (p : Nat.Primes) : AddValuation E (WithTop ℝ) :=
  logValuation (v.norm p) (v.nonneg p) (v.nonarchimedean p) (Real.log (p.val : ℝ))
    (Real.log_pos (by exact_mod_cast p.property.one_lt))

theorem place_height (v : PrimeNorms E) (p : Nat.Primes) {x : E} (hx : x ≠ 0) :
    valHeight (v.place p) x * Real.log (p.val : ℝ) = primeLog v.norm p.val x := by
  rw [place, logValuation_height hx, div_mul_cancel₀ _ (Real.log_pos
    (show 1 < (p.val : ℝ) by exact_mod_cast p.property.one_lt)).ne']
  rcases p with ⟨p,hp⟩
  simp [primeLog, hp]

end PrimeNorms

variable {E}
open Polynomial

private theorem nonzero_root {f : Polynomial ℚ} (hf : f.coeff 0 ≠ 0) (a : f.rootSet E) :
    a.val ≠ 0 := by
  intro h
  have he := Polynomial.aeval_eq_zero_of_mem_rootSet a.property
  rw [h, ← Polynomial.coeff_zero_eq_aeval_zero', map_eq_zero] at he
  exact hf he

/-- The term `E_p(Q) log p`. Indices other than primes contribute zero. -/
def weightedEnergy (v : PrimeNorms E) (f : ℚ[X]) (ε : ℕ →₀ ℝ)
    (Q : Matrix (f.rootSet E) (f.rootSet E) ℝ) (p : ℕ) : ℝ := by
  classical
  exact if hp : p.Prime then
    (∑ a, ∑ b, localHeights (v.place ⟨p,hp⟩) (fun a : f.rootSet E => a.val) (ε p) a b * Q a b)
      * Real.log p else 0

private theorem weightedEnergy_eq (v : PrimeNorms E) (f : ℚ[X]) (hf : f.coeff 0 ≠ 0)
    (ε : ℕ →₀ ℝ) (hε : ∀ p, ¬ p.Prime → ε p = 0)
    (Q : Matrix (f.rootSet E) (f.rootSet E) ℝ) (p : ℕ) :
    weightedEnergy v f ε Q p =
      (∑ a, ∑ b, Q a b * primeLog v.norm p (rootObservable f a b)) +
        (∑ a, Q a a) * (ε p * Real.log p) := by
  classical
  by_cases hp : p.Prime
  · let P : Nat.Primes := ⟨p,hp⟩
    have hterm (a b : f.rootSet E) :
        localHeights (v.place P) (fun i : f.rootSet E => i.val) (ε p) a b * Q a b * Real.log p =
          Q a b * primeLog v.norm p (rootObservable f a b) +
            if a = b then Q a a * (ε p * Real.log p) else 0 := by
      by_cases h : a = b
      · subst b
        simp only [localHeights, rootObservable, if_true]
        rw [← v.place_height P (nonzero_root hf a)]
        ring
      · simp only [localHeights, rootObservable, if_neg h, add_zero]
        rw [← v.place_height P (sub_ne_zero.mpr (fun h' => h (Subtype.ext h')))]
        ring
    rw [weightedEnergy, dif_pos hp]
    change (∑ a, ∑ b, localHeights (v.place P) (fun i : f.rootSet E => i.val) (ε p) a b * Q a b) * Real.log p = _
    simp only [sum_mul]
    simp_rw [hterm, sum_add_distrib]
    simp
  · simp [weightedEnergy, hp, primeLog, hε p hp]

private theorem archimedean_budget (f : ℚ[X]) (hf : f.coeff 0 ≠ 0) (j : E →ₐ[ℚ] ℂ)
    (Q : Matrix (f.rootSet E) (f.rootSet E) ℝ) (hQ : Q.PosSemidef)
    (hrow : ∀ a, ∑ b, Q a b = 0) (ρ : f.rootSet E → ℝ) (hρ : ∀ a, 0 < ρ a)
    (hdis : ∀ a b : f.rootSet E, a ≠ b → ρ a + ρ b ≤ ‖j a.val - j b.val‖) :
    (∑ a, ∑ b, Q a b * Real.log ‖j (rootObservable f a b)‖) ≤
      ∑ a, Q a a * Real.log (‖j a.val‖ / ρ a) := by
  classical
  have hd := Energy.Archimedean.disk_energy hQ hrow (fun a => j a.val) ρ hρ hdis
  have hterm (a b : f.rootSet E) : Q a b * Real.log ‖j (rootObservable f a b)‖ =
      Q a b * (if a=b then Real.log (ρ a) else Real.log ‖j a.val - j b.val‖) +
      (if a=b then Q a a * Real.log (‖j a.val‖ / ρ a) else 0) := by
    by_cases h : a = b
    · subst b
      simp only [rootObservable, if_true, Real.log_div
        (norm_ne_zero_iff.mpr ((map_ne_zero j).mpr (nonzero_root hf a))) (hρ a).ne']
      ring
    · simp [rootObservable, h]
  simp_rw [hterm, sum_add_distrib]
  simpa using add_le_add_left hd (∑ a, Q a a * Real.log (‖j a.val‖ / ρ a))

/-- Theorem 3.4, global equality (3.7) and two-sided estimate (3.8), together
with finite support and pointwise nonnegativity. The hypotheses are the
original separation and integrality assumptions, and matrix and disk data.
The local integral estimate (3.6) is `Energy.local_energy`. -/
theorem adelic_matrix_energy [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) (f : ℚ[X]) (hf : f.coeff 0 ≠ 0)
    (hint : ∀ a : f.rootSet E, IsIntegral ℤ a.val)
    (j : E →ₐ[ℚ] ℂ) (ε : ℕ →₀ ℝ)
    (he0 : ∀ p, 0 ≤ ε p) (heP : ∀ p, ¬p.Prime → ε p = 0)
    (hsep : ∀ (p : Nat.Primes) (a b : f.rootSet E), a ≠ b →
      valHeight (v.place p) (a.val-b.val) ≤ valHeight (v.place p) a.val + ε p.val)
    (Q : Matrix (f.rootSet E) (f.rootSet E) ℝ) (hQ : Q.PosSemidef)
    (hrow : ∀ a, ∑ b, Q a b = 0)
    (hinv : ∀ (σ : E ≃ₐ[ℚ] E) a b, Q (permuteRoots f σ a) (permuteRoots f σ b) = Q a b)
    (ρ : f.rootSet E → ℝ) (hρ : ∀ a, 0 < ρ a)
    (hdis : ∀ a b : f.rootSet E, a ≠ b → ρ a + ρ b ≤ ‖j a.val - j b.val‖) :
    (∀ p, 0 ≤ weightedEnergy v f ε Q p) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ (∀ p ∉ S, weightedEnergy v f ε Q p = 0) ∧
      (∑ p ∈ S, weightedEnergy v f ε Q p) =
        (∑ a, ∑ b, Q a b * Real.log ‖j (rootObservable f a b)‖) +
          (∑ a, Q a a) * ∑ p ∈ ε.support, ε p * Real.log p ∧
      (∑ p ∈ S, weightedEnergy v f ε Q p) ≤
        (∑ a, Q a a * Real.log (‖j a.val‖ / ρ a)) +
          (∑ a, Q a a) * ∑ p ∈ ε.support, ε p * Real.log p := by
  classical
  constructor
  · intro p
    by_cases hp : p.Prime
    · let P : Nat.Primes := ⟨p,hp⟩
      have hnonneg (a : f.rootSet E) : 0 ≤ valHeight (v.place P) a.val := by
        have h := integral_nonneg (v.place P) (hint a)
        change 0 ≤ (v.place P a.val).untopD 0
        obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp ((v.place P).ne_top_iff.mpr (nonzero_root hf a))
        rw [← hz] at h ⊢
        exact_mod_cast h
      have h := local_energy (v.place P) (fun a : f.rootSet E => a.val)
        Subtype.val_injective (nonzero_root hf) hnonneg (he0 p) (hsep P) hQ
      exact (show 0 ≤ (∑ a, ∑ b, _) * Real.log p from
        mul_nonneg (h.1.trans h.2) (Real.log_nonneg (by exact_mod_cast hp.one_le))) |> fun h' => by
          simpa only [weightedEnergy, dif_pos hp] using h'
    · simp [weightedEnergy, hp]
  · obtain ⟨T,hprime,houtside,hprod⟩ := root_matrix_product_formula f hf j Q hinv v.norm v.on_rat
    let S := T ∪ ε.support
    have hbase := Finset.sum_subset (s₂ := S) subset_union_left
      (fun p _ hp => houtside p hp)
    have heps := Finset.sum_subset (s₂ := S) subset_union_right
      (f := fun p => ε p * Real.log p)
      (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_mul])
    have heq : ∑ p ∈ S, weightedEnergy v f ε Q p =
        (∑ a, ∑ b, Q a b * Real.log ‖j (rootObservable f a b)‖) +
          (∑ a, Q a a) * ∑ p ∈ ε.support, ε p * Real.log p := by
      simp_rw [weightedEnergy_eq v f hf ε heP Q, sum_add_distrib, ← mul_sum]
      rw [← hbase, hprod, ← heps]
    refine ⟨S, ?_, ?_, heq, heq.trans_le (add_le_add_left (archimedean_budget f hf j Q hQ hrow ρ hρ hdis) _)⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact hprime p h
      · by_contra hn
        exact (Finsupp.mem_support_iff.mp h) (heP p hn)
    · intro p hp
      rw [weightedEnergy_eq v f hf ε heP Q, houtside p (fun h => hp (mem_union_left _ h)),
        Finsupp.notMem_support_iff.mp (fun h => hp (mem_union_right _ h))]
      ring

end Laguerre.Adelic
