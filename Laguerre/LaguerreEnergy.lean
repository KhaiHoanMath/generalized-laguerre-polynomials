import Laguerre.PrimeNorms
import Laguerre.EnergyComplexSeparation
import Laguerre.UniformArithmeticPrimes
import Laguerre.EnergyPadicSeparation
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Explicit energy data for generalized Laguerre polynomials

The prime correction is supported on the primes up to the degree. Its
logarithmic cost is bounded here by an elementary factorial argument, without
a prime number theorem. The complex disks have radius `sqrt (s/n) / 20`.
-/

noncomputable section
namespace Laguerre.Adelic

open Polynomial Finset Energy

/-- The finite correction `1/(p-1)` at primes at most the degree. -/
def laguerreCorrection (n : ℕ) : ℕ →₀ ℝ where
  support := n.factorial.primeFactors
  toFun p := if p ∈ n.factorial.primeFactors then 1 / ((p:ℝ)-1) else 0
  mem_support_toFun p := by
    by_cases hp : p ∈ n.factorial.primeFactors
    · have hpr := Nat.prime_of_mem_primeFactors hp
      have hp' : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
      simp [hp, (sub_pos.mpr hp').ne']
    · simp [hp]

@[simp] theorem laguerreCorrection_prime (n p : ℕ) (hp : p.Prime) :
    laguerreCorrection n p = if p ≤ n then 1 / ((p:ℝ)-1) else 0 := by
  have hmem : p ∈ n.factorial.primeFactors ↔ p ≤ n := by
    rw [Nat.mem_primeFactors]
    constructor
    · intro h
      exact hp.dvd_factorial.mp h.2.1
    · intro h
      exact ⟨hp, Nat.dvd_factorial hp.pos h, (Nat.factorial_pos n).ne'⟩
  change (if p ∈ n.factorial.primeFactors then _ else _) = _
  simp only [hmem]

theorem laguerreCorrection_nonneg (n p : ℕ) : 0 ≤ laguerreCorrection n p := by
  change 0 ≤ if p ∈ n.factorial.primeFactors then 1 / ((p:ℝ)-1) else 0
  split_ifs with hp
  · have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    positivity
  · rfl

theorem laguerreCorrection_not_prime (n p : ℕ) (hp : ¬p.Prime) :
    laguerreCorrection n p = 0 := by
  have hm : p ∉ n.factorial.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
  change (if p ∈ n.factorial.primeFactors then _ else _) = _
  simp [hm]

/-- The finite-support correction is exactly the standard prime sum. -/
theorem laguerreCorrection_sum (n : ℕ) :
    (∑ p ∈ (laguerreCorrection n).support, laguerreCorrection n p * Real.log p) =
      ∑ p ∈ n.factorial.primeFactors, Real.log p / ((p:ℝ)-1) := by
  change (∑ p ∈ n.factorial.primeFactors,
    (if p ∈ n.factorial.primeFactors then 1 / ((p:ℝ)-1) else 0) * Real.log p) = _
  apply sum_congr rfl
  intro p hp
  rw [if_pos hp]
  ring

/-- A uniform, fully elementary estimate for the prime correction. The
coefficient `21/20` is slightly weaker than the sharper Mertens estimate in
the paper, and requires no external analytic-number-theory input. -/
theorem laguerreCorrection_budget {n : ℕ} (hn : 0 < n)
    (hu : 10000 ≤ Real.log (n:ℝ)) :
    (∑ p ∈ (laguerreCorrection n).support, laguerreCorrection n p * Real.log p) ≤
      (21/20:ℝ) * Real.log n := by
  rw [laguerreCorrection_sum]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hfac : Real.log (n.factorial:ℝ) ≤ (n:ℝ) * Real.log n := by
    have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rwa [Real.log_pow] at h
  have hfrac : Real.log (n.factorial:ℝ) / (64*(n:ℝ)) ≤ Real.log n / 64 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hfac]
  have h := primeSupport_log_div_pred_le n.factorial (64*n) (by omega)
  have h64 : Real.log (64:ℝ) ≤ 63 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [Real.log_mul (by norm_num) hn'.ne'] at h
  linarith

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The roots at every integral parameter are algebraic integers. -/
theorem laguerre_root_integral (n s : ℕ) (a : (H n (s:ℚ)).rootSet E) :
    IsIntegral ℤ a.val := by
  refine ⟨H n (s:ℤ), monic_H _ _, ?_⟩
  rw [eval₂_eq_eval_map, map_H, map_natCast]
  have h := Polynomial.aeval_eq_zero_of_mem_rootSet a.property
  simpa only [← Polynomial.eval_map_algebraMap, map_H, map_natCast] using h

theorem laguerre_constant_ne_zero (n : ℕ) {s : ℕ} (hs : 0 < s) :
    (H n (s:ℚ)).coeff 0 ≠ 0 := by
  have hr : 0 < rising (s:ℚ) n := by
    induction n with
    | zero => simp
    | succ n ih => rw [rising_succ]; positivity
  simpa using hr.ne'

/-- An embedding of a root in any rational extension field is a root of the
same Laguerre polynomial over the complex numbers. -/
theorem laguerre_root_complex (j : E →ₐ[ℚ] ℂ) (n s : ℕ)
    (a : (H n (s:ℚ)).rootSet E) : (H n (s:ℂ)).IsRoot (j a.val) := by
  have h := Polynomial.aeval_eq_zero_of_mem_rootSet
    (Polynomial.rootSet_mapsTo j a.property)
  change (H n (s:ℂ)).eval (j a.val) = 0
  simpa only [← Polynomial.eval_map_algebraMap, map_H, map_natCast] using h

/-- Uniform disks for every root in the tangent range. Their doubled radius
is strictly smaller than the proven distance between distinct roots. -/
theorem laguerre_disjoint_disks {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (j : E →ₐ[ℚ] ℂ) (a b : (H n (s:ℚ)).rootSet E) (hne : a ≠ b) :
    Real.sqrt ((s:ℝ)/n)/20 + Real.sqrt ((s:ℝ)/n)/20 ≤ ‖j a.val-j b.val‖ := by
  have h := complex_root_separation hn (s := (s:ℝ)) (by exact_mod_cast hs)
    (by simpa using laguerre_root_complex j n s b)
    (by simpa using laguerre_root_complex j n s a)
    (fun he => hne (Subtype.ext (j.injective he)))
  change Real.sqrt ((s:ℝ)/n)/10 < ‖j a.val-j b.val‖ at h
  linarith

/-- The complex contribution for the uniform disks. -/
theorem laguerre_disk_budget {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s) :
    Real.log (20*((s:ℝ)+n) / Real.sqrt ((s:ℝ)/n)) ≤
      (1/2:ℝ)*Real.log s + (1/2:ℝ)*Real.log n + Real.log 40 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsn : (n:ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < Real.sqrt ((s:ℝ)/n) := Real.sqrt_pos.mpr (div_pos hs' hn')
  calc
    _ ≤ Real.log (40*(s:ℝ) / Real.sqrt ((s:ℝ)/n)) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ hr.le
      linarith
    _ = _ := by
      rw [Real.log_div (by positivity) hr.ne', Real.log_mul (by norm_num) hs'.ne',
        Real.log_sqrt (by positivity), Real.log_div hs'.ne' hn'.ne']
      ring

/-- The matrix energy theorem for the actual generalized Laguerre roots.
All algebraic-integrality and local-separation hypotheses are discharged.
The finite prime correction is retained explicitly in the equality. -/
theorem laguerre_matrix_energy [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (j : E →ₐ[ℚ] ℂ)
    (Q : Matrix ((H n (s:ℚ)).rootSet E) ((H n (s:ℚ)).rootSet E) ℝ)
    (hQ : Q.PosSemidef) (hrow : ∀ a, ∑ b, Q a b = 0)
    (hinv : ∀ (σ : E ≃ₐ[ℚ] E) a b,
      Q (permuteRoots (H n (s:ℚ)) σ a) (permuteRoots (H n (s:ℚ)) σ b) = Q a b) :
    (∀ p, 0 ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p ∉ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p = 0) ∧
      (∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) =
        (∑ a, ∑ b, Q a b * Real.log ‖j (rootObservable (H n (s:ℚ)) a b)‖) +
          Q.trace * ∑ p ∈ (laguerreCorrection n).support,
            laguerreCorrection n p * Real.log p ∧
      (∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) ≤
        Q.trace * (Real.log (20*((s:ℝ)+n) / Real.sqrt ((s:ℝ)/n)) +
          ∑ p ∈ (laguerreCorrection n).support, laguerreCorrection n p * Real.log p) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : 0 < s := by omega
  have hs' : (0:ℝ) < s := by exact_mod_cast hs0
  let ρ : ℝ := Real.sqrt ((s:ℝ)/n)/20
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsep (p : Nat.Primes) (a b : (H n (s:ℚ)).rootSet E) (hab : a ≠ b) :
      valHeight (v.place p) (a.val-b.val) ≤
        valHeight (v.place p) a.val + laguerreCorrection n p.val := by
    simpa only [laguerreCorrection_prime n p.val p.property, separationAllowance]
      using padic_rootSet_separation v p hs0 a b hab
  obtain ⟨hnonneg,S,hS,houtside,heq,hupper⟩ :=
    adelic_matrix_energy v (H n (s:ℚ)) (laguerre_constant_ne_zero n hs0)
      (laguerre_root_integral n s) j (laguerreCorrection n)
      (laguerreCorrection_nonneg n) (laguerreCorrection_not_prime n) hsep Q hQ hrow hinv
      (fun _ => ρ) (fun _ => hρ) (laguerre_disjoint_disks hn hs j)
  refine ⟨hnonneg,S,hS,houtside,heq,?_⟩
  have hroot (a : (H n (s:ℚ)).rootSet E) :
      Real.log (‖j a.val‖/ρ) ≤
        Real.log (20*((s:ℝ)+n) / Real.sqrt ((s:ℝ)/n)) := by
    have hA := root_annulus n hn (s:ℝ) hs'
      (by simpa using laguerre_root_complex j n s a)
    have hratio : ((s:ℝ)+n)/ρ = 20*((s:ℝ)+n) / Real.sqrt ((s:ℝ)/n) := by
      dsimp [ρ]
      ring
    rw [← hratio]
    exact Real.log_le_log (div_pos (hs'.trans hA.1) hρ)
      (div_le_div_of_nonneg_right (by linarith) hρ.le)
  have hsum : (∑ a, Q a a * Real.log (‖j a.val‖/ρ)) ≤
      Q.trace * Real.log (20*((s:ℝ)+n) / Real.sqrt ((s:ℝ)/n)) := by
    rw [Matrix.trace, sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hroot a) hQ.diag_nonneg
  exact hupper.trans (by
    change _ ≤ (∑ a, Q a a) * _
    rw [mul_add]
    change (∑ a, Q a a * Real.log (‖j a.val‖/ρ)) ≤
      (∑ a, Q a a) * Real.log (20*((s:ℝ)+n) / Real.sqrt ((s:ℝ)/n)) at hsum
    linarith only [hsum])

/-- A numerical specialization requiring no unproved prime-distribution
estimate. It is uniform in every integral parameter `s ≥ n`. -/
theorem laguerre_matrix_energy_budget [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (j : E →ₐ[ℚ] ℂ)
    (Q : Matrix ((H n (s:ℚ)).rootSet E) ((H n (s:ℚ)).rootSet E) ℝ)
    (hQ : Q.PosSemidef) (hrow : ∀ a, ∑ b, Q a b = 0)
    (hinv : ∀ (σ : E ≃ₐ[ℚ] E) a b,
      Q (permuteRoots (H n (s:ℚ)) σ a) (permuteRoots (H n (s:ℚ)) σ b) = Q a b) :
    (∀ p, 0 ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p ∉ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p = 0) ∧
      (∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) ≤
        Q.trace * ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  obtain ⟨hpos,S,hS,hout,_,hupper⟩ := laguerre_matrix_energy v hn hs j Q hQ hrow hinv
  refine ⟨hpos,S,hS,hout,hupper.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hQ.trace_nonneg
  have harch := laguerre_disk_budget hn hs
  have hprime := laguerreCorrection_budget (by omega : 0 < n) hu
  linarith

end Laguerre.Adelic
