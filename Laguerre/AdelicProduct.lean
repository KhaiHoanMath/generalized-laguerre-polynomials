import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The product formula for Galois-invariant real weights

A single extension of each rational absolute value suffices. Averaging over
the Galois group replaces each observable by its rational field norm. This
works for arbitrary real weights constant on the Galois orbits, even if
individual conjugates have different valuations at the chosen place.
-/

namespace Laguerre.Adelic

open Finset
open scoped BigOperators

private def primeSupport (q : ℚ) : Finset ℕ :=
  q.num.natAbs.primeFactors ∪ q.den.primeFactors

private noncomputable def rationalTerm (p : ℕ) (q : ℚ) : ℝ :=
  ((q.num.natAbs.factorization p : ℝ) - q.den.factorization p) * Real.log p

private theorem rationalTerm_outside (p : ℕ) (q : ℚ) (hp : p ∉ primeSupport q) :
    rationalTerm p q = 0 := by
  simp only [primeSupport, mem_union, not_or] at hp
  have h₁ : q.num.natAbs.factorization p = 0 := Finsupp.notMem_support_iff.mp hp.1
  have h₂ : q.den.factorization p = 0 := Finsupp.notMem_support_iff.mp hp.2
  simp [rationalTerm, h₁, h₂]

private theorem rational_log_sum (q : ℚ) (hq : q ≠ 0) (S : Finset ℕ)
    (hS : primeSupport q ⊆ S) :
    ∑ p ∈ S, rationalTerm p q = Real.log |(q : ℝ)| := by
  have hfac (k : ℕ) (hk : k.primeFactors ⊆ S) :
      ∑ p ∈ S, (k.factorization p : ℝ) * Real.log p = Real.log k := by
    rw [Real.log_nat_eq_sum_factorization k]
    symm
    exact Finset.sum_subset hk fun p _ hp => by
      have : k.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [this]
  simp only [rationalTerm, sub_mul, Finset.sum_sub_distrib]
  rw [hfac _ (subset_union_left.trans hS), hfac _ (subset_union_right.trans hS)]
  have hn : q.num ≠ 0 := by simpa using hq
  have he : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast q.num_div_den.symm
  rw [he, abs_div, Real.log_div (by exact abs_ne_zero.mpr (by exact_mod_cast hn))
    (by exact abs_ne_zero.mpr (by exact_mod_cast q.den_ne_zero))]
  simp [Nat.cast_natAbs, Int.cast_abs]

private theorem rationalTerm_at_prime (p : ℕ) (hp : p.Prime) (q : ℚ) (hq : q ≠ 0) :
    rationalTerm p q = -Real.log (padicNorm p q : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicNorm.eq_zpow_of_nonzero hq, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  simp [rationalTerm, padicValRat_def, padicValInt, Nat.factorization_def _ hp]
  ring

variable {E ι : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable [Fintype ι]

/-- Negative log absolute value, extended by zero on composite indices. At a
prime this is the normalized additive valuation times the logarithm of the prime. -/
noncomputable def primeLog (v : Nat.Primes → E →*₀ ℝ) (p : ℕ) (x : E) : ℝ :=
  if hp : p.Prime then -Real.log (v ⟨p, hp⟩ x) else 0

private theorem weighted_norm (x : ι → E) (hx : ∀ i, x i ≠ 0) (c : ι → ℝ)
    (π : (E ≃ₐ[ℚ] E) → Equiv.Perm ι)
    (hπ : ∀ σ i, σ (x i) = x (π σ i)) (hc : ∀ σ i, c (π σ i) = c i)
    (v : E →*₀ ℝ) :
    ∑ i, c i * Real.log (v (algebraMap ℚ E (Algebra.norm ℚ (x i)))) =
      (Fintype.card (E ≃ₐ[ℚ] E) : ℝ) * ∑ i, c i * Real.log (v (x i)) := by
  classical
  have hb (i : ι) : Real.log (v (algebraMap ℚ E (Algebra.norm ℚ (x i)))) =
      ∑ σ : E ≃ₐ[ℚ] E, Real.log (v (σ (x i))) := by
    rw [Algebra.norm_eq_prod_automorphisms, map_prod, Real.log_prod]
    intro σ _
    exact (map_ne_zero v).mpr ((map_ne_zero σ).mpr (hx i))
  simp_rw [hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (σ : E ≃ₐ[ℚ] E) : ∑ i, c i * Real.log (v (σ (x i))) =
      ∑ i, c i * Real.log (v (x i)) := by
    exact Fintype.sum_equiv (π σ) _ _ fun i => by rw [hπ, hc]
  simp [hi, nsmul_eq_mul, Finset.mul_sum]

/-- The weighted product formula on a finite Galois extension of the rationals.
The finite set of rational primes works simultaneously for the equality and for
the vanishing of every omitted local weighted sum. -/
theorem weighted_product_formula (x : ι → E) (hx : ∀ i, x i ≠ 0) (c : ι → ℝ)
    (π : (E ≃ₐ[ℚ] E) → Equiv.Perm ι)
    (hπ : ∀ σ i, σ (x i) = x (π σ i)) (hc : ∀ σ i, c (π σ i) = c i)
    (v : Nat.Primes → E →*₀ ℝ)
    (hv : ∀ p q, v p (algebraMap ℚ E q) = (padicNorm p.val q : ℝ))
    (w : E →*₀ ℝ) (hw : ∀ q : ℚ, w (algebraMap ℚ E q) = |(q : ℝ)|) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      (∀ p ∉ S, ∑ i, c i * primeLog v p (x i) = 0) ∧
      ∑ p ∈ S, ∑ i, c i * primeLog v p (x i) = ∑ i, c i * Real.log (w (x i)) := by
  classical
  let D : ℝ := Fintype.card (E ≃ₐ[ℚ] E)
  have hD : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let r (i : ι) := Algebra.norm ℚ (x i)
  have hr (i : ι) : r i ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hx i)
  let S := univ.biUnion (fun i => primeSupport (r i))
  have hS (i : ι) : primeSupport (r i) ⊆ S := subset_biUnion_of_mem (fun j => primeSupport (r j)) (mem_univ i)
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    rcases mem_union.mp hi with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have localEq (p : ℕ) : D * (∑ i, c i * primeLog v p (x i)) =
      ∑ i, c i * rationalTerm p (r i) := by
    by_cases hp : p.Prime
    · have h := weighted_norm x hx c π hπ hc (v ⟨p,hp⟩)
      simp only [primeLog, dif_pos hp, mul_neg, Finset.sum_neg_distrib, mul_neg]
      simp_rw [rationalTerm_at_prime p hp _ (hr _), ← hv ⟨p,hp⟩, mul_neg, Finset.sum_neg_distrib]
      exact congrArg Neg.neg h.symm
    · have hzero (i : ι) : rationalTerm p (r i) = 0 := rationalTerm_outside _ _ fun h =>
        hp (hprime p (hS i h))
      simp [primeLog, hp, hzero]
  refine ⟨S, hprime, ?_, ?_⟩
  · intro p hp
    apply (mul_eq_zero.mp ?_).resolve_left hD
    rw [localEq]
    exact sum_eq_zero fun i _ => by rw [rationalTerm_outside _ _ fun hi => hp (hS i hi), mul_zero]
  · apply mul_left_cancel₀ hD
    rw [Finset.mul_sum]
    simp_rw [localEq]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, rational_log_sum _ (hr _) S (hS _)]
    have h := weighted_norm x hx c π hπ hc w
    simpa only [hw, r, D] using h


/-- The usual action of an automorphism on the roots in an extension field. -/
noncomputable def permuteRoots (f : Polynomial ℚ) (σ : E ≃ₐ[ℚ] E) :
    Equiv.Perm (f.rootSet E) where
  toFun i := ⟨σ i.val, Polynomial.rootSet_mapsTo σ.toAlgHom i.property⟩
  invFun i := ⟨σ.symm i.val, Polynomial.rootSet_mapsTo σ.symm.toAlgHom i.property⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply i.val)
  right_inv i := Subtype.ext (σ.apply_symm_apply i.val)

/-- One extension of each rational prime norm to the chosen number field. -/
noncomputable def extendedPrimeNorm (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (p : Nat.Primes) : E →*₀ ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (normHom : PadicAlgCl p.val →*₀ ℝ).comp
    (IsAlgClosed.lift : E →ₐ[ℚ] PadicAlgCl p.val).toRingHom.toMonoidWithZeroHom

omit [IsGalois ℚ E] in
theorem extendedPrimeNorm_rat (p : Nat.Primes) (q : ℚ) :
    extendedPrimeNorm E p (algebraMap ℚ E q) = (padicNorm p.val q : ℝ) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  change ‖(IsAlgClosed.lift : E →ₐ[ℚ] PadicAlgCl p.val) (algebraMap ℚ E q)‖ = _
  rw [AlgHom.commutes]
  have he : (algebraMap ℚ_[p.val] (PadicAlgCl p.val)) (q : ℚ_[p.val]) =
      algebraMap ℚ (PadicAlgCl p.val) q := by simp
  rw [← he]
  exact (PadicAlgCl.norm_extends p.val _).trans (Padic.eq_padicNorm q)

/-- The diagonal observable is the root. An ordered off-diagonal pair records
the difference of its two roots; no choice of sign or square root is required. -/
noncomputable def rootObservable (f : Polynomial ℚ) (i j : f.rootSet E) : E := by
  classical
  exact if i = j then i.val else i.val - j.val

/-- The product identity of Theorem 3.4 for the matrix entries on the actual
roots of a rational polynomial in any finite Galois splitting field. The
diagonal correction involving ε is a separate identical term on both sides. -/
theorem root_matrix_product_formula (f : Polynomial ℚ) (hf : f.coeff 0 ≠ 0)
    (j : E →ₐ[ℚ] ℂ) (Q : f.rootSet E → f.rootSet E → ℝ)
    (hQ : ∀ (σ : E ≃ₐ[ℚ] E) a b, Q (permuteRoots f σ a) (permuteRoots f σ b) = Q a b)
    (v : Nat.Primes → E →*₀ ℝ)
    (hv : ∀ p q, v p (algebraMap ℚ E q) = (padicNorm p.val q : ℝ)) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      (∀ p ∉ S, ∑ a, ∑ b, Q a b * primeLog v p (rootObservable f a b) = 0) ∧
      ∑ p ∈ S, ∑ a, ∑ b, Q a b * primeLog v p (rootObservable f a b) =
        ∑ a, ∑ b, Q a b * Real.log ‖j (rootObservable f a b)‖ := by
  classical
  let x (t : f.rootSet E × f.rootSet E) := rootObservable f t.1 t.2
  let π (σ : E ≃ₐ[ℚ] E) := (permuteRoots f σ).prodCongr (permuteRoots f σ)
  have hx (t : f.rootSet E × f.rootSet E) : x t ≠ 0 := by
    by_cases h : t.1 = t.2
    · simp only [x, rootObservable, if_pos h]
      intro h0
      have he := Polynomial.aeval_eq_zero_of_mem_rootSet t.1.property
      rw [h0, ← Polynomial.eval_map_algebraMap, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map, map_eq_zero] at he
      exact hf he
    · simp only [x, rootObservable, if_neg h, sub_ne_zero]
      exact fun he => h (Subtype.ext he)
  have hπ (σ : E ≃ₐ[ℚ] E) (t : f.rootSet E × f.rootSet E) : σ (x t) = x (π σ t) := by
    change σ (if t.1 = t.2 then t.1.val else t.1.val - t.2.val) =
      (if permuteRoots f σ t.1 = permuteRoots f σ t.2 then σ t.1.val
       else σ t.1.val - σ t.2.val)
    by_cases h : t.1 = t.2
    · rw [if_pos h, if_pos (congrArg _ h)]
    · rw [if_neg h, if_neg ((permuteRoots f σ).injective.ne h), map_sub]
  let w := (normHom : ℂ →*₀ ℝ).comp j.toRingHom.toMonoidWithZeroHom
  have hw (q : ℚ) : w (algebraMap ℚ E q) = |(q : ℝ)| := by
    change ‖j (algebraMap ℚ E q)‖ = _
    rw [AlgHom.commutes]
    exact Complex.norm_ratCast q
  have h := weighted_product_formula x hx (fun t => Q t.1 t.2) π hπ
    (fun σ t => hQ σ t.1 t.2) v hv w hw
  have hw' (z : E) : w z = ‖j z‖ := rfl
  simpa only [Fintype.sum_prod_type, x, hw'] using h

end Laguerre.Adelic
