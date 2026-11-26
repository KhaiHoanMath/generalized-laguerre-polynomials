import Laguerre.Uniformity
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-block reduction in the uniform Galois theorem

A proper block below is an actual subset of the complex roots, with the action
of the automorphisms of the splitting field. Its translates form the invariant
partition. The final theorem exposes the preceding manuscript estimates it uses
as hypotheses; the block construction, the quadratic field degree and the
comparison of the resulting parameter ranges are proved here.
-/

namespace Laguerre

open Polynomial MulAction
open scoped Pointwise

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A nontrivial proper block of imprimitivity for the root action. -/
structure RootBlock (f : ℚ[X]) where
  carrier : Set (f.rootSet ℂ)
  isBlock : IsBlock f.Gal carrier
  not_subsingleton : ¬ carrier.Subsingleton
  ne_univ : carrier ≠ Set.univ

namespace RootBlock

/-- Roots in a block. -/
noncomputable def size {f : ℚ[X]} (B : RootBlock f) : ℕ := B.carrier.ncard

/-- Number of translated blocks. -/
noncomputable def count {f : ℚ[X]} (B : RootBlock f) : ℕ := (orbit f.Gal B.carrier).ncard

/-- Fixed field of the setwise block stabilizer, in the actual splitting field. -/
noncomputable def blockField {f : ℚ[X]} (B : RootBlock f) : IntermediateField ℚ f.SplittingField :=
  IntermediateField.fixedField (stabilizer f.Gal B.carrier)

/-- A real embedding of the block field. In degree two, its negation is precisely
the imaginary quadratic case. -/
def HasRealEmbedding {f : ℚ[X]} (B : RootBlock f) : Prop :=
  Nonempty (B.blockField →ₐ[ℚ] ℝ)

theorem size_ge_two {f : ℚ[X]} (B : RootBlock f) : 2 ≤ B.size := by
  have h := B.not_subsingleton
  rw [← Set.ncard_le_one_iff_subsingleton] at h
  exact Nat.lt_of_not_ge h

/-- Orbit-stabilizer counts the roots in the full set of translated blocks. -/
theorem size_mul_count {f : ℚ[X]} (hf : Irreducible f) (B : RootBlock f) :
    B.size * B.count = f.natDegree := by
  let _ := Polynomial.Gal.galAction_isPretransitive f ℂ hf
  have hne := (Set.not_subsingleton_iff.mp B.not_subsingleton).nonempty
  calc
    _ = Nat.card (f.rootSet ℂ) := B.isBlock.ncard_block_mul_ncard_orbit_eq hne
    _ = f.natDegree := by
      rw [Nat.card_eq_fintype_card]
      exact Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _)

theorem count_ge_two {f : ℚ[X]} (hf : Irreducible f) (B : RootBlock f) : 2 ≤ B.count := by
  let _ := Polynomial.Gal.galAction_isPretransitive f ℂ hf
  have hc := B.isBlock.ncard_block_mul_ncard_orbit_eq
    (Set.not_subsingleton_iff.mp B.not_subsingleton).nonempty
  change B.size * B.count = Nat.card (f.rootSet ℂ) at hc
  by_contra! h
  apply B.ne_univ (B.isBlock.eq_univ_of_card_lt ?_)
  change Nat.card (f.rootSet ℂ) < B.size * 2
  rw [← hc]
  exact Nat.mul_lt_mul_of_pos_left h (by have := B.size_ge_two; omega)

/-- The degree of the block field equals the number of blocks. -/
theorem finrank_blockField {f : ℚ[X]} (hf : f.Separable) (B : RootBlock f) :
    Module.finrank ℚ B.blockField = B.count := by
  let D := stabilizer f.Gal B.carrier
  have hm := Module.finrank_mul_finrank ℚ B.blockField f.SplittingField
  have hfix : Module.finrank B.blockField f.SplittingField = Nat.card D :=
    IntermediateField.finrank_fixedField_eq_card _
  rw [hfix, ← Polynomial.Gal.card_of_separable hf] at hm
  have hindex : D.index = B.count := MulAction.index_stabilizer _ _
  apply Nat.mul_right_cancel (Nat.card_pos (α := D))
  rw [hm, ← hindex]
  exact D.index_mul_card.symm

end RootBlock

/-- Failure of primitivity in the transitive root action produces a genuine
block with at least two members and at least two translates. -/
theorem rootBlock_of_not_primitive {f : ℚ[X]} (hf : Irreducible f)
    (h : ¬ IsPreprimitive f.Gal (f.rootSet ℂ)) : Nonempty (RootBlock f) := by
  classical
  let _ := Polynomial.Gal.galAction_isPretransitive f ℂ hf
  by_contra hempty
  apply h
  constructor
  intro B hB
  by_contra hn
  exact hempty ⟨⟨B, hB, fun hs => hn (Or.inl hs), fun hu => hn (Or.inr hu)⟩⟩

/-- The group-theoretic and arithmetic inputs in Section 4 that remain after
the real quadratic height estimate is proved. -/
structure RemainingAlternatingInputs (n s : ℕ) (C : ℝ) : Prop where
  /-- Proposition `prop:cubic-range`, conditional on irreducibility. -/
  cubic : (s : ℝ) ≤ (n : ℝ)^3 / (10*Real.log n) →
    Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ))
  /-- Theorem `thm:primitive`. -/
  primitive : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
    ContainsAlternating (H n (s : ℚ))
  /-- Proposition `be:subpower-range`. -/
  subpower : (n : ℝ)^3 / (10*Real.log n) < s →
    Real.log ((s : ℝ)+n) / Real.log n < (n : ℝ)^(101/200 : ℝ) →
    ¬ Nonempty (RootBlock (H n (s : ℚ)))
  /-- Lemma `prop:pair-blocks`. -/
  pairs : (n : ℝ)^3 / (10*Real.log n) < s →
    ∀ B : RootBlock (H n (s : ℚ)), B.size ≠ 2
  /-- Proposition `prop:block-parameter-cap`. -/
  many_blocks : ∀ B : RootBlock (H n (s : ℚ)), 3 ≤ B.size → 3*B.size ≤ n →
    Real.log s ≤ C*(Real.log n)^9
  /-- Proposition `eqn:imaginary-upper-bound`. -/
  imaginary_quadratic : ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 →
    Module.finrank ℚ B.blockField = 2 → ¬ B.HasRealEmbedding →
    Real.log s < 1000*(n : ℝ)^4*Real.log n
  /-- Corollary `fea:polynomial-height-exclusion` with κ = 6 and D = 5. -/
  nearby_nodes : (Real.log n)^6 ≤ Real.log s → Real.log s ≤ (n : ℝ)^5 →
    ¬ Nonempty (RootBlock (H n (s : ℚ)))

/-- The original interface to the final permutation-group comparison. The
remaining-estimates theorem supplies the real quadratic field bound itself. -/
structure AlternatingInputs (n s : ℕ) (C : ℝ) : Prop extends RemainingAlternatingInputs n s C where
  /-- Lemma `be:real-quadratic-bound`. -/
  real_quadratic : Irreducible (H n (s : ℚ)) →
    ∀ B : RootBlock (H n (s : ℚ)), B.count = 2 → Module.finrank ℚ B.blockField = 2 →
    B.HasRealEmbedding → Real.log s < 2*n*Real.log n

/-- The degree-only comparisons at the start of the proof of
`thm:conditional-alternating`. -/
structure AlternatingComparisons (n : ℕ) (C : ℝ) : Prop where
  log_pos : 0 < Real.log n
  cubic_large : (n : ℝ) < (n : ℝ)^3 / (10*Real.log n)
  logarithmic_cap : C*(Real.log n)^9 < Real.sqrt n
  nearby_lower : (Real.log n)^6 < Real.sqrt n
  real_upper : 2*n*Real.log n ≤ 1000*(n : ℝ)^4*Real.log n
  imaginary_upper : 1000*(n : ℝ)^4*Real.log n < (n : ℝ)^5
  subpower_lower : Real.sqrt n < (n : ℝ)^(101/200 : ℝ)*Real.log n - Real.log 2

/-- A deliberately coarse computable threshold for the elementary numerical
comparisons. Take `A` to be a natural-number upper bound for the coefficient
in the logarithmic block-height estimate. -/
def galoisComparisonThreshold (A : ℕ) : ℕ := 3 ^ (10000000000 * (A+1))

/-- Above an explicit integer bound, all seven numerical comparisons follow
without further asymptotic assumptions. No attempt is made to optimize the
constant in this threshold. -/
theorem alternatingComparisons_of_threshold (A : ℕ) {n : ℕ}
    (hn : galoisComparisonThreshold A ≤ n) : AlternatingComparisons n A := by
  let m := 10000000000 * (A+1)
  let u := Real.log (n : ℝ)
  have hnat : 3^m ≤ n := hn
  have hn₁ : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from (Nat.one_le_pow _ _ (by decide : 0 < 3)).trans hnat)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hu_bound : 10000000000*((A : ℝ)+1) ≤ u := by
    calc
      _ = (m : ℝ) := by simp [m]
      _ ≤ (m : ℝ) * Real.log 3 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg m)
      _ = Real.log ((3 : ℝ)^m) := (Real.log_pow ..).symm
      _ ≤ u := Real.log_le_log (by positivity) (by exact_mod_cast hnat)
  have hA : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  have hu₁ : 10000 ≤ u := by linarith
  have hu : 0 < u := by linarith
  have h_exp : Real.exp u = n := Real.exp_log hn₀
  have hsqrt : Real.exp (u/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn₀]
    dsimp [u]
    congr 1
    ring
  have he₁₀ := Real.pow_div_factorial_le_exp (x := u/2) (by positivity) 10
  rw [hsqrt] at he₁₀
  norm_num [Nat.factorial] at he₁₀
  have hstrong : ((A : ℝ)+1)*u^9 < Real.sqrt n := by
    have hgap : 0 < (u - 3715891200*((A : ℝ)+1))*u^9 :=
      mul_pos (by linarith) (pow_pos hu _)
    nlinarith only [he₁₀, hgap]
  have exp₂ := Real.pow_div_factorial_le_exp (x := u) hu.le 2
  rw [h_exp] at exp₂
  norm_num [Nat.factorial] at exp₂
  have huge : 1000*u < n := by
    nlinarith only [exp₂, mul_pos hu (show 0 < u-2000 by linarith)]
  have hnpow (k : ℕ) (hk : 1 ≤ k) : (n : ℝ) ≤ (n : ℝ)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ hn₁ hk
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ (show 0 < 10*u by positivity)).mpr
    have h₂ : 10*u < (n : ℝ)^2 := by linarith [hnpow 2 (by decide)]
    nlinarith only [mul_pos hn₀ (sub_pos.mpr h₂)]
  · change (A : ℝ)*u^9 < Real.sqrt n
    nlinarith only [hstrong, pow_pos hu 9]
  · have hpower : u^6 ≤ u^9 := pow_le_pow_right₀ (by linarith) (by decide)
    have hpos := mul_nonneg hA (pow_nonneg hu.le 9)
    change u^6 < Real.sqrt n
    nlinarith only [hstrong, hpower, hpos]
  · apply mul_le_mul_of_nonneg_right _ hu.le
    nlinarith only [hnpow 4 (by decide), pow_nonneg hn₀.le 4]
  · change 1000*(n : ℝ)^4*u < (n : ℝ)^5
    nlinarith only [mul_pos (pow_pos hn₀ 4) (sub_pos.mpr huge)]
  · have hr : Real.sqrt n ≤ (n : ℝ)^(101/200 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    have hroot₁ : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn₁
    have hh := mul_le_mul_of_nonneg_right hr hu.le
    have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    change Real.sqrt n < (n : ℝ)^(101/200 : ℝ)*u - Real.log 2
    nlinarith only [hh, hlog₂, hu₁,
      mul_nonneg (sub_nonneg.mpr hroot₁) (show 0 ≤ u-1 by linarith)]

/-- The final alternating-containment implication: an exceptional block above
the cubic cutoff would have two translates; each possible quadratic field
puts its parameter in the window excluded by the nearby-node criterion. -/
theorem containsAlternating_of_estimates {n s : ℕ} {C : ℝ} (hs : 0 < s)
    (hf : Irreducible (H n (s : ℚ))) (bounds : AlternatingComparisons n C)
    (inputs : AlternatingInputs n s C) : ContainsAlternating (H n (s : ℚ)) := by
  by_contra h
  have hlarge : (n : ℝ)^3 / (10*Real.log n) < s :=
    lt_of_not_ge (fun hc => h (inputs.cubic hc hf))
  have hns := bounds.cubic_large.trans hlarge
  have himp := fun (hpr : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ)) =>
    h (inputs.primitive hpr)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf himp
  have hsub := le_of_not_gt (fun hsp => inputs.subpower hlarge hsp ⟨B⟩)
  have hsum : (n : ℝ)^(101/200 : ℝ)*Real.log n ≤ Real.log ((s : ℝ)+n) :=
    (le_div_iff₀ bounds.log_pos).mp hsub
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hlog2 : Real.log ((s : ℝ)+n) ≤ Real.log 2 + Real.log s := by
    rw [← Real.log_mul (by norm_num) hs'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlow : Real.sqrt n < Real.log s := by linarith [bounds.subpower_lower]
  have hcount : B.count = 2 := by
    have hmany := B.count_ge_two hf
    have hsize := B.size_ge_two
    have hpairs := inputs.pairs hlarge B
    by_contra! hcount
    have hab : B.size*B.count = n := by simpa only [natDegree_H] using B.size_mul_count hf
    have htriple : 3*B.size ≤ n := by
      calc
        _ ≤ B.count * B.size := Nat.mul_le_mul_right _ (by omega)
        _ = n := (Nat.mul_comm _ _).trans hab
    exact (not_lt_of_ge ((inputs.many_blocks B (by omega) htriple).trans
      bounds.logarithmic_cap.le)) hlow
  have hquad : Module.finrank ℚ B.blockField = 2 := (B.finrank_blockField hf.separable).trans hcount
  have hup : Real.log s < (n : ℝ)^5 := by
    by_cases hreal : B.HasRealEmbedding
    · exact ((inputs.real_quadratic hf B hcount hquad hreal).trans_le
        bounds.real_upper).trans bounds.imaginary_upper
    · exact (inputs.imaginary_quadratic B hcount hquad hreal).trans bounds.imaginary_upper
  exact inputs.nearby_nodes (bounds.nearby_lower.trans hlow).le hup.le ⟨B⟩

/-- Uniform version of the reduction. `N₀` is a common effective threshold
for the eight manuscript inputs, and `A` bounds the constant appearing in the
block-height estimate. The resulting bound is independent of the parameter. -/
theorem alternating_from_common_threshold (A N₀ : ℕ)
    (inputs : ∀ n s : ℕ, N₀ ≤ n → 0 < s → AlternatingInputs n s A)
    (n s : ℕ) (hn : max N₀ (galoisComparisonThreshold A) ≤ n) (hs : 0 < s)
    (hf : Irreducible (H n (s : ℚ))) : ContainsAlternating (H n (s : ℚ)) :=
  containsAlternating_of_estimates hs hf
    (alternatingComparisons_of_threshold A ((le_max_right ..).trans hn))
    (inputs n s ((le_max_left ..).trans hn) hs)

end Laguerre
