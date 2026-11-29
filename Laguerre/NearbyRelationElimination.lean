import Laguerre.BoundedLogRelations
import Laguerre.NearbyLoxtonBounds
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Eliminating large bases from a mixed nearby logarithmic relation

A rational relation involving the reference or one extracted power has
a bounded integral representative. Substituting the eight nearby forms
eliminates the reference and leaves a nonzero form involving at most one
extracted root and all cofactor and exceptional-prime logarithms.

The final elementary lemmas identify vanishing of the large coefficients
with linear independence in the quotient by the small-logarithm span.
No transcendence estimate is used in this module.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- A mixed relation between one reference, eight extracted powers and
small logarithms reduces a nonzero combination of the eight differences
to at most one extracted root. All coefficient bounds remain explicit. -/
theorem eliminate_nearby_mixed_relation
    {κ : Type*} [Fintype κ]
    (x : ℝ) (y : Fin 8 → ℝ) (z : κ → ℝ)
    (p : Fin 8 → ℤ) (k : Fin 8 → κ → ℤ) (Λ : Fin 8 → ℝ)
    (hΛ : LinearIndependent ℚ Λ)
    (hrep : ∀ i, Λ i = (p i : ℝ)*y i + ∑ a, (k i a : ℝ)*z a - x)
    (v₀ : ℤ) (v : Fin 8 → ℤ) (w : κ → ℤ)
    (hrel : (v₀ : ℝ)*x + ∑ i, (v i : ℝ)*((p i : ℝ)*y i) +
      ∑ a, (w a : ℝ)*z a = 0)
    (hne : v₀ ≠ 0 ∨ v ≠ 0)
    {N V : ℝ} (hN : 1 ≤ N) (hV : 0 ≤ V)
    (hp : ∀ i, |(p i : ℝ)| ≤ N) (hk : ∀ i a, |(k i a : ℝ)| ≤ N)
    (hv₀ : |(v₀ : ℝ)| ≤ V) (hv : ∀ i, |(v i : ℝ)| ≤ V)
    (hw : ∀ a, |(w a : ℝ)| ≤ V) :
    ∃ j : Fin 8, ∃ c : Fin 8 → ℤ, ∃ e : ℤ, ∃ d : κ → ℤ,
      (∑ i, (c i : ℝ)*Λ i) ≠ 0 ∧
      (∀ i, |(c i : ℝ)| ≤ 10*V) ∧ |(e : ℝ)| ≤ 9*N*V ∧
      (∀ a, |(d a : ℝ)| ≤ 18*N*V) ∧
      (∑ i, (c i : ℝ)*Λ i) = (e : ℝ)*y j + ∑ a, (d a : ℝ)*z a := by
  let U : ℤ := v₀ + ∑ i, v i
  let d₀ : κ → ℤ := fun a => (∑ i, v i*k i a)-w a
  have hN0 : 0 ≤ N := by linarith
  have hVN : V ≤ N*V := le_mul_of_one_le_left hV hN
  have hsumv : |((∑ i, v i : ℤ) : ℝ)| ≤ 8*V := by
    rw [Int.cast_sum]
    calc
      _ ≤ ∑ i, |(v i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 8, V := Finset.sum_le_sum (fun i _ => hv i)
      _ = _ := by simp
  have hU : |(U : ℝ)| ≤ 9*V := by
    dsimp only [U]
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith only [hv₀,hsumv])
  have hd₀ (a) : |(d₀ a : ℝ)| ≤ 9*N*V := by
    have hsum : |((∑ i, v i*k i a : ℤ) : ℝ)| ≤ 8*N*V := by
      simp only [Int.cast_sum, Int.cast_mul]
      calc
        _ ≤ ∑ i, |(v i : ℝ)*(k i a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 8, V*N := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hv i) (hk i a) (abs_nonneg _) hV)
        _ = _ := by simp; ring
    dsimp only [d₀]
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith only [hsum,hw a,hVN])
  have hid : (∑ i, (v i : ℝ)*Λ i) = -(U : ℝ)*x + ∑ a, (d₀ a : ℝ)*z a := by
    have hswap : (∑ i, (v i : ℝ)*(∑ a, (k i a : ℝ)*z a)) =
        ∑ a, (∑ i, (v i : ℝ)*(k i a : ℝ))*z a := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    simp_rw [hrep, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hswap, ← Finset.sum_mul]
    simp only [U, d₀, Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_mul,
      sub_mul, Finset.sum_sub_distrib]
    linear_combination hrel
  have hnonzero (c : Fin 8 → ℤ) (hc : c ≠ 0) : (∑ i, (c i : ℝ)*Λ i) ≠ 0 := by
    intro hz
    apply hc
    funext i
    have hh := Fintype.linearIndependent_iff.mp hΛ (fun i => (c i : ℚ))
      (by simpa only [Rat.smul_def, Rat.cast_intCast] using hz) i
    exact_mod_cast hh
  by_cases hU0 : U = 0
  · have hvne : v ≠ 0 := by
      intro hv0
      have hv₀0 : v₀ = 0 := by simpa only [U, hv0, Pi.zero_apply, sum_const_zero, add_zero] using hU0
      exact hne.elim (fun h => h hv₀0) (fun h => h hv0)
    refine ⟨0,v,0,d₀,hnonzero v hvne,?_,?_,?_,?_⟩
    · intro i
      exact (hv i).trans (by nlinarith only [hV])
    · simp only [Int.cast_zero, abs_zero]
      positivity
    · intro a
      exact (hd₀ a).trans (by nlinarith only [mul_nonneg hN0 hV])
    · simpa only [hU0,Int.cast_zero,neg_zero,zero_mul,zero_add] using hid
  · let C : Fin 8 → Fin 8 → ℤ := fun j => Pi.single j U-v
    have hex : ∃ j, C j ≠ 0 := by
      by_contra! hz
      have hz₀ := congrFun (hz 0) 0
      have hz₁ := congrFun (hz 1) 0
      norm_num [C, Pi.single_apply] at hz₀ hz₁
      exact hU0 (by omega)
    obtain ⟨j,hj⟩ := hex
    let e : ℤ := U*p j
    let d : κ → ℤ := fun a => U*k j a-d₀ a
    refine ⟨j,C j,e,d,hnonzero (C j) hj,?_,?_,?_,?_⟩
    · intro i
      have hb : |(((Pi.single j U : Fin 8 → ℤ) i : ℤ) : ℝ)| ≤ 9*V := by
        by_cases h : i=j
        · subst i
          simpa using hU
        · simpa [Pi.single_apply,h] using (show 0≤9*V by positivity)
      change |((((Pi.single j U : Fin 8 → ℤ) i-v i) : ℤ) : ℝ)| ≤ _
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith only [hb,hv i])
    · dsimp only [e]
      rw [Int.cast_mul, abs_mul]
      have hh := mul_le_mul hU (hp j) (abs_nonneg _) (by positivity : 0≤9*V)
      nlinarith only [hh]
    · intro a
      dsimp only [d]
      rw [Int.cast_sub]
      have hh : |((U*k j a : ℤ) : ℝ)| ≤ 9*N*V := by
        rw [Int.cast_mul, abs_mul]
        have hh := mul_le_mul hU (hk j a) (abs_nonneg _) (by positivity : 0≤9*V)
        nlinarith only [hh]
      exact (abs_sub _ _).trans (by linarith only [hh,hd₀ a])
    · have hsum : (∑ i, (C j i : ℝ)*Λ i) = (U : ℝ)*Λ j - ∑ i, (v i : ℝ)*Λ i := by
        simp only [C, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
          Pi.single_apply, apply_ite, Int.cast_zero, ite_mul, zero_mul]
        simp
      rw [hsum,hid,hrep j]
      simp only [e,d,Int.cast_mul,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,
        mul_sub, mul_add, Finset.mul_sum, mul_assoc]
      ring

abbrev WeightedNearbyPowerData.SmallLogIndex {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) := Fin 8 ⊕ (Σ i : Fin 8, W.primes i)

def WeightedNearbyPowerData.smallLogBase {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : W.SmallLogIndex → ℕ
  | .inl i => W.cofactor i
  | .inr ⟨_,p⟩ => p

def WeightedNearbyPowerData.smallLogCoefficient {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (i : Fin 8) : W.SmallLogIndex → ℤ
  | .inl j => if j=i then 1 else 0
  | .inr ⟨j,p⟩ => if j=i then W.exponent i p else 0

/-- Replacing each extracted root by its full power preserves dependence
modulo the small logarithms and keeps all base heights at most `2 log s`. -/
def WeightedNearbyPowerData.powerLogBase {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : W.LogIndex → ℕ
  | .inl _ => W.node 0
  | .inr (.inl i) => W.root i^W.width i
  | .inr (.inr (.inl i)) => W.cofactor i
  | .inr (.inr (.inr ⟨_,p⟩)) => p

theorem WeightedNearbyPowerData.powerLogBase_pos {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hs : 0 < s) :
    ∀ a, 0 < W.powerLogBase a
  | .inl _ => hs.trans_le (W.node_lower 0)
  | .inr (.inl i) => pow_pos (W.root_pos i) _
  | .inr (.inr (.inl i)) => W.cofactor_pos i
  | .inr (.inr (.inr ⟨i,p⟩)) => (W.primes_prime i p p.property).pos

theorem WeightedNearbyPowerData.powerLogBase_factorization_le
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 3 ≤ n) (hs : 0 < s) (hL : 2*Real.log n ≤ Real.log s)
    (hH : H ≤ Real.log s) (a : W.LogIndex) (p : ℕ) :
    ((W.powerLogBase a).factorization p : ℝ) ≤ 4*Real.log s := by
  rcases a with a | i | i | ⟨i,q⟩
  · exact W.logBase_factorization_le hn hs hL hH (.inl a) p
  · have hp := W.root_power_le_node i
    have hh : Real.log (W.root i^W.width i : ℕ) ≤ 2*Real.log s := by
      calc
        _ ≤ Real.log (W.node i.succ) := Real.log_le_log
          (by exact_mod_cast pow_pos (W.root_pos i) (W.width i)) (by exact_mod_cast hp)
        _ ≤ Real.log ((s : ℝ)+n) := Real.log_le_log
          (by exact_mod_cast hs.trans_le (W.node_lower i.succ))
          (by exact_mod_cast W.node_upper i.succ)
        _ ≤ _ := (nearby_log_height_domain hn hs hL).2.2.2
    have hv := nat_factorization_log_two_le (pow_pos (W.root_pos i) (W.width i)) p
    have hv0 : (0 : ℝ) ≤ (W.root i^W.width i).factorization p := Nat.cast_nonneg _
    change ((W.root i^W.width i).factorization p : ℝ) ≤ _
    nlinarith [Real.log_two_gt_d9]
  · exact W.logBase_factorization_le hn hs hL hH (.inr (.inr (.inl i))) p
  · exact W.logBase_factorization_le hn hs hL hH (.inr (.inr (.inr ⟨i,q⟩))) p

theorem WeightedNearbyPowerData.smallLogCoefficient_le
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H) (hn : 1 ≤ n)
    (i : Fin 8) (a : W.SmallLogIndex) : |(W.smallLogCoefficient i a : ℝ)| ≤ n := by
  rcases a with j | ⟨j,p⟩
  · dsimp only [smallLogCoefficient]
    split_ifs <;> norm_num
    exact_mod_cast hn
  · dsimp only [smallLogCoefficient]
    split_ifs with h
    · subst j
      simpa only [Int.cast_natCast,Nat.abs_cast] using
        (show (W.exponent i p : ℝ) ≤ n by exact_mod_cast W.exponent_le i p p.property)
    · simp

theorem WeightedNearbyPowerData.logForm_eq_small_sum
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H) (i : Fin 8) :
    W.logForm i = (W.width i : ℝ)*Real.log (W.root i) +
      ∑ a, (W.smallLogCoefficient i a : ℝ)*Real.log (W.smallLogBase a) -
        Real.log (W.node 0) := by
  rw [W.logForm_eq]
  simp [smallLogCoefficient,smallLogBase,Fintype.sum_sigma]
  rw [Finset.sum_attach (W.primes i)
    (fun p : ℕ => (W.exponent i p : ℝ)*Real.log p)]
  ring

/-- A nontrivial mixed integral relation gives one nearby form with only
one large logarithmic base and at most twenty-four small bases. -/
theorem WeightedNearbyPowerData.eliminate_power_log_relation
    {n s : ℕ} {H V : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 1 ≤ n) (hs : 0 < s) (hV : 0 ≤ V)
    (v : W.LogIndex → ℤ) (hv : ∀ a, |(v a : ℝ)| ≤ V)
    (hrel : (∑ a, (v a : ℝ)*Real.log (W.powerLogBase a)) = 0)
    (hne : v (.inl ()) ≠ 0 ∨ (fun i => v (.inr (.inl i))) ≠ 0) :
    ∃ j : Fin 8, ∃ c : Fin 8 → ℤ, ∃ e : ℤ, ∃ d : W.SmallLogIndex → ℤ,
      (∑ i, (c i : ℝ)*W.logForm i) ≠ 0 ∧
      (∀ i, |(c i : ℝ)| ≤ 10*V) ∧ |(e : ℝ)| ≤ 9*n*V ∧
      (∀ a, |(d a : ℝ)| ≤ 18*n*V) ∧
      (∑ i, (c i : ℝ)*W.logForm i) =
        (e : ℝ)*Real.log (W.root j) + ∑ a, (d a : ℝ)*Real.log (W.smallLogBase a) := by
  apply eliminate_nearby_mixed_relation (Real.log (W.node 0))
    (fun i => Real.log (W.root i)) (fun a => Real.log (W.smallLogBase a))
    (fun i => (W.width i : ℤ)) W.smallLogCoefficient W.logForm
    (W.logForm_linearIndependent hs)
    (fun i => by simpa only [Int.cast_natCast] using W.logForm_eq_small_sum i)
    (v (.inl ())) (fun i => v (.inr (.inl i))) (fun a => v (.inr (.inr a)))
    ?_ hne (by exact_mod_cast hn) hV
    (fun i => by simpa only [Int.cast_natCast,Nat.abs_cast] using
      (show (W.width i : ℝ) ≤ n by exact_mod_cast W.width_upper i))
    (W.smallLogCoefficient_le hn) (hv (.inl ()))
    (fun i => hv (.inr (.inl i))) (fun a => hv (.inr (.inr a)))
  simpa only [Fintype.sum_sum_type,Fintype.sum_unique,powerLogBase,smallLogBase,
    Nat.cast_pow,Real.log_pow,Int.cast_natCast,mul_assoc,add_assoc] using hrel

def nearbyRelationHeight (s : ℕ) : ℝ := 34*(132*Real.log s)^33

/-- Any rational dependence involving a large base produces a nonzero
small form with one extracted root. The new coefficients are polynomial
in `n` and `log s`, uniformly in the original rational dependence. -/
theorem WeightedNearbyPowerData.exists_one_root_form_of_power_log_relation
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 3 ≤ n) (hs : 0 < s) (hL : 2*Real.log n ≤ Real.log s)
    (hH : H ≤ Real.log s) (q : W.LogIndex → ℚ)
    (hq : (∑ a, q a • Real.log (W.powerLogBase a)) = 0)
    (hne : q (.inl ()) ≠ 0 ∨ (fun i => q (.inr (.inl i))) ≠ 0) :
    ∃ j : Fin 8, ∃ e : ℤ, ∃ d : W.SmallLogIndex → ℤ,
      (e : ℝ)*Real.log (W.root j) + ∑ a, (d a : ℝ)*Real.log (W.smallLogBase a) ≠ 0 ∧
      |(e : ℝ)| ≤ 18*n*nearbyRelationHeight s ∧
      (∀ a, |(d a : ℝ)| ≤ 18*n*nearbyRelationHeight s) ∧
      |(e : ℝ)*Real.log (W.root j) + ∑ a, (d a : ℝ)*Real.log (W.smallLogBase a)| ≤
        80*nearbyRelationHeight s*n/s := by
  have hL2 : 2 ≤ Real.log s := (nearby_log_height_domain hn hs hL).2.1
  have hlarge : ∃ l : W.LogIndex, q l ≠ 0 ∧
      (l = .inl () ∨ ∃ i, l = .inr (.inl i)) := by
    rcases hne with h | h
    · exact ⟨.inl (),h,Or.inl rfl⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact ⟨.inr (.inl i),hi,Or.inr ⟨i,rfl⟩⟩
  obtain ⟨l,hql,hl⟩ := hlarge
  obtain ⟨v,hvl,hvb,hvrel⟩ := bounded_nat_log_relation_at_nonzero_coordinate
    W.powerLogBase (W.powerLogBase_pos hs) W.logIndex_card_le
    (by linarith : 1 ≤ 4*Real.log s)
    (W.powerLogBase_factorization_le hn hs hL hH) q hq l hql
  have hheight : (34 : ℝ)*(33 : ℕ).factorial*(4*Real.log s)^33 ≤ nearbyRelationHeight s := by
    have hh := mul_le_mul_of_nonneg_left
      (bounded_rank_factorial_height (le_refl 33) hL2) (by norm_num : (0 : ℝ) ≤ 34)
    simpa only [nearbyRelationHeight,mul_assoc] using hh
  have hv (a) : |(v a : ℝ)| ≤ nearbyRelationHeight s := (hvb a).trans hheight
  have hvne : v (.inl ()) ≠ 0 ∨ (fun i => v (.inr (.inl i))) ≠ 0 := by
    rcases hl with rfl | ⟨i,rfl⟩
    · exact Or.inl hvl
    · right
      intro hz
      exact hvl (congrFun hz i)
  have hV : 0 ≤ nearbyRelationHeight s := by unfold nearbyRelationHeight; positivity
  obtain ⟨j,c,e,d,hcne,hc,he,hd,heq⟩ := W.eliminate_power_log_relation
    (by omega) hs hV v hv hvrel hvne
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsmall : |∑ i, (c i : ℝ)*W.logForm i| ≤ 80*nearbyRelationHeight s*n/s := by
    calc
      _ ≤ ∑ i, |(c i : ℝ)*W.logForm i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 8, (10*nearbyRelationHeight s)*((n : ℝ)/s) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hc i) (W.logForm_small hs i).2 (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  refine ⟨j,e,d,?_,?_,hd,?_⟩
  · rwa [← heq]
  · exact he.trans (by nlinarith only [mul_nonneg hn0 hV])
  · rwa [← heq]

/-- The rational span of all cofactor and exceptional-prime logarithms. -/
def WeightedNearbyPowerData.smallLogSpan {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range (fun a : W.SmallLogIndex => Real.log (W.smallLogBase a)))

/-- The reference and the eight full extracted powers. -/
def WeightedNearbyPowerData.largePowerBase {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : Fin 9 → ℕ :=
  Fin.cons (W.node 0) (fun i => W.root i^W.width i)

/-- The reference and the eight extracted roots. -/
def WeightedNearbyPowerData.largeLogBase {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : Fin 9 → ℕ :=
  Fin.cons (W.node 0) W.root

/-- Vanishing of all large coefficients in rational relations is exactly
the independence needed in the quotient by the small logarithms. -/
theorem WeightedNearbyPowerData.largePowerLog_quotient_independent
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hrel : ∀ q : W.LogIndex → ℚ,
      (∑ a, q a • Real.log (W.powerLogBase a)) = 0 →
        q (.inl ()) = 0 ∧ ∀ i, q (.inr (.inl i)) = 0) :
    LinearIndependent ℚ (fun i => W.smallLogSpan.mkQ (Real.log (W.largePowerBase i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hmem : (∑ i, c i • Real.log (W.largePowerBase i)) ∈ W.smallLogSpan := by
    apply (Submodule.Quotient.mk_eq_zero W.smallLogSpan).mp
    change W.smallLogSpan.mkQ (∑ i, c i • Real.log (W.largePowerBase i)) = 0
    simpa only [map_sum,map_smul] using hc
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  let q : W.LogIndex → ℚ
    | .inl _ => c 0
    | .inr (.inl j) => c j.succ
    | .inr (.inr a) => -b a
  have heq : (∑ a, q a • Real.log (W.powerLogBase a)) =
      (∑ i, c i • Real.log (W.largePowerBase i)) -
        ∑ a, b a • Real.log (W.smallLogBase a) := by
    rw [Fin.sum_univ_succ]
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,q,powerLogBase,
      largePowerBase,Fin.cons_zero,Fin.cons_succ,smallLogBase,neg_smul,
      Finset.sum_neg_distrib]
    abel
  have hq : (∑ a, q a • Real.log (W.powerLogBase a)) = 0 := by
    rw [heq,← hb,sub_self]
  obtain ⟨h₀,h₁⟩ := hrel q hq
  exact Fin.cases h₀ (fun j => h₁ j) i

/-- Nonzero widths permit replacing the full powers by their extracted
roots in the literal quotient-space independence statement. -/
theorem WeightedNearbyPowerData.largeLog_quotient_independent
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H) (hn : 1 ≤ n)
    (hrel : ∀ q : W.LogIndex → ℚ,
      (∑ a, q a • Real.log (W.powerLogBase a)) = 0 →
        q (.inl ()) = 0 ∧ ∀ i, q (.inr (.inl i)) = 0) :
    LinearIndependent ℚ (fun i => W.smallLogSpan.mkQ (Real.log (W.largeLogBase i))) := by
  have hw (i : Fin 8) : (W.width i : ℚ) ≠ 0 := by
    have hh := W.width_lower i
    exact_mod_cast (show W.width i ≠ 0 by omega)
  let u : Fin 9 → ℚˣ := Fin.cons 1 (fun i => Units.mk0 (W.width i : ℚ) (hw i))
  have hscale (i : Fin 9) : W.smallLogSpan.mkQ (Real.log (W.largePowerBase i)) =
      u i • W.smallLogSpan.mkQ (Real.log (W.largeLogBase i)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [largePowerBase,largeLogBase,u,Fin.cons_zero,one_smul]
    · simp only [largePowerBase,largeLogBase,u,Fin.cons_succ,Nat.cast_pow,
        Real.log_pow,Units.smul_def,Units.val_mk0]
      rw [← map_smul]
      simp only [Rat.smul_def,Rat.cast_natCast]
  have hh := (W.largePowerLog_quotient_independent hrel).units_smul (fun i => (u i)⁻¹)
  convert hh using 1
  funext i
  rw [Pi.smul_apply',hscale,inv_smul_smul]

end Laguerre
