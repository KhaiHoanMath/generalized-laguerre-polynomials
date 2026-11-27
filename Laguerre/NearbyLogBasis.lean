import Laguerre.NearbyLogCoordinates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The original bounded list of nearby logarithmic bases

The reference node, extracted roots, cofactors and exceptional primes
form a list of at most 33 positive integers. Each of the eight forms
uses at most five terms, giving the sharp common-denominator coefficient
bound needed in the simultaneous logarithmic-form reduction.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

abbrev WeightedNearbyPowerData.LogIndex {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) :=
  Unit ⊕ (Fin 8 ⊕ (Fin 8 ⊕ (Σ i:Fin 8,W.primes i)))

def WeightedNearbyPowerData.logBase {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : W.LogIndex→ℕ
  | .inl _ => W.node 0
  | .inr (.inl i) => W.root i
  | .inr (.inr (.inl i)) => W.cofactor i
  | .inr (.inr (.inr ⟨_,p⟩)) => p

def WeightedNearbyPowerData.logCoefficient {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (i:Fin 8) : W.LogIndex→ℤ
  | .inl _ => -1
  | .inr (.inl j) => if j=i then W.width i else 0
  | .inr (.inr (.inl j)) => if j=i then 1 else 0
  | .inr (.inr (.inr ⟨j,p⟩)) => if j=i then W.exponent i p else 0

theorem WeightedNearbyPowerData.logIndex_card_le {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) : Fintype.card W.LogIndex≤33 := by
  have h : (∑i:Fin 8,(W.primes i).card)≤16 := by
    calc
      _ ≤ ∑_i:Fin 8,2 := Finset.sum_le_sum (fun i _=>W.prime_count i)
      _ = 16 := by norm_num
  simpa only [WeightedNearbyPowerData.LogIndex,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_unit,Fintype.card_fin,Fintype.card_coe] using
    (show 1+(8+(8+∑i:Fin 8,(W.primes i).card))≤33 by omega)

theorem WeightedNearbyPowerData.logBase_pos {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hs : 0<s) : ∀a:W.LogIndex,0<W.logBase a
  | .inl _ => hs.trans_le (W.node_lower 0)
  | .inr (.inl i) => W.root_pos i
  | .inr (.inr (.inl i)) => W.cofactor_pos i
  | .inr (.inr (.inr ⟨i,p⟩)) => (W.primes_prime i p p.property).pos

theorem WeightedNearbyPowerData.logForm_eq_original_sum {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (i:Fin 8) :
    W.logForm i=∑a:W.LogIndex,(W.logCoefficient i a:ℝ)*Real.log (W.logBase a) := by
  rw [W.logForm_eq]
  simp [WeightedNearbyPowerData.logCoefficient,WeightedNearbyPowerData.logBase,
    Fintype.sum_sigma]
  rw [show (∑x∈(W.primes i).attach,(W.exponent i x:ℝ)*Real.log (x:ℕ))=
    ∑x∈W.primes i,(W.exponent i x:ℝ)*Real.log x from
      Finset.sum_attach (W.primes i) (fun x:ℕ=>(W.exponent i x:ℝ)*Real.log x)]
  ring

theorem WeightedNearbyPowerData.logCoefficient_mass_le {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hn : 1≤n) (i:Fin 8) :
    (∑a:W.LogIndex,|(W.logCoefficient i a:ℝ)|)≤5*(n:ℝ) := by
  have hp : (∑p:W.primes i,(W.exponent i p:ℝ))≤2*(n:ℝ) := by
    calc
      _ ≤ ∑_p:W.primes i,(n:ℝ) := Finset.sum_le_sum
        (fun p _=>by exact_mod_cast W.exponent_le i p p.property)
      _ = ((W.primes i).card:ℝ)*n := by simp
      _ ≤ 2*(n:ℝ) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast W.prime_count i) (Nat.cast_nonneg _)
  have hw : (W.width i:ℝ)≤n := by exact_mod_cast W.width_upper i
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have heq : (∑a:W.LogIndex,|(W.logCoefficient i a:ℝ)|)=
      2+(W.width i:ℝ)+∑p:W.primes i,(W.exponent i p:ℝ) := by
    simp [WeightedNearbyPowerData.logCoefficient,Fintype.sum_sigma,apply_ite]
    ring
  rw [heq]
  linarith

end Laguerre
