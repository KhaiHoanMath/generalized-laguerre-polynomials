import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse values of bounded orbit histograms

A histogram with at most `T` total mass and `ℓ` coordinates has at most
`choose(T+ℓ,ℓ)` possible values under any function. A uniform binomial
comparison makes this small relative to `choose(m,ℓ)` when `T` is a small
proportion of `m` and `2≤ℓ<m/2`.
-/

noncomputable section
namespace Laguerre.Primitive
open Finset
open scoped Classical

/-- Integer-scaled comparison of two binomial coefficients. -/
theorem choose_scaled_le {q r a b ℓ : ℕ} (hrq : r≤q)
    (hab : a≤b) (hscale : q*a≤r*b) :
    q^ℓ*a.choose ℓ≤r^ℓ*b.choose ℓ := by
  induction ℓ generalizing a b with
  | zero => simp
  | succ ℓ ih =>
    by_cases ha : a<ℓ+1
    · simp [Nat.choose_eq_zero_of_lt ha]
    have ha1 : 1≤a := by omega
    have hb1 : 1≤b := by omega
    have hpred : q*(a-1)≤r*(b-1) := by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one]
      omega
    have hind := ih (Nat.sub_le_sub_right hab 1) hpred
    have hrecA := Nat.add_one_mul_choose_eq (a-1) ℓ
    have hrecB := Nat.add_one_mul_choose_eq (b-1) ℓ
    rw [Nat.sub_add_cancel ha1] at hrecA
    rw [Nat.sub_add_cancel hb1] at hrecB
    apply Nat.le_of_mul_le_mul_right (c := ℓ+1) _ (by omega)
    calc
      (q^(ℓ+1)*a.choose (ℓ+1))*(ℓ+1)
          = q^(ℓ+1)*(a*(a-1).choose ℓ) := by rw [hrecA]; ring
      _ = (q*a)*(q^ℓ*(a-1).choose ℓ) := by rw [pow_succ]; ring
      _ ≤ (r*b)*(r^ℓ*(b-1).choose ℓ) := Nat.mul_le_mul hscale hind
      _ = r^(ℓ+1)*(b*(b-1).choose ℓ) := by rw [pow_succ]; ring
      _ = (r^(ℓ+1)*b.choose (ℓ+1))*(ℓ+1) := by rw [hrecB]; ring

/-- A power comparison may be reduced to any smaller exponent when the
left scaling factor is at least the right one. -/
theorem scaled_power_drop {q r a b ℓ k : ℕ} (hq : 0<q)
    (hrq : r≤q) (hk : k≤ℓ) (h : q^ℓ*a≤r^ℓ*b) :
    q^k*a≤r^k*b := by
  have hp : r^(ℓ-k)≤q^(ℓ-k) := Nat.pow_le_pow_left hrq _
  apply Nat.le_of_mul_le_mul_left (c := q^(ℓ-k)) _ (pow_pos hq _)
  calc
    q^(ℓ-k)*(q^k*a) = q^ℓ*a := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hk]
    _ ≤ r^ℓ*b := h
    _ = r^(ℓ-k)*(r^k*b) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hk]
    _ ≤ q^(ℓ-k)*(r^k*b) := Nat.mul_le_mul_right _ hp

/-- A uniform sparse binomial bound. The constants are deliberately
simple: no limit or asymptotic estimate is needed. -/
theorem sparse_histogram_choose_bound {m ℓ T : ℕ}
    (hm : 25000000≤m) (hℓ : 2≤ℓ) (hhalf : 2*ℓ<m)
    (hT : 1000000*T≤4*m) :
    1000000^2*(T+ℓ).choose ℓ≤64*m.choose ℓ := by
  have hab : T+ℓ≤m := by omega
  by_cases hsmall : 1000000*ℓ≤4*m
  · have hs : 1000000*(T+ℓ)≤8*m := by omega
    have h := choose_scaled_le (ℓ:=ℓ) (by decide : 8≤1000000) hab hs
    simpa using scaled_power_drop (by decide : 0<1000000)
      (by decide : 8≤1000000) hℓ h
  · have hlarge : 100≤ℓ := by omega
    have hs : 4*(T+ℓ)≤3*m := by omega
    have h := choose_scaled_le (ℓ:=ℓ) (by decide : 3≤4) hab hs
    have h100 := scaled_power_drop (by decide : 0<4) (by decide : 3≤4) hlarge h
    have hconstant : 1000000^2*3^100≤64*4^100 := by norm_num
    apply Nat.le_of_mul_le_mul_left (c := 4^100) _ (by positivity)
    calc
      4^100*(1000000^2*(T+ℓ).choose ℓ)
          = 1000000^2*(4^100*(T+ℓ).choose ℓ) := by ring
      _ ≤ 1000000^2*(3^100*m.choose ℓ) := Nat.mul_le_mul_left _ h100
      _ = (1000000^2*3^100)*m.choose ℓ := by ring
      _ ≤ (64*4^100)*m.choose ℓ := Nat.mul_le_mul_right _ hconstant
      _ = 4^100*(64*m.choose ℓ) := by ring

/-- Values of `f` on all nonnegative integer vectors whose sum is at most
`T`, enumerated by adding one slack coordinate to a symmetric power. -/
def boundedSumValues (ℓ T : ℕ) (f : (Fin ℓ→ℕ)→ℕ) : Finset ℕ :=
  univ.image (fun s : Sym (Fin (ℓ+1)) T =>
    f (fun i=>((Sym.equivNatSumOfFintype (Fin (ℓ+1)) T) s).val i.succ))

/-- Every vector of bounded total mass occurs in this enumeration. -/
theorem mem_boundedSumValues {ℓ T : ℕ} (f : (Fin ℓ→ℕ)→ℕ)
    (v : Fin ℓ→ℕ) (hv : ∑i,v i≤T) : f v∈boundedSumValues ℓ T f := by
  let w : {w : Fin (ℓ+1)→ℕ // ∑i,w i=T} :=
    ⟨Fin.cons (T-∑i,v i) v,by simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      using Nat.sub_add_cancel hv⟩
  apply mem_image.mpr
  refine ⟨(Sym.equivNatSumOfFintype (Fin (ℓ+1)) T).symm w,mem_univ _,?_⟩
  simp only [Equiv.apply_symm_apply,w,Fin.cons_succ]

/-- Stars and bars bounds the number of candidate values, even when the
function is far from injective. -/
theorem boundedSumValues_card_le (ℓ T : ℕ) (f : (Fin ℓ→ℕ)→ℕ) :
    (boundedSumValues ℓ T f).card≤(T+ℓ).choose ℓ := by
  have h := card_image_le (s := (univ : Finset (Sym (Fin (ℓ+1)) T)))
    (f := fun s=>f (fun i=>((Sym.equivNatSumOfFintype (Fin (ℓ+1)) T) s).val i.succ))
  change (boundedSumValues ℓ T f).card≤(univ : Finset (Sym (Fin (ℓ+1)) T)).card at h
  rw [card_univ,Sym.card_sym_eq_choose,Fintype.card_fin,
    show ℓ+1+T-1=T+ℓ by omega,Nat.choose_symm_add] at h
  exact h

/-- An explicit sparse exceptional set containing the image of every
bounded histogram. This is independent of the orbit-counting function. -/
theorem exists_sparse_bounded_sum_values {m ℓ T : ℕ}
    (hm : 25000000≤m) (hℓ : 2≤ℓ) (hhalf : 2*ℓ<m)
    (hT : 1000000*T≤4*m) (f : (Fin ℓ→ℕ)→ℕ) :
    ∃ E : Finset ℕ, 1000000^2*E.card≤64*m.choose ℓ ∧
      ∀v:Fin ℓ→ℕ,(∑i,v i)≤T→f v∈E := by
  refine ⟨boundedSumValues ℓ T f,?_,fun v hv=>mem_boundedSumValues f v hv⟩
  exact (Nat.mul_le_mul_left _ (boundedSumValues_card_le ℓ T f)).trans
    (sparse_histogram_choose_bound hm hℓ hhalf hT)

/-- A sufficiently large subset degree forces sufficiently many base
letters. Keeping the cutoff symbolic avoids evaluating enormous powers. -/
theorem letters_ge_of_large_subset_degree {n m ℓ L : ℕ}
    (hdegree : n=m.choose ℓ) (hn : 2^L<n) : L≤m := by
  by_contra h
  have hm : m≤L := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hchoose := Nat.choose_le_two_pow m ℓ
  rw [hdegree] at hn
  exact (hchoose.trans hpow).not_gt hn

end Laguerre.Primitive
