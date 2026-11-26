import Laguerre.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# A relation on ordered Laguerre root tuples

Vieta's first two formulas give the parameter-independent quadratic
hypersurface in the remark on varying all parameters in a fixed degree.
-/

namespace Laguerre
open Polynomial

private theorem square_sum_relation {K : Type*} [CommRing K] (r : Multiset K) :
    r.sum^2 = (r.map (· ^ 2)).sum + 2*r.esymm 2 := by
  induction r using Multiset.induction with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right 1]
  | cons a r ih =>
    have he : (a ::ₘ r).esymm 2 = r.esymm 2 + a*r.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]
      simpa using (Multiset.sum_map_mul_left (s := r) (a := a) (f := id))
    simp only [he, Multiset.sum_cons, Multiset.map_cons]
    linear_combination ih

/-- The actual multiset of all roots of a split Laguerre polynomial
satisfies the hypersurface equation in Section 6, with multiplicities. -/
theorem ordered_root_relation {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n)
    (s : K) (hs : (H n s).Splits) :
    let r := (H n s).roots
    r.sum^2 - n*(r.map (· ^ 2)).sum + n*(n-1)*r.sum = 0 := by
  let r := (H n s).roots
  have one : r.sum = -(n*s) := by
    have he := hs.nextCoeff_eq_neg_sum_roots_of_monic (monic_H n s)
    rw [nextCoeff_of_natDegree_pos (by rw [natDegree_H]; omega), natDegree_H,
      coeff_H_desc n 1 s (by omega)] at he
    simpa [rising, r] using congrArg Neg.neg he.symm
  have two : r.esymm 2 = ((n:K)*(n-1)/2)*(s*(s+1)) := by
    have he := coeff_eq_esymm_roots_of_splits hs (k := n-2) (by rw [natDegree_H]; omega)
    rw [natDegree_H, Nat.sub_sub_self hn, (monic_H n s).leadingCoeff,
      coeff_H_desc _ _ _ hn, Nat.cast_choose_two] at he
    simpa [r, rising] using he.symm
  have he := square_sum_relation r
  rw [one, two] at he
  change r.sum^2 - n*(r.map (· ^ 2)).sum + n*(n-1)*r.sum = 0
  rw [one]
  linear_combination (n : K)*he

end Laguerre
