import Laguerre.CubicAlternating

/-!
# A direct prime-denominator criterion for the actual Laguerre action

A prime divisor of a node's reduced Newton denominator, larger than half
the degree and leaving at least three fixed points, supplies a single
prime cycle. Irreducibility then gives primitivity and Jordan's theorem
gives alternating containment. No separate primitivity hypothesis occurs.
-/

noncomputable section
namespace Laguerre
open Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A single admissible prime denominator already forces alternating
containment in the actual irreducible root action. -/
theorem containsAlternating_of_node_prime_denominator {n s p j P : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (hp : p.Prime) (hnp : n<p)
    (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hlarge : n<2*P) (hfixed : P+3≤n)
    (hwidth : P∣n-j) (hval : ¬P∣(s+j).factorization p) :
    ContainsAlternating (H n (s:ℚ)) := by
  have horder : P∣Nat.card (H n (s:ℚ)).Gal :=
    (hP.dvd_mul.mp (hwidth.trans
      (Newton.node_degree_dvd_galois_order hp hnp hs hj hnode))).resolve_left hval
  have hprim := root_action_primitive_of_large_prime_dvd hf hP
    (by simpa only [natDegree_H] using hlarge) horder
  exact containsAlternating_of_primitive_large_prime hf hprim hP
    (by simpa only [natDegree_H] using hlarge)
    (by simpa only [natDegree_H] using hfixed) horder

end Laguerre
