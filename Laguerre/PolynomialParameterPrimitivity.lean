import Laguerre.PolynomialParameterComparison
import Laguerre.SubexponentialArithmetic
import Laguerre.PolynomialOddNodes
import Laguerre.CoprimeInertiaPackets

/-!
# Primitivity and double transitivity in every fixed polynomial range

The already proved subexponential range supplies actual irreducibility
and primitivity. Above the cubic range, a factorial-step progression
supplies a proper odd packet whose slope numerator is coprime to its
width. Its inertia is transitive, so Jordan's fixing-subgroup theorem
gives double transitivity. The degree threshold depends on the fixed
polynomial exponent, and is uniform in the positive integral parameter.
-/

namespace Laguerre
open Polynomial MulAction Filter
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Every fixed polynomial parameter range has unconditional
irreducibility and actual Galois primitivity in sufficiently large degree. -/
theorem exists_polynomial_parameter_irreducible_primitive (A : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → s ≤ n^A →
      Irreducible (H n (s : ℚ)) ∧
        IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Ni, hi⟩ := exists_subexponential_parameter_irreducible_primitive
  obtain ⟨Nc, hc⟩ := eventually_atTop.mp (eventually_polynomial_parameter_log_lt A)
  refine ⟨max Ni Nc, ?_⟩
  intro n s hn hs hsA
  exact hi n s (by omega) hs (hc n (by omega) s hs hsA)

/-- Above the cubic boundary, every fixed polynomial range has
unconditional double transitivity on the actual complex roots. -/
theorem exists_polynomial_parameter_two_pretransitive (A : ℕ) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → s ≤ n^A →
      (n : ℝ)^3/(10*Real.log n) < s →
      Irreducible (H n (s : ℚ)) ∧
        IsMultiplyPretransitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) 2 := by
  obtain ⟨Ni, hi⟩ := exists_polynomial_parameter_irreducible_primitive A
  obtain ⟨Nn, hn⟩ := exists_polynomial_odd_node (A+2) 2 (by omega) (by decide)
  refine ⟨max 2 (max Ni Nn), ?_⟩
  intro n s hN hs hsA hlarge
  obtain ⟨hirr, hprim⟩ := hi n s (by omega) hs hsA
  have hsum : s+n ≤ n^(A+2) := add_degree_le_polynomial_bound (by omega) hsA
  obtain ⟨p, j, hp, hnp, hj, hnode, hwidth, _, hsize, _, _, hcop⟩ :=
    hn n s (by omega) hs hlarge hsum
  exact ⟨hirr, two_pretransitive_of_coprime_node hirr hprim hp hnp hs hj hnode hcop
    (by omega) (by omega)⟩

end Laguerre
