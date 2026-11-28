import Laguerre.NearbyAlternatingWitness
import Laguerre.NearbyLoxtonReduction
import Laguerre.UniformIrreducibility

/-!
# Classification-free alternating containment in a logarithmic height window

This is the seventh-power instance of the manuscript's Newton-node
criterion and polynomial-height exclusion. The input is the literal
simultaneous rational logarithm lower bound. The prime-width arithmetic,
independent-node data, actual Newton divisibility, and Jordan theorem
are proved internally. Irreducibility remains an explicit premise of
the alternating conclusion.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial Filter Real Asymptotics

/-- In the entire seventh-power logarithmic window, the weighted-powers
estimate gives actual alternating containment without a classification
or a separate primitivity hypothesis. -/
theorem exists_containsAlternating_of_weighted_powers_seventh
    (hW : WeightedNearbyPowerEstimate) :
    ∃ N:ℕ,∀ n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→Irreducible (H n (s:ℚ))→
      ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Nw,hw⟩ := exists_nearbyPowerWitness_of_not_containsAlternating
  obtain ⟨Ne,he⟩ := exists_no_nearbyPowerWitness_of_weighted_powers_seventh hW
  refine ⟨max Nw Ne,?_⟩
  intro n s hn hs hlo hhi hf
  by_contra hnot
  obtain ⟨W⟩ := hw n s ((le_max_left ..).trans hn) hs hlo hf hnot
  exact he n s ((le_max_right ..).trans hn) hs hlo hhi W

/-- The classification-free alternating conclusion in this window
needs only the precise simultaneous logarithmic-form input. -/
theorem exists_containsAlternating_of_simultaneous_logarithms_seventh
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N:ℕ,∀ n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→Irreducible (H n (s:ℚ))→
      ContainsAlternating (H n (s:ℚ)) :=
  exists_containsAlternating_of_weighted_powers_seventh
    (weightedNearbyPowerEstimate_of_simultaneous_logarithms hSL)

/-- The two arithmetic conclusions in the seventh-power logarithmic
window follow from the prime-logarithm Matveev input and the simultaneous
input alone. No finite-group classification is assumed. -/
theorem exists_seventh_logarithmic_arithmetic
    (hMat : MatveevPrimeEstimate) (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N:ℕ,∀ n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→
      Irreducible (H n (s:ℚ)) ∧ ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Ni,hi⟩ := uniform_irreducible_of_matveev hMat
  obtain ⟨Ng,hg⟩ := exists_containsAlternating_of_simultaneous_logarithms_seventh hSL
  refine ⟨max Ni Ng,?_⟩
  intro n s hn hs hlo hhi
  have hirr := hi n s ((le_max_left ..).trans hn) hs
  exact ⟨hirr,hg n s ((le_max_right ..).trans hn) hs hlo hhi hirr⟩

end Laguerre
