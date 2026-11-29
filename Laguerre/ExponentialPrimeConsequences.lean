import Laguerre.ExponentialPrimeLogarithms
import Laguerre.MultiformGaloisConsequences

/-!
# Theorem 1.1 from a flexible scalar prime estimate

The Galois implication is unconditional. The remaining irreducibility
argument tolerates any absolute exponential rank constant and any fixed
power of the coefficient and radical logarithms. This file makes that
precise, so no particular numerical Matveev constant is required by the
family theorem.
-/

noncomputable section
namespace Laguerre
open Real Polynomial UniqueFactorizationMonoid

/-- Polynomially bounded denominators are permitted by the flexible
prime-logarithm estimate. -/
theorem rational_large_parameter_of_exponential_prime {C : ℝ} {k : ℕ}
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate C k)
    {A ε : ℝ} (hA : 0≤A) (hε : 0<ε) :
    ∃ N : ℕ,2≤N ∧ ∀ n a b : ℕ,N≤n → 0<a → 0<b → a.Coprime b →
      (b : ℝ)≤(n : ℝ)^A → (n : ℝ)^ε≤log a → Irreducible (scaledH n (a : ℚ) b) :=
  rational_large_parameter_of_nearby_height
    (fun _ hη=>nearby_height_of_exponential_prime hC hEstimate hη) hA hε

/-- Reducibility forces a uniformly subpolynomial parameter height. -/
theorem reducible_height_of_exponential_prime {C : ℝ} {k : ℕ}
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate C k)
    {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → ¬Irreducible (H n (s : ℚ)) →
      log s<(n : ℝ)^ε := by
  obtain ⟨N,_,hh⟩ := rational_large_parameter_of_exponential_prime hC hEstimate (A:=0) le_rfl hε
  refine ⟨N,?_⟩
  intro n s hn hs hred
  by_contra! hbig
  have hi := hh n s 1 hn hs (by decide) (by simp) (by simp) hbig
  have he : scaledH n (s : ℚ) 1=H n (s : ℚ) := by simpa using scaledH_mul n (s : ℚ) 1
  exact hred (by simpa [he] using hi)

/-- The scalar estimate supplies the sole remaining input to uniform
irreducibility for positive integral parameters. -/
theorem uniform_irreducible_of_exponential_prime {C : ℝ} {k : ℕ}
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate C k) :
    ∃ N : ℕ,∀ n s : ℕ,N≤n → 0<s → Irreducible (H n (s : ℚ)) := by
  obtain ⟨Nh,hh⟩ := reducible_height_of_exponential_prime hC hEstimate
    (ε:=1/8) (by norm_num)
  obtain ⟨Ns,hs⟩ := exists_small_parameter_irreducible
  refine ⟨max Nh (max Ns (3^10000)),?_⟩
  intro n s hn hspos
  obtain ⟨hn0,hu⟩ := log_degree_of_exp_threshold (show 3^10000≤n by omega)
  exact irreducible_from_two_estimates n s hn0 hspos hu
    (hs n s (by omega) hspos) (hh n s (by omega) hspos)

/-- Theorem 1.1 with the weaker, flexible scalar estimate as its sole
remaining input. The simultaneous estimate is already proved. -/
theorem uniform_from_exponential_prime {C : ℝ} {k : ℕ}
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate C k) :
    ∃ N : ℕ,UniformFrom N := by
  obtain ⟨Ni,hi⟩ := uniform_irreducible_of_exponential_prime hC hEstimate
  obtain ⟨Ng,hg⟩ := exists_containsAlternating_of_irreducible
  refine ⟨max Ni Ng,?_⟩
  intro n s hn hs
  have hirred := hi n s (by omega) hs
  exact ⟨hirred,hg n s (by omega) hs hirred⟩

end Laguerre
