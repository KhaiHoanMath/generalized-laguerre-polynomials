import PrimeCycleJordan.PCycleJordan
import Laguerre.CubicPrimitivity

/-!
# Alternating containment throughout the cubic parameter range

The general prime-cycle Jordan theorem is independently proved in
`PrimeCycleJordan.PCycleJordan`. We apply it to the actual faithful Galois
action on the complex roots. The conclusion uses irreducibility, with no
primitive-to-alternating input from the manuscript.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter MulAction Equiv

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- A primitive rational root action containing a sufficiently large prime-order
element contains the alternating group, provided the prime leaves at least
three fixed points. -/
theorem containsAlternating_of_primitive_large_prime {f : ℚ[X]}
    (hf : Irreducible f)
    (hprim : IsPreprimitive f.Gal (f.rootSet ℂ))
    {p : ℕ} (hp : p.Prime) (hlarge : f.natDegree < 2*p)
    (hfixed : p+3 ≤ f.natDegree) (hdiv : p ∣ Nat.card f.Gal) :
    ContainsAlternating f := by
  classical
  let _ : IsPreprimitive f.Gal (f.rootSet ℂ) := hprim
  let ρ := Gal.galActionHom f ℂ
  let G : Subgroup (Perm (f.rootSet ℂ)) := ρ.range
  let φ : f.Gal →* G := ρ.rangeRestrict
  have hG : IsPreprimitive G (f.rootSet ℂ) :=
    IsPreprimitive.of_surjective (φ := ⇑φ) (f := ⟨id, fun _ _ => rfl⟩)
      Function.surjective_id
  have hcard : Nat.card (f.rootSet ℂ) = f.natDegree := by
    rw [Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _)]
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := f.Gal) p hdiv
  have hord : orderOf (ρ g) = p :=
    (orderOf_injective ρ (Gal.galActionHom_injective _ _) g).trans hg
  have hcycle : (ρ g).IsCycle := Perm.isCycle_of_prime_order' (hord ▸ hp) (by
    rw [hord, ← Nat.card_eq_fintype_card, hcard]
    exact hlarge)
  change alternatingGroup (f.rootSet ℂ) ≤ G
  exact CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    hG hp (by rwa [hcard]) hcycle (hcycle.orderOf.symm.trans hord) ⟨g,rfl⟩

/-- Actual alternating containment, uniformly in every positive integral
parameter in the cubic range, conditional only on irreducibility. -/
theorem eventually_cubic_containsAlternating :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      Irreducible (H n (s:ℚ)) → ContainsAlternating (H n (s:ℚ)) := by
  filter_upwards [eventually_cubic_has_prime_cycle,
    eventually_cubic_galois_primitive] with n hcycle hprim
  intro s hs hsmall hf
  obtain ⟨p,hp,hlarge,hfixed,hdiv,_⟩ := hcycle s hs hsmall
  apply containsAlternating_of_primitive_large_prime hf (hprim s hs hsmall hf) hp
  · simp only [natDegree_H]
    omega
  · simpa only [natDegree_H] using hfixed
  · exact hdiv

/-- A single absolute threshold for alternating containment throughout
the cubic range, conditional only on irreducibility. -/
theorem exists_cubic_containsAlternating :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      Irreducible (H n (s:ℚ)) → ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_cubic_containsAlternating
  exact ⟨N,fun n s hn => hN n hn s⟩

end Laguerre
