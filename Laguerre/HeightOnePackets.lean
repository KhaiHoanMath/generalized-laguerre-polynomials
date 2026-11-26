import Laguerre.InertiaBlocks
import Laguerre.LaguerreEnergy
import Laguerre.InertiaField
import Laguerre.HeightOneNewton
import Laguerre.InertiaBridges
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Actual integral roots and valuation packets

The packet at a prime ideal consists of the roots reducing to zero.
Its cardinality is recovered from the common Newton slope and the constant
term, using only multiplicativity of the valuation.  Thus no comparison
between a chosen p-adic embedding and a prime ideal is needed.
-/

noncomputable section
namespace Laguerre

open Polynomial Finset IsDedekindDomain NumberField WithZero
open scoped Classical Pointwise

namespace Newton

/-- A common nonunit slope and the product of all values determine the
exact number of nonunit entries. -/
theorem valuation_packet_card {ι Γ : Type*} [Fintype ι]
    [LinearOrderedCommGroupWithZero Γ] (v : ι → Γ) {N : ℕ} {a : Γ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hle : ∀ x, v x ≤ 1)
    (hprod : ∏ x, v x = a)
    (hpow : ∀ x, v x < 1 → v x ^ N = a) :
    (univ.filter fun x => v x < 1).card = N := by
  apply pow_right_injective₀ ha ha1
  calc
    a ^ (univ.filter fun x => v x < 1).card =
        ∏ x, if v x < 1 then a else 1 := by
      rw [← prod_filter]; simp
    _ = ∏ x, v x ^ N := by
      apply prod_congr rfl
      intro x _
      by_cases hx : v x < 1
      · simp [hx,hpow x hx]
      · have he : v x = 1 := le_antisymm (hle x) (not_lt.mp hx)
        simp [he]
    _ = a ^ N := by rw [prod_pow,hprod]

/-- Vieta's formula after applying an arbitrary valuation. -/
theorem prod_roots_valuation {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {f : K[X]}
    (hsep : f.Separable) (hsplit : f.Splits) (hmonic : f.Monic) :
    ∏ x ∈ f.roots.toFinset, v x = v (f.coeff 0) := by
  have h := congrArg v (hsplit.coeff_zero_eq_prod_roots_of_monic hmonic)
  simp only [map_mul,map_pow,v.map_neg,map_one,one_pow,one_mul] at h
  rw [map_multiset_prod] at h
  simpa only [Finset.prod,Multiset.toFinset_val,(nodup_roots hsep).dedup] using h.symm

end Newton

section IntegralRoots

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- A Laguerre root regarded as an element of the ring of integers. -/
def integralLaguerreRoot (n s : ℕ) (x : (H n (s:ℚ)).rootSet E) : 𝓞 E :=
  ⟨x.val,Adelic.laguerre_root_integral n s x⟩

@[simp] theorem integralLaguerreRoot_coe (n s : ℕ)
    (x : (H n (s:ℚ)).rootSet E) :
    (integralLaguerreRoot n s x : E) = x.val := rfl

/-- Integral roots satisfy the same polynomial over the ring of integers. -/
theorem integralLaguerreRoot_isRoot (n s : ℕ)
    (x : (H n (s:ℚ)).rootSet E) :
    (H n (s:𝓞 E)).IsRoot (integralLaguerreRoot n s x) := by
  apply (RingOfIntegers.coe_injective (K := E))
  rw [← eval_map_apply,map_H,map_natCast,map_zero]
  change (H n (s:E)).eval x.val = 0
  have h := Polynomial.aeval_eq_zero_of_mem_rootSet x.property
  simpa only [← Polynomial.eval_map_algebraMap,map_H,map_natCast] using h

end IntegralRoots

section ActualPackets

variable {n s : ℕ} [NumberField (H n (s:ℚ)).SplittingField]

/-- The actual Newton packet at a prime ideal in the splitting field. -/
def heightOnePacket (n s : ℕ) [NumberField (H n (s:ℚ)).SplittingField]
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField)) :
    Finset ((H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField) :=
  univ.filter fun x => w.valuation (H n (s:ℚ)).SplittingField x.val < 1

@[simp] theorem mem_heightOnePacket
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    (x : (H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField) :
    x ∈ heightOnePacket n s w ↔ integralLaguerreRoot n s x ∈ w.asIdeal := by
  simp only [heightOnePacket,mem_filter,mem_univ,true_and]
  exact w.valuation_lt_one_iff_mem (integralLaguerreRoot n s x)

/-- Vieta and the Newton slope give the exact cardinality of the packet. -/
theorem heightOnePacket_card (hf : Irreducible (H n (s:ℚ)))
    {p j : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j) :
    (heightOnePacket n s w).card = n-j := by
  let L := (H n (s:ℚ)).SplittingField
  let a : ℤᵐ⁰ := WithZero.exp (-(((s+j).factorization p*
    w.asIdeal.ramificationIdx ℤ:ℕ):ℤ))
  have ha1 : a < 1 := Newton.heightOne_node_value_lt_one hp w hs hnode
  apply Newton.valuation_packet_card (fun x : (H n (s:ℚ)).rootSet L =>
    w.valuation L x.val) WithZero.exp_pos ha1.ne
  · intro x
    exact w.valuation_le_one (integralLaguerreRoot n s x)
  · change (∏ x : ((H n (s:ℚ)).aroots L).toFinset, w.valuation L x.val) = a
    rw [Finset.prod_coe_sort]
    have hsep : (H n (s:L)).Separable := by
      simpa only [map_H,map_natCast] using (hf.separable.map : ((H n (s:ℚ)).map (algebraMap ℚ L)).Separable)
    have hsplit : (H n (s:L)).Splits := by
      simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
    simp only [Polynomial.aroots_def,map_H,map_natCast]
    change (∏ x ∈ (H n (s:L)).roots.toFinset, w.valuation L x) = a
    rw [Newton.prod_roots_valuation (w.valuation L) hsep hsplit (monic_H _ _)]
    simpa only [if_pos (Nat.sub_pos_of_lt hj)] using
      Newton.heightOne_node_coefficient_valuation hp w hnp hs hj hnode 0 (Nat.zero_le _)
  · intro x hx
    apply Newton.heightOne_node_root_slope hp w hnp hs hj hnode _ hx
    change (H n (s:L)).eval x.val = 0
    have h := Polynomial.aeval_eq_zero_of_mem_rootSet x.property
    simpa only [← Polynomial.eval_map_algebraMap,map_H,map_natCast] using h

omit [NumberField (H n (s:ℚ)).SplittingField] in
/-- Automorphisms commute with the integral model of each root. -/
theorem integralLaguerreRoot_smul (g : (H n (s:ℚ)).Gal)
    (x : (H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField) :
    integralLaguerreRoot n s (g • x) = g • integralLaguerreRoot n s x := by
  apply RingOfIntegers.coe_injective
  rfl

/-- An inertia element preserves the actual packet, directly from its
definition as the kernel of the residue action. -/
theorem inertia_preserves_heightOnePacket
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    (g : w.asIdeal.inertia (H n (s:ℚ)).Gal)
    (x : (H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField)
    (hx : x ∈ heightOnePacket n s w) : g • x ∈ heightOnePacket n s w := by
  rw [mem_heightOnePacket] at hx ⊢
  rw [show g • x = (g : (H n (s:ℚ)).Gal) • x from rfl,integralLaguerreRoot_smul]
  have hg := g.property (integralLaguerreRoot n s x)
  have h := w.asIdeal.add_mem hg hx
  simpa only [sub_add_cancel] using h

/-- The actual inertia subgroup fixes every root outside the packet. -/
theorem inertia_fixes_outside_heightOnePacket {p : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})] (hnp : n < p)
    (x : (H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField)
    (hx : x ∉ heightOnePacket n s w)
    (g : w.asIdeal.inertia (H n (s:ℚ)).Gal) : g • x = x := by
  let : CharP ((𝓞 (H n (s:ℚ)).SplittingField) ⧸ w.asIdeal) p :=
    residue_charP_of_liesOver hp w.asIdeal
  have hi := inertia_fixes_laguerre_unit_root w.asIdeal hnp
    (integralLaguerreRoot_isRoot n s x) ((mem_heightOnePacket w x).not.mp hx)
    (g : (H n (s:ℚ)).Gal) g.property
  apply Subtype.ext
  exact congrArg (fun z : 𝓞 (H n (s:ℚ)).SplittingField => (z : (H n (s:ℚ)).SplittingField)) hi

set_option maxHeartbeats 2000000 in
/-- Every packet root has a large orbit under actual ideal inertia. -/
theorem heightOnePacket_orbit_card_ge (hf : Irreducible (H n (s:ℚ)))
    {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hPN : P ∣ n-j) (hPe : ¬P ∣ (s+j).factorization p)
    (x : (H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField)
    (hx : x ∈ heightOnePacket n s w) :
    P ≤ (MulAction.orbit (w.asIdeal.inertia (H n (s:ℚ)).Gal) x).ncard := by
  let L := (H n (s:ℚ)).SplittingField
  let : IsGalois ℚ L := @IsGalois.of_separable_splitting_field _ _ _ _ _
    (H n (s:ℚ)) (IsSplittingField.splittingField _) hf.separable
  have heq := orbit_ncard_eq_of_injective_equivariant
    (G := w.asIdeal.inertia (H n (s:ℚ)).Gal)
    (fun z : (H n (s:ℚ)).rootSet L => z.val) Subtype.val_injective
    (fun _ _ => rfl) x
  rw [heq]
  apply prime_le_inertia_orbit_card L w x.val (n-j) ((s+j).factorization p) P hP hPN hPe
  intro y hy
  obtain ⟨g,rfl⟩ := hy
  have hgx := inertia_preserves_heightOnePacket w g x hx
  exact Newton.heightOne_node_root_slope_of_mem hp w hnp hs hj hnode
    (integralLaguerreRoot_isRoot n s (g • x)) ((mem_heightOnePacket w (g • x)).mp hgx)

namespace RootBlock

/-- At any actual prime over a large rational prime, an orbit denominator
larger than the block size forces the packet to be a union of whole blocks. -/
theorem size_dvd_nodeWidth_at_prime (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hPb : B.size < P) (hPN : P ∣ n-j)
    (hPe : ¬P ∣ (s+j).factorization p) : B.size ∣ n-j := by
  have h := B.splitting_size_dvd_packet_card_of_orbits hf
    (w.asIdeal.inertia (H n (s:ℚ)).Gal) (heightOnePacket n s w)
    (inertia_fixes_outside_heightOnePacket hp w hnp)
    (fun x hx => hPb.trans_le
      (heightOnePacket_orbit_card_ge hf hp w hnp hs hj hnode hP hPN hPe x hx))
  rwa [heightOnePacket_card hf hp w hnp hs hj hnode] at h

end RootBlock

end ActualPackets

namespace RootBlock

/-- The large-prime block-size obstruction for the actual Laguerre
Galois action. The prime ideal, its inertia field, and all orbit estimates
are constructed internally. -/
theorem size_dvd_nodeWidth {n s : ℕ} (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hPb : B.size < P) (hPN : P ∣ n-j)
    (hPe : ¬P ∣ (s+j).factorization p) : B.size ∣ n-j := by
  let L := (H n (s:ℚ)).SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let v := Newton.rationalPrimeHeight p hp
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q,hQ,hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) v.asIdeal
  let := hQ
  let := hQv
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let : w.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := hQv
  exact B.size_dvd_nodeWidth_at_prime hf hp w hnp hs hj hnode hP hPb hPN hPe

end RootBlock

end Laguerre
