import Laguerre.HeightOnePackets

/-!
# Small nonidentity permutations from actual inertia

A prime divisor of a packet width which does not divide the node valuation
forces a nontrivial inertia orbit. Any element moving a point of that orbit
fixes all roots outside the packet. Transport to the complex root set gives
a nonidentity element of the actual Galois group with the required support
bound. No tame generator or homogeneity assertion is used.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset IsDedekindDomain NumberField Equiv
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

section AtPrime
variable {n s : ℕ} [NumberField (H n (s:ℚ)).SplittingField]

/-- At a fixed prime of the splitting field, a nontrivial packet orbit
produces an actual Galois element supported on at most the packet width. -/
theorem exists_nonidentity_smallSupport_of_node_at_prime
    (hf : Irreducible (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s:ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p:ℤ)})]
    (hnp : n<p) (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hPN : P∣n-j) (hPe : ¬P∣(s+j).factorization p) :
    ∃g:(H n (s:ℚ)).Gal, g≠1 ∧
      (MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n-j := by
  let L := (H n (s:ℚ)).SplittingField
  let I := w.asIdeal.inertia (H n (s:ℚ)).Gal
  have hcard := heightOnePacket_card hf hp w hnp hs hj hnode
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(heightOnePacket n s w).card by
    rw [hcard]; exact Nat.sub_pos_of_lt hj)
  have horbit : 1<(MulAction.orbit I x).ncard :=
    hP.one_lt.trans_le (heightOnePacket_orbit_card_ge hf hp w hnp hs hj hnode hP hPN hPe x hx)
  obtain ⟨g,hg⟩ : ∃g:I,g • x≠x := by
    by_contra! hall
    have he : MulAction.orbit I x={x} := by
      ext y
      constructor
      · rintro ⟨g,rfl⟩
        simpa only [Set.mem_singleton_iff] using hall g
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact MulAction.mem_orbit_self x
    rw [he,Set.ncard_singleton] at horbit
    omega
  have hgne : (g:(H n (s:ℚ)).Gal)≠1 := by
    intro he
    apply hg
    change (g:(H n (s:ℚ)).Gal) • x=x
    rw [he,one_smul]
  let e := Gal.rootsEquivRoots (H n (s:ℚ)) ℂ
  have hsub : (MulAction.toPerm (g:(H n (s:ℚ)).Gal) :
      Perm ((H n (s:ℚ)).rootSet ℂ)).support ⊆ (heightOnePacket n s w).image e := by
    intro z hz
    have hm : (g:(H n (s:ℚ)).Gal) • z≠z := Perm.mem_support.mp hz
    have hxpacket : e.symm z∈heightOnePacket n s w := by
      by_contra hxnot
      have hfix := inertia_fixes_outside_heightOnePacket hp w hnp (e.symm z) hxnot g
      apply hm
      rw [Gal.smul_def]
      change e ((g:(H n (s:ℚ)).Gal) • e.symm z)=z
      change (g:(H n (s:ℚ)).Gal) • e.symm z=e.symm z at hfix
      rw [hfix,e.apply_symm_apply]
    exact mem_image.mpr ⟨e.symm z,hxpacket,e.apply_symm_apply z⟩
  exact ⟨g,hgne,(card_le_card hsub).trans ((card_image_le).trans_eq hcard)⟩

end AtPrime

/-- Local small-support construction with all number-field and prime-ideal
choices made internally. The witness lies in the actual Laguerre Galois
group acting on its complex roots. -/
theorem exists_nonidentity_smallSupport_of_node {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) {p j P : ℕ} (hp : p.Prime)
    (hnp : n<p) (hs : 0<s) (hj : j<n) (hnode : p∣s+j)
    (hP : P.Prime) (hPN : P∣n-j) (hPe : ¬P∣(s+j).factorization p) :
    ∃g:(H n (s:ℚ)).Gal, g≠1 ∧
      (MulAction.toPerm g : Perm ((H n (s:ℚ)).rootSet ℂ)).support.card≤n-j := by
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
  exact exists_nonidentity_smallSupport_of_node_at_prime hf hp w hnp hs hj hnode hP hPN hPe

end Laguerre
