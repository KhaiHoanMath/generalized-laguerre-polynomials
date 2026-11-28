import Laguerre.RootBoundaryActualLabels
import Laguerre.NegativeIntervalExact

/-!
# Exact counting of boundary labels

On the interval `(-m,1-m)`, exactly `m` roots are positive. A bijection
between these roots and the labels whose carried argument is `2π`
identifies the number of remaining labels as `n-m`.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Finset
open scoped Classical Topology
namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

lemma boundary_escaped_count (hn : 2≤n) {m : ℕ} (hm : m≤n)
    {t : ℝ} (ht : t∈Set.Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    (Finset.univ.filter (fun i : Fin n => B.boundaryAngle i t=2*Real.pi)).card=m := by
  have hn0 : 0<n := by omega
  have hreg := regular_parameter_of_mem_rootRegularStrip n m (s:=(t:ℂ)) ht
  have hsep : (H n t).Separable := by
    apply (Polynomial.separable_map Complex.ofRealHom).mp
    simpa only [map_H, Complex.ofRealHom_eq_coe] using separable_H_of_regular_parameter hreg
  let R := ((H n t).roots.filter (0<·)).toFinset
  have hRcard : R.card=m := by
    rw [Multiset.toFinset_card_of_nodup ((Polynomial.nodup_roots hsep).filter _)]
    simpa only [Multiset.countP_eq_card_filter] using positive_root_count_eq_negative_interval hm ht.1 ht.2
  rw [←hRcard]
  apply Finset.card_bij (fun i _ => (upperRootExtension (B.root i) t).re)
  · intro i hi
    have hp := (B.boundary_angle_eq_two_pi_iff_positive hn0 i hm ht).mp (Finset.mem_filter.mp hi).2
    have hz : upperRootExtension (B.root i) t=((upperRootExtension (B.root i) t).re:ℂ) := by
      apply Complex.ext <;> simp [hp.1]
    have hr : (H n t).IsRoot (upperRootExtension (B.root i) t).re := by
      apply Polynomial.IsRoot.of_map (f:=Complex.ofRealHom) _ Complex.ofReal_injective
      simpa only [map_H,Complex.ofRealHom_eq_coe,←hz] using B.boundary_isRoot hn0 i t
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(Polynomial.mem_roots (monic_H n t).ne_zero).mpr hr,hp.2⟩)
  · intro i hi j hj hij
    have hp := (B.boundary_angle_eq_two_pi_iff_positive hn0 i hm ht).mp (Finset.mem_filter.mp hi).2
    have hq := (B.boundary_angle_eq_two_pi_iff_positive hn0 j hm ht).mp (Finset.mem_filter.mp hj).2
    apply B.boundary_fiber_injective hn0 hreg
    exact Complex.ext hij (hp.1.trans hq.1.symm)
  · intro x hx
    have hx' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
    have hr := ((Polynomial.mem_roots (monic_H n t).ne_zero).mp hx'.1).map (f:=Complex.ofRealHom)
    have hroot : (H n (t:ℂ)).IsRoot (x:ℂ) := by simpa using hr
    obtain ⟨i,hi⟩ := B.boundary_fiber_surjective hn0 hreg hroot
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · apply (B.boundary_angle_eq_two_pi_iff_positive hn0 i hm ht).mpr
      simpa [hi] using hx'.2
    · simp [hi]

lemma boundary_angle_labels_exact (hn : 2≤n) {m : ℕ} (hm : m≤n)
    {t : ℝ} (ht : t∈Set.Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    BoundaryAngleLabels n (n-m) (fun i => B.boundaryAngle i t) := by
  obtain ⟨N,hN⟩ := B.exists_boundary_angle_labels hn hm ht
  have hiff (i : Fin n) : B.boundaryAngle i t=2*Real.pi ↔ N ≤ i.val := by
    constructor
    · intro he
      by_contra h
      have hi : i.val<N := by omega
      have hs := (hN.active_range ⟨i.val,hi⟩).2
      change B.boundaryAngle i t<2*Real.pi at hs
      rw [he] at hs
      exact lt_irrefl _ hs
    · exact hN.escaped_angle i
  have hc : (Finset.univ.filter (fun i : Fin n => N ≤ i.val)).card=m := by
    simpa only [hiff] using B.boundary_escaped_count hn hm ht
  have hc' : (Finset.univ.filter (fun i : Fin n => N ≤ i.val)).card=n-N := by
    by_cases hNn : N<n
    · have he : (Finset.univ.filter (fun i : Fin n => N ≤ i.val)) = Finset.Ici (⟨N,hNn⟩:Fin n) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ici]
        rfl
      rw [he,Fin.card_Ici]
    · have hnN : N=n := by have := hN.remaining_le; omega
      subst N
      have he : (Finset.univ.filter (fun i : Fin n => n ≤ i.val))=∅ := by
        ext i
        simp [not_le.mpr i.isLt]
      rw [he,Finset.card_empty,Nat.sub_self]
  have he : N=n-m := by have := hN.remaining_le; omega
  simpa only [he] using hN

end OrderedRootLogFamily
end Laguerre
