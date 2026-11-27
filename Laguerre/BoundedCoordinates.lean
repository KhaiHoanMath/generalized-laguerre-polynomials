import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bounded coordinates in a subfamily of integer vectors

This file makes the common-denominator step in the logarithmic-forms
argument quantitative. The selected basis consists of original vectors;
all coordinates use a single nonzero integer determinant.
-/

noncomputable section
namespace Laguerre
open Finset Matrix Module
open scoped Classical

/-- A finite family has a basis of its span selected from that family. -/
theorem exists_fin_subfamily_basis {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] (v : ι → V) :
    ∃ r : ℕ, ∃ a : Fin r → ι, Function.Injective a ∧ r ≤ Fintype.card ι ∧
      LinearIndependent ℚ (v ∘ a) ∧
      Submodule.span ℚ (Set.range (v ∘ a)) = Submodule.span ℚ (Set.range v) := by
  obtain ⟨κ,a,ha,hspan,hind⟩ := exists_linearIndependent' ℚ v
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,a ∘ e,ha.comp e.injective,
    Fintype.card_le_of_injective a ha,?_,?_⟩
  · exact hind.comp e e.injective
  · simpa only [Function.comp_assoc,Set.range_comp,e.surjective.range_eq,
      Set.image_univ] using hspan

/-- The elementary Leibniz determinant bound over integer matrices,
with an arbitrary real bound on their entries. -/
theorem int_det_abs_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) {V : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ V) :
    |(A.det : ℝ)| ≤ (r.factorial : ℝ) * V^r := by
  have h := Matrix.det_le (A := A.map (Int.castRingHom ℝ))
    (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)) hA
  have heq : (A.map (Int.castRingHom ℝ)).det=(A.det : ℝ) :=
    (Int.castRingHom ℝ).map_det A |>.symm
  simpa only [AbsoluteValue.abs_apply,heq,Fintype.card_fin,nsmul_eq_mul] using h

/-- Every Cramer numerator satisfies the same determinant bound when
the right-hand vector satisfies the original entry bound. -/
theorem int_cramer_abs_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℤ) {V : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ V) (hb : ∀ i, |(b i : ℝ)| ≤ V)
    (j : Fin r) : |(A.cramer b j : ℝ)| ≤ (r.factorial : ℝ) * V^r := by
  rw [Matrix.cramer_apply]
  apply int_det_abs_le
  intro i k
  by_cases h : k=j
  · subst k
    simpa using hb i
  · simpa [Matrix.updateCol_ne h] using hA i k

/-- Independent columns admit a square nonsingular restriction to
original coordinates. No new linear combinations of coordinates are
introduced. -/
theorem exists_nonsingular_coordinate_restriction {κ : Type*} [Fintype κ]
    {r : ℕ} (v : Fin r → κ → ℚ) (hv : LinearIndependent ℚ v) :
    ∃ p : Fin r → κ, Matrix.det (fun i j => v j (p i)) ≠ 0 := by
  let M : Matrix κ (Fin r) ℚ := fun i j => v j i
  have hrank : M.rank=r := by
    have h := hv.rank_matrix (M := M.transpose)
    simpa only [Matrix.rank_transpose,Fintype.card_fin] using h
  have hdim : finrank ℚ (Submodule.span ℚ (Set.range M.row))=r := by
    rw [←Matrix.rank_eq_finrank_span_row,hrank]
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range M.row)
  rw [hdim] at hex
  obtain ⟨f,hf,-,hind⟩ := hex
  choose p hp using hf
  refine ⟨p,?_⟩
  let A : Matrix (Fin r) (Fin r) ℚ := fun i j => v j (p i)
  have hA : LinearIndependent ℚ A.row := by
    have heq : A.row=f := funext fun i => hp i
    rw [heq]
    exact hind
  exact ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero

/-- Cramer's construction commutes with a ring homomorphism. -/
theorem map_cramer {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}
    (f : R →+* S) (A : Matrix (Fin r) (Fin r) R) (b : Fin r → R) :
    (fun j => f (A.cramer b j)) = (A.map f).cramer (f ∘ b) := by
  funext j
  rw [Matrix.cramer_apply,Matrix.cramer_apply,←Matrix.map_updateCol]
  exact f.map_det _

/-- The second Cramer identity, in a form retaining the common
determinant rather than dividing each coordinate separately. -/
theorem cramer_mulVec_eq {R : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (x : Fin r → R) :
    A.cramer (A *ᵥ x)=A.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]

/-- A bounded finite family of integer vectors admits bounded integer
coordinate numerators and one common nonzero integer denominator. The
coordinate identities hold on every original coordinate, not merely
on the square minor used to construct them. -/
theorem exists_bounded_integer_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℤ) {V : ℝ} (hV : ∀ i p, |(v i p : ℝ)| ≤ V) :
    ∃ r : ℕ, ∃ a : Fin r → ι, Function.Injective a ∧ r ≤ Fintype.card ι ∧
      LinearIndependent ℚ (fun j p => (v (a j) p : ℚ)) ∧
      ∃ D : ℤ, ∃ c : ι → Fin r → ℤ, D ≠ 0 ∧
        |(D : ℝ)| ≤ (r.factorial : ℝ)*V^r ∧
        (∀ i j, |(c i j : ℝ)| ≤ (r.factorial : ℝ)*V^r) ∧
        ∀ i p, D*v i p=∑ j,c i j*v (a j) p := by
  let w : ι → κ → ℚ := fun i p => (v i p : ℚ)
  obtain ⟨r,a,ha,hr,hind,hspan⟩ := exists_fin_subfamily_basis w
  obtain ⟨p,hp⟩ := exists_nonsingular_coordinate_restriction (w ∘ a) hind
  let A : Matrix (Fin r) (Fin r) ℤ := fun i j => v (a j) (p i)
  let AQ : Matrix (Fin r) (Fin r) ℚ := A.map (Int.castRingHom ℚ)
  have hdetQ : AQ.det=(A.det : ℚ) := (Int.castRingHom ℚ).map_det A |>.symm
  have hdet : A.det ≠ 0 := by
    intro h
    apply hp
    change AQ.det=0
    rw [hdetQ,h]
    norm_num
  let c : ι → Fin r → ℤ := fun i => A.cramer (fun k => v i (p k))
  have hA : ∀i j, |(A i j : ℝ)|≤V := fun i j => hV (a j) (p i)
  refine ⟨r,a,ha,hr,hind,A.det,c,hdet,int_det_abs_le A hA,
    fun i j => int_cramer_abs_le A _ hA (fun k=>hV i (p k)) j,?_⟩
  intro i k
  have hmem : w i ∈ Submodule.span ℚ (Set.range (w ∘ a)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have hAx : AQ *ᵥ x=fun j => (v i (p j) : ℚ) := by
    funext j
    have h := congrFun hx (p j)
    change (∑l,(v (a l) (p j):ℚ)*x l)=(v i (p j):ℚ)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,Function.comp_apply,
      mul_comm] using h
  have hc (j : Fin r) : (c i j : ℚ)=(A.det : ℚ)*x j := by
    have hm := map_cramer (Int.castRingHom ℚ) A (fun k => v i (p k))
    have he := cramer_mulVec_eq AQ x
    rw [hAx] at he
    have h := congrFun (hm.trans he) j
    change (c i j:ℚ)=AQ.det*x j at h
    rwa [hdetQ] at h
  have hfull : (A.det : ℚ)*(v i k : ℚ)=∑j,(c i j : ℚ)*(v (a j) k : ℚ) := by
    rw [show (v i k : ℚ)=∑j,x j*(v (a j) k : ℚ) from by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,Function.comp_apply]
        using (congrFun hx k).symm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc]
    ring
  exact_mod_cast hfull

/-- Reduction of an integer fraction cannot increase its numerator or
denominator height. This controls denominators, not just magnitudes. -/
theorem rational_height_div_le (a D : ℤ) (hD : D≠0) {B : ℝ}
    (ha : |(a:ℝ)|≤B) (hbound : |(D:ℝ)|≤B) :
    |(((a:ℚ)/(D:ℚ)).num:ℝ)|≤B ∧ (((a:ℚ)/(D:ℚ)).den:ℝ)≤B := by
  rw [Rat.intCast_div_eq_divInt]
  constructor
  · by_cases hz : a=0
    · simp only [hz,Rat.zero_divInt,Rat.num_zero,Int.cast_zero,abs_zero] at *
      exact ha
    · have h := Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hD) hz
      have h' : |((Rat.divInt a D).num:ℝ)|≤|(a:ℝ)| := by
        have hh : ((Rat.divInt a D).num.natAbs:ℝ)≤(a.natAbs:ℝ) := by
          exact_mod_cast h
        simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
      exact h'.trans ha
  · have h := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a D) hD
    have h' : ((Rat.divInt a D).den:ℝ)≤|(D:ℝ)| := by
      have hh : ((Rat.divInt a D).den:ℝ)≤(D.natAbs:ℝ) := by
        exact_mod_cast h
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
    exact h'.trans hbound

end Laguerre
