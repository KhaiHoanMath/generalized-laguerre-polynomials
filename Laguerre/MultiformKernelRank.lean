import Laguerre.IntegerKernelProjection
import BakerWustholz.BWPublic017

/-!
# Character ranks for several logarithmic forms

The zero estimate for `Gₐ × Gₘʳ` measures the rank of the character
equations on the chosen derivative directions. Adjoining the additive
unit direction increases that rank by exactly one when the subgroup
omits the additive factor. These facts hold for any number of torus
directions, without the codimension-one restriction of the scalar
Baker–Wüstholz assembly.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module
open scoped Classical

def zeroCons {K : Type*} [Field K] (q : ℕ) :
    (Fin q → K) →ₗ[K] (Fin (q+1) → K) where
  toFun v := Fin.cons 0 v
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem zeroCons_injective {K : Type*} [Field K] (q : ℕ) :
    Function.Injective (zeroCons (K:=K) q) := by
  intro v w h
  ext i
  have hi := congrFun h i.succ
  simpa [zeroCons] using hi

def prependZero {K : Type*} [Field K] {ρ q : ℕ}
    (A : Matrix (Fin ρ) (Fin q) K) : Matrix (Fin ρ) (Fin (q+1)) K :=
  fun i j => (Fin.cons (0:K) (fun k : Fin q => A i k) : Fin (q+1) → K) j

theorem rank_zeroCons {K : Type*} [Field K] {ρ q : ℕ}
    (A : Matrix (Fin ρ) (Fin q) K) : (prependZero A).rank = A.rank := by
  rw [Matrix.rank_eq_finrank_span_row (prependZero A), Matrix.rank_eq_finrank_span_row A]
  change finrank K (Submodule.span K (Set.range (fun i => zeroCons q (A i)))) =
    finrank K (Submodule.span K (Set.range A))
  rw [show Set.range (fun i => zeroCons q (A i)) = zeroCons q '' Set.range A from
    Set.range_comp (zeroCons q) A, ←Submodule.map_span]
  exact (Submodule.equivMapOfInjective (zeroCons q) (zeroCons_injective q)
    (Submodule.span K (Set.range A))).finrank_eq.symm

/-- Add a zero first column and an independent additive-coordinate row. -/
def augment {K : Type*} [Field K] {ρ q : ℕ}
    (A : Matrix (Fin ρ) (Fin q) K) : Matrix (Fin (ρ+1)) (Fin (q+1)) K :=
  Fin.lastCases (Pi.single 0 1) (fun i => Fin.cons 0 (A i))

theorem rank_augment {K : Type*} [Field K] {ρ q : ℕ}
    (A : Matrix (Fin ρ) (Fin q) K) : (augment A).rank = A.rank+1 := by
  let e : Fin (q+1) → K := Pi.single 0 1
  let P := (Submodule.span K (Set.range A)).map (zeroCons q)
  have hP (x : Fin (q+1) → K) (hx : x ∈ P) : x 0 = 0 := by
    obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
    simp [zeroCons]
  have he : e ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp [e] at hh
  have hrange : Set.range (augment A) = insert e (zeroCons q '' Set.range A) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Or.inl (by simp [augment,e])
      · exact Or.inr ⟨A j,⟨j,rfl⟩,by simp [augment,zeroCons]⟩
    · rintro (hx | ⟨y,⟨j,rfl⟩,rfl⟩)
      · exact ⟨Fin.last ρ,by simpa [augment,e] using hx.symm⟩
      · exact ⟨j.castSucc,by simp [augment,zeroCons]⟩
  have hspan : Submodule.span K (Set.range (augment A)) = K ∙ e ⊔ P := by
    rw [hrange, Submodule.span_insert, ←Submodule.map_span]
  have hinter : (K ∙ e) ⊓ P = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx.1
    have hz := hP x hx.2
    have ha0 : a = 0 := by simpa [←ha,e] using hz
    rw [←ha,ha0,zero_smul]
  have hdimP : finrank K P = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.equivMapOfInjective (zeroCons q) (zeroCons_injective q)
      (Submodule.span K (Set.range A))).finrank_eq.symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ e) P
  rw [hinter,finrank_bot,add_zero,finrank_span_singleton he,hdimP] at hdim
  rw [Matrix.rank_eq_finrank_span_row]
  change finrank K (Submodule.span K (Set.range (augment A))) = A.rank+1
  rw [hspan,hdim,Nat.add_comm]

/-- Standard derivative directions: the additive unit followed by the
specified integral torus directions. -/
def directions {r q : ℕ} (c : Fin q → Fin r → ℤ) : Fin (q+1) → Fin (r+1) → ℂ :=
  Fin.cons (Pi.single 0 1) (fun k => Fin.cons 0 (fun i => (c k i : ℂ)))

def restriction {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) : Matrix (Fin ρ) (Fin q) ℂ :=
  fun j k => ∑ i, (M j i : ℂ)*(c k i : ℂ)

/-- Exact character-rank formulas for any number of torus directions. -/
theorem ellW_directions {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) :
    Work.BW.ellW (directions c) true M = (restriction c M).rank ∧
    Work.BW.ellW (directions c) false M = (restriction c M).rank+1 := by
  constructor
  · rw [(Work.BW.ellW_eq_rank (directions c) M).1]
    have hm : (Matrix.of (fun (j : Fin ρ) (k : Fin (q+1)) =>
        ∑ i : Fin r, (M j i : ℂ)*directions c k i.succ)) =
        prependZero (restriction c M) := by
      ext j k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp [directions,prependZero]
      · simp [directions,restriction,prependZero]
    rw [hm,rank_zeroCons]
  · rw [(Work.BW.ellW_eq_rank (directions c) M).2]
    have hm : (Matrix.of (fun (j : Fin (ρ+1)) (k : Fin (q+1)) =>
        Work.BW.chiFun M (directions c k) j)) = augment (restriction c M) := by
      ext j k
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Matrix.of_apply,Work.BW.chiFun_last]
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [directions,augment]
      · rw [Matrix.of_apply,Work.BW.chiFun_castSucc]
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [directions,augment,restriction]
    rw [hm,rank_augment]

/-- Rank–nullity for a map restricted to a subspace. -/
theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (P : Submodule K V) :
    finrank K (P.map f) + finrank K ↥(P ⊓ LinearMap.ker f) = finrank K P := by
  have hker : LinearMap.ker (f.comp P.subtype) =
      Submodule.comap P.subtype (LinearMap.ker f) := LinearMap.ker_comp P.subtype f
  have hfin : finrank K (LinearMap.ker (f.comp P.subtype)) =
      finrank K ↥(P ⊓ LinearMap.ker f) := by
    rw [hker, ←Submodule.finrank_map_subtype_eq P
      (Submodule.comap P.subtype (LinearMap.ker f)), Submodule.map_comap_subtype]
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp P.subtype)
  rwa [LinearMap.range_comp, Submodule.range_subtype, hfin] at h

/-- Sylvester's rank inequality, with natural-number ranks. -/
theorem rank_mul_lower_bound {K : Type*} [Field K] {ρ r q : ℕ}
    (A : Matrix (Fin ρ) (Fin r) K) (C : Matrix (Fin r) (Fin q) K) :
    A.rank+C.rank ≤ (A*C).rank+r := by
  have h := finrank_map_add_finrank_inf_ker A.mulVecLin (LinearMap.range C.mulVecLin)
  have hi : finrank K ↥(LinearMap.range C.mulVecLin ⊓ LinearMap.ker A.mulVecLin) ≤
      finrank K (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono inf_le_right
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hmap : (LinearMap.range C.mulVecLin).map A.mulVecLin =
      LinearMap.range (A*C).mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [hmap] at h
  change (A*C).rank + _ = C.rank at h
  change A.rank + _ = finrank K (Fin r → K) at hA
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hA
  omega

theorem linearIndependent_int_complex {q r : ℕ} (c : Fin q → Fin r → ℤ)
    (hc : LinearIndependent ℚ (fun k i => (c k i : ℚ))) :
    LinearIndependent ℂ (fun k i => (c k i : ℂ)) := by
  have h := (linearIndependent_algebraMap_comp_iff (R:=ℚ) (S:=ℂ)
    (v:=fun k i => (c k i : ℚ))).mpr hc
  convert h using 1
  · ext k i
    simp
  all_goals rfl

/-- Restriction to `q` independent torus directions can lose at most
`r-q` of the independent character equations. -/
theorem restriction_rank_defect {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (hc : LinearIndependent ℚ (fun k i => (c k i : ℚ)))
    (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    (restriction c M).rank ≤ ρ ∧ ρ-(restriction c M).rank ≤ r-q := by
  let C : Matrix (Fin q) (Fin r) ℂ := fun k i => (c k i : ℂ)
  let A : Matrix (Fin ρ) (Fin r) ℂ := fun j i => (M j i : ℂ)
  have hC : C.rank = q := by
    simpa only [Fintype.card_fin] using
      (LinearIndependent.rank_matrix (M:=C) (linearIndependent_int_complex c hc))
  have hA : A.rank = ρ := by
    simpa only [Fintype.card_fin] using
      (LinearIndependent.rank_matrix (M:=A) (linearIndependent_int_complex M hM))
  have hN : restriction c M = A*C.transpose := by
    ext j k
    rfl
  have hlo := rank_mul_lower_bound A C.transpose
  rw [Matrix.rank_transpose,hC,hA,←hN] at hlo
  have hq : q ≤ r := hC ▸ C.rank_le_width
  exact ⟨(restriction c M).rank_le_height,by omega⟩

/-- Integer matrices have the same rank over the rationals and the
complex numbers. The proof selects a rational basis from the original
rows and transports its exact coordinate equations. -/
theorem rank_int_complex_eq_rat {ρ r : ℕ} (M : Matrix (Fin ρ) (Fin r) ℤ) :
    (M.map (Int.castRingHom ℂ)).rank = (M.map (Int.castRingHom ℚ)).rank := by
  let v : Fin ρ → Fin r → ℚ := fun j i => (M j i : ℚ)
  let w : Fin ρ → Fin r → ℂ := fun j i => (M j i : ℂ)
  obtain ⟨q,a,ha,hq,hind,hspan⟩ := exists_fin_subfamily_basis v
  have hindC : LinearIndependent ℂ (w ∘ a) :=
    linearIndependent_int_complex (fun j i => M (a j) i) hind
  have hspanC : Submodule.span ℂ (Set.range (w ∘ a)) =
      Submodule.span ℂ (Set.range w) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨a j,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have hj : v j ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
        rw [hspan]
        exact Submodule.subset_span ⟨j,rfl⟩
      obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hj
      apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
      refine ⟨fun k => (x k : ℂ),?_⟩
      ext i
      have hi := congrArg (algebraMap ℚ ℂ) (congrFun hx i)
      simpa [v,w,Pi.smul_apply,Finset.sum_apply] using hi
  have hdimQ : finrank ℚ (Submodule.span ℚ (Set.range v)) = q := by
    rw [←hspan]
    simpa only [Set.finrank,Fintype.card_fin] using
      (linearIndependent_iff_card_eq_finrank_span.mp hind).symm
  have hdimC : finrank ℂ (Submodule.span ℂ (Set.range w)) = q := by
    rw [←hspanC]
    simpa only [Set.finrank,Fintype.card_fin] using
      (linearIndependent_iff_card_eq_finrank_span.mp hindC).symm
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
  exact hdimC.trans hdimQ.symm

def restrictionInt {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) : Matrix (Fin ρ) (Fin q) ℤ :=
  fun j k => ∑ i, M j i*c k i

theorem restrictionInt_map {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) :
    (restrictionInt c M).map (Int.castRingHom ℂ) = restriction c M := by
  ext j k
  simp [restrictionInt,restriction]

/-- The dimension of rational combinations of character rows that
annihilate every torus direction is the exact rank defect. -/
theorem restriction_annihilator_dimension {r q ρ : ℕ} (c : Fin q → Fin r → ℤ)
    (M : Fin ρ → Fin r → ℤ) :
    finrank ℚ (LinearMap.ker
      (((restrictionInt c M).map (Int.castRingHom ℚ)).transpose.mulVecLin)) =
        ρ-(restriction c M).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (((restrictionInt c M).map (Int.castRingHom ℚ)).transpose.mulVecLin)
  change ((restrictionInt c M).map (Int.castRingHom ℚ)).transpose.rank + _ = _ at h
  rw [Matrix.rank_transpose,←rank_int_complex_eq_rat,restrictionInt_map] at h
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

/-- For a kernel of codimension `t`, at most `t` independent character
combinations vanish on all its derivative directions. -/
theorem restriction_annihilator_dimension_le {r t ρ : ℕ} (ht : t ≤ r)
    (c : Fin (r-t) → Fin r → ℤ)
    (hc : LinearIndependent ℚ (fun k i => (c k i : ℚ)))
    (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    finrank ℚ (LinearMap.ker
      (((restrictionInt c M).map (Int.castRingHom ℚ)).transpose.mulVecLin)) ≤ t := by
  rw [restriction_annihilator_dimension]
  have h := (restriction_rank_defect c hc M hM).2
  omega

theorem complex_span_le_of_int_span_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℕ} (v : ι → Fin q → ℤ) (w : κ → Fin q → ℤ)
    (h : Submodule.span ℤ (Set.range v) ≤ Submodule.span ℤ (Set.range w)) :
    Submodule.span ℂ (Set.range (fun i j => (v i j : ℂ))) ≤
      Submodule.span ℂ (Set.range (fun i j => (w i j : ℂ))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi := h (Submodule.subset_span (show v i ∈ Set.range v from ⟨i,rfl⟩))
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hi
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun k => (a k : ℂ),?_⟩
  ext j
  have hj := congrArg (Int.castRingHom ℂ) (congrFun ha j)
  simpa [Finset.sum_apply,Pi.smul_apply] using hj

def testDirections {r q : ℕ} (c : Fin q → Fin r → ℤ) :
    (Fin r → ℤ) →ₗ[ℤ] (Fin q → ℤ) where
  toFun v := fun k => ∑ i, v i*c k i
  map_add' v w := by ext k; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a v := by ext k; simp [mul_assoc,Finset.mul_sum]

/-- Primitive basis normalization preserves the rank of all direction
tests because it preserves the exact integer row lattice. -/
theorem restriction_rank_eq_of_int_span_eq {r q ρ σ : ℕ}
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ) (M' : Fin σ → Fin r → ℤ)
    (h : Submodule.span ℤ (Set.range M) = Submodule.span ℤ (Set.range M')) :
    (restriction c M).rank = (restriction c M').rank := by
  have hz : Submodule.span ℤ (Set.range (restrictionInt c M)) =
      Submodule.span ℤ (Set.range (restrictionInt c M')) := by
    have hm := congrArg (Submodule.map (testDirections c)) h
    rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp] at hm
    change Submodule.span ℤ (Set.range (restrictionInt c M)) =
      Submodule.span ℤ (Set.range (restrictionInt c M')) at hm
    exact hm
  have hC : Submodule.span ℂ (Set.range (fun i j => (restrictionInt c M i j : ℂ))) =
      Submodule.span ℂ (Set.range (fun i j => (restrictionInt c M' i j : ℂ))) :=
    le_antisymm
      (complex_span_le_of_int_span_le (restrictionInt c M) (restrictionInt c M') hz.le)
      (complex_span_le_of_int_span_le (restrictionInt c M') (restrictionInt c M) hz.ge)
  rw [←restrictionInt_map,←restrictionInt_map,
    Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
  exact congrArg (fun P : Submodule ℂ (Fin q → ℂ) => finrank ℂ P) hC

theorem ellW_directions_eq_of_int_span_eq {r q ρ σ : ℕ}
    (c : Fin q → Fin r → ℤ) (M : Fin ρ → Fin r → ℤ) (M' : Fin σ → Fin r → ℤ)
    (h : Submodule.span ℤ (Set.range M) = Submodule.span ℤ (Set.range M'))
    (ε : Bool) : Work.BW.ellW (directions c) ε M = Work.BW.ellW (directions c) ε M' := by
  cases ε
  · rw [(ellW_directions c M).2,(ellW_directions c M').2,
      restriction_rank_eq_of_int_span_eq c M M' h]
  · rw [(ellW_directions c M).1,(ellW_directions c M').1,
      restriction_rank_eq_of_int_span_eq c M M' h]

end Laguerre.Multiform
