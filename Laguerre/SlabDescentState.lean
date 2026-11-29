import Laguerre.PolynomialKummerDescent
import Laguerre.SlabAuxiliaryDerivatives

/-!
# Integral polynomials and centered supports during dyadic descent

The primary polynomial retains nonnegative torus exponents and integer
coefficients. Centering its support at an actual surviving monomial
recovers the signed slab data used by the analytic estimates. Pairwise
phase bounds make this recentering lossless at every stage.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open Work.BW.ParityDecomp
open scoped Classical

def parityInteger {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (e : Fin r → Fin 2) : MvPolynomial (Fin (r+1)) ℤ :=
  ∑ u ∈ P.support,if epsOf u=e then monomial (hw u) (P.coeff u) else 0

theorem map_parityInteger {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (e : Fin r → Fin 2) :
    map (Int.castRingHom ℚ) (parityInteger P e)=
      KummerDescent.parityComponent (map (Int.castRingHom ℚ) P) e := by
  unfold parityInteger KummerDescent.parityComponent
  rw [support_map_of_injective (f:=Int.castRingHom ℚ) P (Int.cast_injective (α:=ℚ)),map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  split_ifs <;> simp [coeff_map]

theorem degreeOf_map_int_rat {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (i : Fin (r+1)) :
    (map (Int.castRingHom ℚ) P).degreeOf i=P.degreeOf i := by
  unfold degreeOf
  rw [degrees_map_of_injective P (Int.cast_injective (α:=ℚ))]

theorem map_rat_int_complex {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) P)=map (Int.castRingHom ℂ) P := by
  rw [MvPolynomial.map_map]
  congr 1

theorem exists_parityInteger_ne_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P≠0) :
    ∃ e : Fin r → Fin 2,parityInteger P e≠0 := by
  have hmap : map (Int.castRingHom ℚ) P≠0 := by
    exact fun h=>hP (MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ)) (by simpa using h))
  obtain ⟨e,he⟩ := KummerDescent.exists_parityComponent_ne_zero _ hmap
  refine ⟨e,?_⟩
  intro hz
  rw [←map_parityInteger,hz,map_zero] at he
  exact he rfl

theorem parityInteger_degree {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (e : Fin r → Fin 2) (j : Fin r) :
    2*(parityInteger P e).degreeOf j.succ≤P.degreeOf j.succ := by
  have h := KummerDescent.parityComponent_torus_degree (map (Int.castRingHom ℚ) P) e j
  rwa [←map_parityInteger,degreeOf_map_int_rat,degreeOf_map_int_rat] at h

theorem parityInteger_additive_degree {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (e : Fin r → Fin 2) :
    (parityInteger P e).degreeOf 0≤P.degreeOf 0 := by
  have h := KummerDescent.parityComponent_additive_degree (map (Int.castRingHom ℚ) P) e
  rwa [←map_parityInteger,degreeOf_map_int_rat,degreeOf_map_int_rat] at h

theorem parityInteger_mass_le {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (e : Fin r → Fin 2) :
    mvCoefficientMass (map (Int.castRingHom ℂ) (parityInteger P e))≤
      mvCoefficientMass (map (Int.castRingHom ℂ) P) := by
  have h := KummerDescent.parityComponent_coefficientMass_le (map (Int.castRingHom ℚ) P) e
  rwa [←map_parityInteger,map_rat_int_complex,map_rat_int_complex] at h

theorem parityInteger_phase_diameter {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (e : Fin r → Fin 2)
    (ℓ : Fin r → ℂ) (E : ℝ)
    (hdiam : ∀ u∈P.support,∀ v∈P.support,
      ‖∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j‖≤E)
    (u : Fin (r+1) →₀ ℕ) (hu : u∈(parityInteger P e).support)
    (v : Fin (r+1) →₀ ℕ) (hv : v∈(parityInteger P e).support) :
    ‖∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j‖≤E/2 := by
  apply KummerDescent.parityComponent_phase_diameter (map (Int.castRingHom ℚ) P) e ℓ E
  · simpa only [support_map_of_injective (f:=Int.castRingHom ℚ) P (Int.cast_injective (α:=ℚ))] using hdiam
  · rwa [←map_parityInteger,support_map_of_injective (f:=Int.castRingHom ℚ) _ (Int.cast_injective (α:=ℚ))]
  · rwa [←map_parityInteger,support_map_of_injective (f:=Int.castRingHom ℚ) _ (Int.cast_injective (α:=ℚ))]

/-- The algebraic data retained at each stage. Vanishing conditions are
kept separately, so the analytic stage can use its precise grid and order. -/
structure DescentState (r : ℕ) (ℓ : Fin r → ℂ) (M : Fin r → ℕ) (E H : ℝ) where
  polynomial : MvPolynomial (Fin (r+1)) ℤ
  nonzero : polynomial≠0
  pure : polynomial.degreeOf 0=0
  degrees : ∀ j,polynomial.degreeOf j.succ≤M j
  diameter : ∀ u∈polynomial.support,∀ v∈polynomial.support,
    ‖∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j‖≤E
  mass : mvCoefficientMass (map (Int.castRingHom ℂ) polynomial)≤Real.exp H

theorem DescentState.exists_half {r : ℕ} {ℓ : Fin r → ℂ} {M : Fin r → ℕ} {E H : ℝ}
    (S : DescentState r ℓ M E H) :
    ∃ e : Fin r → Fin 2,∃ S' : DescentState r ℓ (fun j=>M j/2) (E/2) H,
      S'.polynomial=parityInteger S.polynomial e := by
  obtain ⟨e,he⟩ := exists_parityInteger_ne_zero S.polynomial S.nonzero
  refine ⟨e,⟨parityInteger S.polynomial e,he,?_,?_,?_,?_⟩,rfl⟩
  · have h := parityInteger_additive_degree S.polynomial e
    rw [S.pure] at h
    omega
  · intro j
    have h := (parityInteger_degree S.polynomial e j).trans (S.degrees j)
    omega
  · exact parityInteger_phase_diameter S.polynomial e ℓ E S.diameter
  · exact (parityInteger_mass_le S.polynomial e).trans S.mass

def anchorDifference {r : ℕ} (a u : Fin (r+1) →₀ ℕ) : Fin r → ℤ :=
  fun j=>(u j.succ : ℤ)-(a j.succ : ℤ)

def restoreAnchor {r : ℕ} (a : Fin (r+1) →₀ ℕ) (v : Fin r → ℤ) : Fin (r+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 0 (fun j=>(v j+(a j.succ : ℤ)).toNat))

theorem restoreAnchor_difference {r : ℕ} (a u : Fin (r+1) →₀ ℕ) (hu : u 0=0) :
    restoreAnchor a (anchorDifference a u)=u := by
  ext i
  obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
  · simp [restoreAnchor,hu]
  · simp [restoreAnchor,anchorDifference]

theorem anchorDifference_injective {r : ℕ} (a u v : Fin (r+1) →₀ ℕ)
    (hu : u 0=0) (hv : v 0=0) (he : anchorDifference a u=anchorDifference a v) : u=v := by
  have h := congrArg (restoreAnchor a) he
  rwa [restoreAnchor_difference a u hu,restoreAnchor_difference a v hv] at h

def anchoredSupport {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (a : Fin (r+1) →₀ ℕ) : Finset (Fin r → ℤ) := P.support.image (anchorDifference a)

def anchoredCoefficients {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (a : Fin (r+1) →₀ ℕ) : CoefficientIndex 0 (anchoredSupport P a) → ℤ :=
  fun lm=>P.coeff (restoreAnchor a lm.2)

theorem pure_support_zero {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (hP : P.degreeOf 0=0) (u : Fin (r+1) →₀ ℕ) (hu : u∈P.support) : u 0=0 := by
  have h := le_degreeOf_of_mem_support 0 hu
  rw [hP] at h
  omega

theorem anchoredSupport_zero {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (a : Fin (r+1) →₀ ℕ) (ha : a∈P.support) : (0 : Fin r → ℤ)∈anchoredSupport P a := by
  apply Finset.mem_image.mpr
  refine ⟨a,ha,?_⟩
  ext j
  simp [anchorDifference]

theorem anchoredSupport_coordinate_bound {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (a : Fin (r+1) →₀ ℕ) (ha : a∈P.support)
    (M : Fin r → ℕ) (hM : ∀ j,P.degreeOf j.succ≤M j)
    (v : Fin r → ℤ) (hv : v∈anchoredSupport P a) (j : Fin r) : |v j|≤(M j : ℤ) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  have huj := (le_degreeOf_of_mem_support j.succ hu).trans (hM j)
  have haj := (le_degreeOf_of_mem_support j.succ ha).trans (hM j)
  simp only [anchorDifference,abs_le]
  constructor <;> omega

theorem anchoredSupport_phase_bound {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (a : Fin (r+1) →₀ ℕ) (ha : a∈P.support)
    (ℓ : Fin r → ℂ) (E : ℝ)
    (hdiam : ∀ u∈P.support,∀ v∈P.support,
      ‖∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j‖≤E)
    (v : Fin r → ℤ) (hv : v∈anchoredSupport P a) : ‖∑ j,(v j : ℂ)*ℓ j‖≤E := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  simpa only [anchorDifference,Int.cast_sub,Int.cast_natCast] using hdiam u hu a ha

theorem anchoredCoefficients_ne_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (a : Fin (r+1) →₀ ℕ) (ha : a∈P.support) : anchoredCoefficients P a≠0 := by
  intro hzero
  have h := congrFun hzero (⟨0,⟨0,anchoredSupport_zero P a ha⟩⟩ : CoefficientIndex 0 (anchoredSupport P a))
  have hrestore : restoreAnchor a 0=a := by
    have he : anchorDifference a a=0 := by ext j; simp [anchorDifference]
    rw [←he]
    exact restoreAnchor_difference a a (pure_support_zero P hP a ha)
  simp only [anchoredCoefficients,hrestore,Pi.zero_apply] at h
  exact (mem_support_iff.mp ha) h

/-- Reindexing by centered exponents is exact; the additive coefficient
index is the singleton `Fin 1`. -/
theorem anchored_sum {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (hP : P.degreeOf 0=0) (a : Fin (r+1) →₀ ℕ)
    (F : (Fin r → ℤ) → ℤ → ℂ) :
    (∑ lm : CoefficientIndex 0 (anchoredSupport P a),F lm.2 (anchoredCoefficients P a lm))=
      ∑ u ∈ P.support,F (anchorDifference a u) (P.coeff u) := by
  change (∑ lm : Fin 1 × {v // v∈anchoredSupport P a},F lm.2 (P.coeff (restoreAnchor a lm.2)))=_
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]
  rw [Finset.sum_coe_sort (anchoredSupport P a)
    (fun v=>F v (P.coeff (restoreAnchor a v))),anchoredSupport,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [restoreAnchor_difference a u (pure_support_zero P hP u hu)]
  · intro u hu v hv he
    exact anchorDifference_injective a u v (pure_support_zero P hP u hu)
      (pure_support_zero P hP v hv) he

theorem anchoredCoefficients_bound {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (a : Fin (r+1) →₀ ℕ) {H : ℝ}
    (hH : mvCoefficientMass (map (Int.castRingHom ℂ) P)≤Real.exp H)
    (lm : CoefficientIndex 0 (anchoredSupport P a)) :
    |(anchoredCoefficients P a lm : ℝ)|≤Real.exp H := by
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp lm.2.2
  have hcoef : anchoredCoefficients P a lm=P.coeff u := by
    dsimp only [anchoredCoefficients]
    rw [←he,restoreAnchor_difference a u (pure_support_zero P hP u hu)]
  rw [hcoef]
  have hmem : u∈(map (Int.castRingHom ℂ) P).support := by
    rwa [support_map_of_injective (f:=Int.castRingHom ℂ) P (Int.cast_injective (α:=ℂ))]
  have hle := Finset.single_le_sum (fun d _=>norm_nonneg
    ((map (Int.castRingHom ℂ) P).coeff d)) hmem
  change ‖(map (Int.castRingHom ℂ) P).coeff u‖≤mvCoefficientMass (map (Int.castRingHom ℂ) P) at hle
  have hle' : |((P.coeff u : ℤ) : ℝ)|≤mvCoefficientMass (map (Int.castRingHom ℂ) P) := by
    simpa only [coeff_map,Int.coe_castRingHom,Complex.norm_intCast] using hle
  exact hle'.trans hH

theorem anchoredSupport_card_le {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℤ)
    (a : Fin (r+1) →₀ ℕ) : (anchoredSupport P a).card≤P.support.card :=
  Finset.card_image_le

theorem fAt_pure_monomial {r : ℕ} (ℓ : Fin r → ℂ)
    (u : Fin (r+1) →₀ ℕ) (hu : u 0=0) (c w : ℂ) :
    Work.BW.fAt ℓ (MvPolynomial.monomial u c) w=
      c*Complex.exp (w*∑ j,(u j.succ : ℂ)*ℓ j) := by
  rw [Work.BW.fAt,MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_succ]
  simp only [Work.BW.ptC,Fin.cons_zero,Fin.cons_succ,hu,pow_zero,one_mul]
  simp_rw [←Complex.exp_nat_mul]
  rw [←Complex.exp_sum]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The centered mixed analytic function represents the actual centered
Euler jets of the polynomial, up to one nonvanishing exponential. -/
theorem fAt_anchored_centeredDerivatives {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (a : Fin (r+1) →₀ ℕ) (ℓ : Fin r → ℂ)
    (c : Fin (r-1) → Fin r → ℤ) (t : Fin (r-1) → ℕ) (w : ℂ) :
    Work.BW.fAt ℓ
      (applyCenteredDerivatives (fun j i=>(c j i : ℂ)) (fun i=>a i.succ) 0 t
        (map (Int.castRingHom ℂ) P)) w=
      Complex.exp (w*∑ i,(a i.succ : ℂ)*ℓ i)*
        centeredMixedFunction ℓ (anchoredCoefficients P a)
          (fun j=>integerEulerValue (c j)) 0 t w := by
  have hsum : map (Int.castRingHom ℂ) P=
      ∑ u ∈ P.support,monomial u ((P.coeff u : ℤ) : ℂ) := by
    conv_lhs => rw [P.as_sum,map_sum]
    simp only [MvPolynomial.map_monomial,Int.coe_castRingHom]
  rw [hsum,applyCenteredDerivatives_sum]
  simp only [Work.BW.fAt,map_sum]
  have hcenter : centeredMixedFunction ℓ (anchoredCoefficients P a)
      (fun j=>integerEulerValue (c j)) 0 t w=
      ∑ u ∈ P.support,((P.coeff u : ℤ) : ℂ)*
        (∏ j,(integerEulerValue (c j) (anchorDifference a u) : ℂ)^t j)*
        Complex.exp (w*∑ i,(anchorDifference a u i : ℂ)*ℓ i) := by
    unfold centeredMixedFunction
    simp only [Nat.descFactorial_zero,Nat.cast_one,mul_one,Fin.eq_zero,
      Fin.val_zero,Nat.sub_zero,pow_zero,mul_one]
    exact anchored_sum P hP a (fun v z=>(z : ℂ)*
      (∏ j,(integerEulerValue (c j) v : ℂ)^t j)*Complex.exp (w*∑ i,(v i : ℂ)*ℓ i))
  rw [hcenter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [applyCenteredDerivatives_monomial]
  simp only [Nat.descFactorial_zero,Nat.cast_one,mul_one,Finsupp.single_zero,tsub_zero]
  change Work.BW.fAt ℓ (monomial u _) w=_
  rw [fAt_pure_monomial ℓ u (pure_support_zero P hP u hu)]
  have hγ (j) : (∑ i,(c j i : ℂ)*((u i.succ : ℂ)-(a i.succ : ℂ)))=
      (integerEulerValue (c j) (anchorDifference a u) : ℂ) := by
    simp only [integerEulerValue,anchorDifference,Int.cast_sum,Int.cast_mul,
      Int.cast_sub,Int.cast_natCast]
  simp_rw [hγ]
  have he : Complex.exp (w*∑ i,(u i.succ : ℂ)*ℓ i)=
      Complex.exp (w*∑ i,(a i.succ : ℂ)*ℓ i)*
        Complex.exp (w*∑ i,(anchorDifference a u i : ℂ)*ℓ i) := by
    rw [←Complex.exp_add]
    congr 1
    simp only [anchorDifference,Int.cast_sub,Int.cast_natCast,sub_mul,
      Finset.sum_sub_distrib]
    ring
  rw [he]
  ring

end Laguerre.Slab
