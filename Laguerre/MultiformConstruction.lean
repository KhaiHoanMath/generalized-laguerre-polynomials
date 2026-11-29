import Laguerre.MultiformParameters
import Laguerre.MultiformRationalBases
import Laguerre.MultiformPropagationCost

/-!
# Constructing the multiform derivative directions

The independent integral kernel directions are enumerated by the exact
codimension. Cramer's projection lies in their complex span and has an
explicit displacement bound. These facts supply the directions required
by both analytic propagation and the subgroup zero estimate.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module
open scoped Classical

/-- Integral form of the additive unit and the torus kernel directions. -/
def integerDirections {r q : ℕ} (c : Fin q → Fin r → ℤ) : Fin (q+1) → Fin (r+1) → ℤ :=
  Fin.cons (Pi.single 0 1) (fun k => Fin.cons 0 (c k))

theorem integerDirections_cast_complex {r q : ℕ} (c : Fin q → Fin r → ℤ) :
    (fun k i => (integerDirections c k i : ℂ)) = directions c := by
  funext k i
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [integerDirections,directions,Fin.cons_zero,Pi.single_apply]
    split_ifs <;> simp
  · refine Fin.cases ?_ (fun l => ?_) i <;>
      simp only [integerDirections,directions,Fin.cons_succ,Fin.cons_zero,Int.cast_zero]

theorem integerDirections_bound {r q : ℕ} (c : Fin q → Fin r → ℤ)
    {W : ℝ} (hW : 1 ≤ W) (hc : ∀ k i, |(c k i : ℝ)| ≤ W) :
    ∀ k i, |(integerDirections c k i : ℝ)| ≤ W := by
  intro k i
  refine Fin.cases ?_ (fun j => ?_) k
  · by_cases hi : i=0
    · subst i
      simpa only [integerDirections,Fin.cons_zero,Pi.single_eq_same,Int.cast_one,abs_one] using hW
    · simpa only [integerDirections,Fin.cons_zero,Pi.single_eq_of_ne hi,Int.cast_zero,abs_zero]
        using (zero_le_one.trans hW)
  · refine Fin.cases ?_ (fun l => ?_) i
    · simpa only [integerDirections,Fin.cons_succ,Fin.cons_zero,Int.cast_zero,abs_zero]
        using (zero_le_one.trans hW)
    · exact hc j l

/-- A vector in the span of the torus rows yields a full curve direction
after adjoining the independent additive unit. -/
theorem cons_mem_span_directions {r q : ℕ} (c : Fin q → Fin r → ℤ)
    (x : Fin r → ℂ)
    (hx : x ∈ Submodule.span ℂ (Set.range (fun k i => (c k i : ℂ)))) :
    (Fin.cons 1 x : Fin (r+1) → ℂ) ∈ Submodule.span ℂ (Set.range (directions c)) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have he : (Fin.cons 1 x : Fin (r+1) → ℂ) =
      directions c 0+∑ k : Fin q,a k • directions c k.succ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,directions,Fin.cons_zero,
        Fin.cons_succ,Pi.single_eq_same,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero]
    · have hj := congrFun ha j
      simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,directions,Fin.cons_zero,
        Fin.cons_succ,Pi.single_eq_of_ne (Fin.succ_ne_zero j),zero_add] using hj.symm
  rw [he]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨0,rfl⟩)
    (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.succ,rfl⟩)))

/-- Enumerated kernel directions and the exact Cramer projection,
including the span facts used later for quotient reconstruction. -/
theorem exists_enumerated_kernel_projection {t r : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ)
    (hind : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    {B : ℝ} (hB : 1 ≤ B) (hb : ∀ i j, |(b i j : ℝ)| ≤ B) :
    ∃ (p : Fin t → Fin r) (c : Fin (r-t) → Fin r → ℤ),
      Function.Injective p ∧ (IntegerKernel.minor b p).det ≠ 0 ∧
      LinearIndependent ℚ (fun k i => (c k i : ℚ)) ∧
      (∀ k i, |(c k i : ℝ)| ≤ (t.factorial : ℝ)*B^t) ∧
      (∀ j : {j : Fin r // j ∉ Set.range p},
        (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
          Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ)))) ∧
      (∀ x : Fin r → ℝ,
        (Fin.cons 1 (fun i => (IntegerKernel.project b p x i : ℂ)) : Fin (r+1) → ℂ) ∈
          Submodule.span ℂ (Set.range (directions c))) ∧
      (∀ (x : Fin r → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |∑ j,(b i j : ℝ)*x j| ≤ δ) →
        ∀ j, ‖(IntegerKernel.project b p x j : ℂ)-(x j : ℂ)‖ ≤
          (t : ℝ)*(t.factorial : ℝ)*B^t*δ) := by
  obtain ⟨p,hp,hD,_hDb,hcard,hbound,hindc,hproj⟩ :=
    IntegerKernel.exists_bounded_kernel_projection b hind hB hb
  let F := {j : Fin r // j ∉ Set.range p}
  let e : F ≃ Fin (r-t) := Fintype.equivFinOfCardEq hcard
  let c : Fin (r-t) → Fin r → ℤ := fun k i => IntegerKernel.direction b p (e.symm k).val i
  have hcind : LinearIndependent ℚ (fun k i => (c k i : ℚ)) :=
    hindc.comp e.symm e.symm.injective
  have hcbound (k i) : |(c k i : ℝ)| ≤ (t.factorial : ℝ)*B^t := (hbound (e.symm k)).2 i
  have hrow (j : F) : c (e j)=IntegerKernel.direction b p j.val := by
    dsimp [c]
    rw [e.symm_apply_apply]
  refine ⟨p,c,hp,hD,hcind,hcbound,?_,?_,?_⟩
  · intro j
    exact Submodule.subset_span ⟨e j,by
      funext i
      change (c (e j) i : ℚ) = (IntegerKernel.direction b p j.val i : ℚ)
      exact congrArg (fun z : ℤ => (z : ℚ)) (congrFun (hrow j) i)⟩
  · intro x
    apply cons_mem_span_directions
    have hx := IntegerKernel.project_eq_sum_directions b p hp hD x
    have hxc : (fun i => (IntegerKernel.project b p x i : ℂ)) =
        ∑ j : F,(x j.val/((IntegerKernel.minor b p).det : ℝ) : ℂ) •
          (fun i => (IntegerKernel.direction b p j.val i : ℂ)) := by
      ext i
      have hi := congrArg (fun y : ℝ => (y : ℂ)) (congrFun hx i)
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,
        Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_intCast] using hi
    rw [hxc]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨e j,by
        funext i
        change (c (e j) i : ℂ) = (IntegerKernel.direction b p j.val i : ℂ)
        exact congrArg (fun z : ℤ => (z : ℂ)) (congrFun (hrow j) i)⟩))
  · intro x δ hδ hx j
    have hh := (hproj x δ hδ hx).2.1 j
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hh

/-- The coefficient-mass exponent supplied by the actual auxiliary equations. -/
def auxiliaryMassExponent {r : ℕ} (D : Fin (r+1) → ℕ) (A : Fin r → ℝ)
    (W : ℝ) (q S T : ℕ) : ℝ :=
  auxiliaryRowHeight D A W q S T+2*Real.log (∏ i,(D i+1 : ℕ))

theorem auxiliaryMassExponent_nonneg {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W : ℝ) (q S T : ℕ) (hS : 1 ≤ S)
    (hA : ∀ i, 0 ≤ A i) : 0 ≤ auxiliaryMassExponent D A W q S T := by
  have hlogW : 0 ≤ Real.log (max 1 (W*∑ i,(D i : ℝ))) := Real.log_nonneg (le_max_left _ _)
  have hlogS : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by exact_mod_cast hS)
  have hsum : 0 ≤ ∑ i : Fin r,(D i.succ : ℝ)*A i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i))
  have hprod : (1 : ℝ) ≤ (∏ i,(D i+1 : ℕ) : ℕ) := by
    exact_mod_cast Finset.one_le_prod (fun i _ => Nat.le_add_left 1 (D i))
  have hlogP := Real.log_nonneg hprod
  unfold auxiliaryMassExponent auxiliaryRowHeight
  exact add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogW)
      (mul_nonneg (Nat.cast_nonneg _) hlogS))
    (mul_nonneg (by positivity) hsum)) (mul_nonneg (by norm_num)
      (by simpa only [Nat.cast_prod] using hlogP))

theorem ptTheta_orbitLog {r : ℕ} (a d : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (s : ℕ) :
    Work.BW.ptTheta (fun i => Complex.exp (orbitLog a d i : ℂ)) s =
      rationalOrbitPoint a d (s : ℤ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Work.BW.ptTheta,rationalOrbitPoint,Fin.cons_zero,Int.cast_natCast]
  · simp only [Work.BW.ptTheta,rationalOrbitPoint,Fin.cons_succ,
      exp_orbitLog a d ha hd, zpow_natCast]

set_option maxHeartbeats 1200000 in
/-- Construct the actual auxiliary polynomial, propagate its vanishing,
and apply the zero estimate. Only the displayed scalar numerical budgets
remain to be supplied; no polynomial, vanishing, or subgroup is assumed. -/
theorem exists_proper_character_basis_of_small_forms {r t : ℕ}
    (b : Matrix (Fin t) (Fin r) ℤ)
    (hindb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hb : ∀ i j, |(b i j : ℝ)| ≤ B)
    (a d : Fin r → ℕ) (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hindlog : LinearIndependent ℚ (orbitLog a d))
    (A : Fin r → ℝ) (hA : ∀ i, 1 ≤ A i)
    (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hdA : ∀ i, Real.log (d i : ℝ) ≤ A i)
    (hsmall : ∀ i, |∑ j,(b i j : ℝ)*orbitLog a d j| ≤ δ)
    (D : Fin (r+1) → ℕ) (hD : ∀ i, 1 ≤ D i) (H : ℝ)
    (hDA : ∀ i, (D i.succ : ℝ)*A i ≤ H)
    (S T0 Sstep Tstep Tp : ℕ) (hS : 1 ≤ S)
    (hcount : 2*((2*S+1)*(T0+1)^(r-t+1)) ≤ ∏ i,(D i+1))
    (hbudget : Tp+(r+1)*Tstep ≤ T0)
    (hSL : (S : ℝ)+1 ≤ ((r+1)*Sstep : ℕ))
    (herror : (t : ℝ)*(t.factorial : ℝ)*B^t*δ ≤
      Real.exp (-propagationErrorCost D A ((t.factorial : ℝ)*B^t)
        (auxiliaryMassExponent D A ((t.factorial : ℝ)*B^t) (r-t+1) S T0)
        (((r+1)*Sstep : ℕ) : ℝ) S ((r+1)*Tstep) Tp))
    (houter : propagationGrowthExponent D A ((t.factorial : ℝ)*B^t)
        (auxiliaryMassExponent D A ((t.factorial : ℝ)*B^t) (r-t+1) S T0)
        (((r+1)*Sstep : ℕ) : ℝ) ((r+1)*Tstep)+
      propagationArithmeticExponent D A (((r+1)*Sstep : ℕ) : ℝ)+3*Real.log 2 <
        (Tp+1 : ℝ)*(2*S+1)*Real.log 2)
    (hsepTrue : ∀ k, k ≤ r → ((r+1).factorial : ℝ)*H^k <
      (((Tstep+k).choose k : ℕ) : ℝ)*(Sstep+1))
    (hsepFalse : ∀ k, k ≤ r → ((r+1).factorial : ℝ)*(D 0 : ℝ)*H^k <
      (((Tstep+(k+1)).choose (k+1) : ℕ) : ℝ)*(Sstep+1))
    (hfullTrue : ((r+1).factorial : ℝ)*H^r <
      (((Tstep+(r-t)).choose (r-t) : ℕ) : ℝ)*(Sstep+1)*(∏ i,A i))
    (hfullFalse : ((r+1).factorial : ℝ)*(D 0 : ℝ)*H^r <
      (((Tstep+(r-t+1)).choose (r-t+1) : ℕ) : ℝ)*(Sstep+1)*(∏ i,A i)) :
    ∃ (p : Fin t → Fin r) (c : Fin (r-t) → Fin r → ℤ)
        (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin r → ℤ),
      Function.Injective p ∧ (IntegerKernel.minor b p).det ≠ 0 ∧
      LinearIndependent ℚ (fun k i => (c k i : ℚ)) ∧
      (∀ k i, |(c k i : ℝ)| ≤ (t.factorial : ℝ)*B^t) ∧
      (∀ j : {j : Fin r // j ∉ Set.range p},
        (fun i => (IntegerKernel.direction b p j.val i : ℚ)) ∈
          Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ)))) ∧
      1 ≤ ρ ∧ ρ < r ∧ Work.BW.PrimSys M ∧
      1 ≤ ρ-(restriction c M).rank ∧ ρ-(restriction c M).rank ≤ t ∧
      (((Tstep+Work.BW.ellW (directions c) ε M).choose
        (Work.BW.ellW (directions c) ε M) : ℕ) : ℝ)*(Sstep+1)*
        (∏ j,∑ i,A i*|(M j i : ℝ)|) ≤
      shortBasisFactor r ρ*((r+1).factorial : ℝ)*(if ε then 1 else (D 0 : ℝ))*H^ρ := by
  let W : ℝ := (t.factorial : ℝ)*B^t
  let Mlog : ℝ := auxiliaryMassExponent D A W (r-t+1) S T0
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos t) (one_le_pow₀ hB)
  have hA0 (i) : 0 ≤ A i := zero_le_one.trans (hA i)
  have hMlog : 0 ≤ Mlog := auxiliaryMassExponent_nonneg D A W (r-t+1) S T0 hS hA0
  obtain ⟨p,c,hp,hDdet,hc,hcB,hspan,hprojspan,hprojerr⟩ :=
    exists_enumerated_kernel_projection b hindb hB hb
  let w := integerDirections c
  have hwC : (fun k i => (w k i : ℂ))=directions c := integerDirections_cast_complex c
  have hw : ∀ k i, |(w k i : ℝ)| ≤ W := integerDirections_bound c hW1 hcB
  obtain ⟨P,hP,hdeg,hvan,hmass⟩ := exists_integer_auxiliary_polynomial
    D w a d ha hd A hA0 haA hdA (zero_le_one.trans hW1) hw S T0 hS hcount
  let ℓ' : Fin r → ℂ := fun i => (IntegerKernel.project b p (orbitLog a d) i : ℂ)
  have hcurve : (Fin.cons 1 ℓ' : Fin (r+1) → ℂ) ∈
      Submodule.span ℂ (Set.range (fun k i => (w k i : ℂ))) := by
    rw [hwC]
    exact hprojspan _
  have hdiff (i) : ‖ℓ' i-(orbitLog a d i : ℂ)‖ ≤
      Real.exp (-propagationErrorCost D A W Mlog (((r+1)*Sstep : ℕ) : ℝ)
        S ((r+1)*Tstep) Tp) := (hprojerr _ δ hδ hsmall i).trans herror
  have hprop := propagate_integer_auxiliary_vanishing_of_cost P D hdeg w a d ha hd A hA0
    haA hdA ℓ' (zero_le_one.trans hW1) hw hMlog hmass hcurve S T0 ((r+1)*Tstep) Tp
    hS hbudget hvan (((r+1)*Sstep : ℕ) : ℝ) hSL hdiff houter
  let PC := MvPolynomial.map (Int.castRingHom ℂ) P
  have hPC : PC ≠ 0 := by
    intro hz
    exact hP (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (by simpa only [map_zero] using hz))
  have hPCdeg (i) : PC.degreeOf i ≤ D i := by
    rw [degreeOf_map_intCast_complex]
    exact hdeg i
  have hfinal : ∀ s, s ≤ (r+1)*Sstep → ∀ u : Fin (r-t+1) → ℕ,
      ∑ k,u k ≤ (r+1)*Tstep →
      MvPolynomial.eval (Work.BW.ptTheta (fun i => Complex.exp (orbitLog a d i : ℂ)) s)
        (Work.BW.applyW (directions c) u PC) = 0 := by
    intro s hs u hu
    have hv := hprop (s : ℤ) (by simpa only [Int.cast_natCast,Nat.abs_cast] using
      (show (s : ℝ) ≤ ((r+1)*Sstep : ℕ) by exact_mod_cast hs)) u hu
    rw [ptTheta_orbitLog a d ha hd]
    rw [hwC] at hv
    exact hv
  obtain ⟨ε,ρ,M,hρ,hρr,hM,hdpos,hdle,hbound⟩ :=
    zero_estimate_short_basis_proper_rank PC hPC D hD hPCdeg A hA H hDA c hc
      (orbitLog a d) hindlog Sstep Tstep hfinal hsepTrue hsepFalse hfullTrue hfullFalse
  have htr : t ≤ r := by
    have hh := hindb.fintype_card_le_finrank
    simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] using hh
  exact ⟨p,c,ε,ρ,M,hp,hDdet,hc,hcB,hspan,hρ,hρr,hM,hdpos,by omega,hbound⟩

end Laguerre.Multiform
