import Laguerre.PolynomialKummerDescent
import Laguerre.MultiformDerivativeAlgebra

/-!
# Mixed derivative transport in dyadic Kummer descent

The descended parity component includes the substitution of half the
additive variable. Under this normalization every invariant derivation
is multiplied by two and translated by a scalar. Consequently complete
mixed jets descend without loss of derivative order.
-/

noncomputable section
namespace Laguerre.KummerDescent
open Finset MvPolynomial
open Work.BW.ParityDecomp
open scoped Classical

/-- One parity projection followed by halving the additive variable,
as a rational linear operator on polynomials. -/
def descendantLinearMap {r : ℕ} (e : Fin r → Fin 2) :
    Module.End ℚ (MvPolynomial (Fin (r+1)) ℚ) :=
  (Finsupp.lsum ℚ (fun d : Fin (r+1) →₀ ℕ =>
    if epsOf d=e then ((1/2 : ℚ)^(d 0)) •
      (monomial (hw d) : ℚ →ₗ[ℚ] MvPolynomial (Fin (r+1)) ℚ) else 0)).comp
        (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The rational polynomial in the next dyadic stage. -/
def descendant {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) : MvPolynomial (Fin (r+1)) ℚ :=
  descendantLinearMap e P

theorem descendant_monomial {r : ℕ} (d : Fin (r+1) →₀ ℕ)
    (a : ℚ) (e : Fin r → Fin 2) :
    descendant (monomial d a) e =
      if epsOf d=e then monomial (hw d) ((1/2 : ℚ)^(d 0)*a) else 0 := by
  change Finsupp.lsum ℚ (fun u : Fin (r+1) →₀ ℕ =>
    if epsOf u=e then ((1/2 : ℚ)^(u 0)) •
      (monomial (hw u) : ℚ →ₗ[ℚ] MvPolynomial (Fin (r+1)) ℚ) else 0)
        (Finsupp.single d a)=_
  rw [Finsupp.lsum_single]
  split_ifs <;> simp [smul_monomial]

theorem descendant_eq_sum {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) :
    descendant P e = ∑ d∈P.support,
      if epsOf d=e then monomial (hw d) ((1/2 : ℚ)^(d 0)*P.coeff d) else 0 := by
  change (∑ d∈P.support,
    (if epsOf d=e then ((1/2 : ℚ)^(d 0)) • monomial (hw d) else 0) (P.coeff d))=_
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp [smul_monomial]

private theorem hw_sub_zero {r : ℕ} (d : Fin (r+1) →₀ ℕ) :
    hw (d-Finsupp.single 0 1)=hw d-Finsupp.single 0 1 := by
  ext i
  obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
  · simp [hw_zero]
  · simp [hw_succ]

private theorem epsOf_sub_zero {r : ℕ} (d : Fin (r+1) →₀ ℕ) :
    epsOf (d-Finsupp.single 0 1)=epsOf d := by
  ext j
  simp [epsOf]

private theorem invariantDerivOver_monomial {r : ℕ} (w : Fin (r+1) → ℚ)
    (d : Fin (r+1) →₀ ℕ) (a : ℚ) :
    invariantDerivOver w (monomial d a)=
      monomial (d-Finsupp.single 0 1) (w 0*(a*(d 0 : ℚ)))+
        monomial d ((∑ j : Fin r,w j.succ*(d j.succ : ℚ))*a) := by
  unfold invariantDerivOver
  rw [pderiv_monomial,C_mul_monomial]
  congr 1
  have ht (j : Fin r) :
      C (w j.succ)*X j.succ*pderiv j.succ (monomial d a)=
        monomial d (w j.succ*(d j.succ : ℚ)*a) := by
    rw [mul_assoc,X_mul_pderiv_monomial,smul_monomial,C_mul_monomial]
    simp only [nsmul_eq_mul]
    congr 1
    ring
  simp_rw [ht]
  rw [←map_sum,←sum_mul]

/-- Invariant derivatives intertwine with the dyadic descendant by an
affine change of operator: the scale is uniformly two, including the
additive direction. -/
theorem descendant_invariantDeriv {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) (w : Fin (r+1) → ℚ) :
    descendant (invariantDerivOver w P) e =
      2 • invariantDerivOver w (descendant P e)+
        (∑ j : Fin r,w j.succ*(e j : ℕ)) • descendant P e := by
  have hlm : (descendantLinearMap e).comp (invariantDerivLinearMap w)=
      (2 • invariantDerivLinearMap w+
        (∑ j : Fin r,w j.succ*(e j : ℕ)) • (1 : Module.End ℚ _)).comp
          (descendantLinearMap e) := by
    apply MvPolynomial.linearMap_ext
    intro d
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply,invariantDerivLinearMap_apply]
    change descendant (invariantDerivOver w (monomial d a)) e = _
    rw [invariantDerivOver_monomial]
    change descendantLinearMap e (_+_)=_
    rw [map_add]
    change descendant _ e+descendant _ e=_
    rw [descendant_monomial,descendant_monomial]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,invariantDerivLinearMap_apply]
    change _=2 • invariantDerivOver w (descendant (monomial d a) e)+
      (∑ j : Fin r,w j.succ*(e j : ℕ)) • descendant (monomial d a) e
    rw [descendant_monomial,epsOf_sub_zero]
    by_cases he : epsOf d=e
    · simp only [if_pos he]
      rw [invariantDerivOver_monomial,smul_add,
        smul_monomial,smul_monomial,smul_monomial,hw_sub_zero,add_assoc]
      congr 1
      · congr 1
        rw [Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same,hw_zero]
        by_cases hd : d 0=0
        · simp [hd]
        · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hd
          rw [hn]
          simp only [Nat.succ_sub_one,pow_succ]
          ring
      · rw [←map_add]
        congr 1
        have hdeg (j : Fin r) : (d j.succ : ℚ)=
            2*(hw d j.succ : ℚ)+(e j : ℕ) := by
          have hpar : d j.succ%2=(e j : ℕ) := congrArg Fin.val (congrFun he j)
          have hh := Nat.mod_add_div (d j.succ) 2
          rw [hpar] at hh
          rw [hw_succ]
          exact_mod_cast hh.symm.trans (Nat.add_comm _ _)
        have heigen : (∑ j : Fin r,w j.succ*(d j.succ : ℚ))=
            2*(∑ j : Fin r,w j.succ*(hw d j.succ : ℚ))+
              ∑ j : Fin r,w j.succ*(e j : ℕ) := by
          simp_rw [hdeg,mul_add]
          rw [sum_add_distrib,Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
        rw [heigen]
        simp only [smul_eq_mul]
        ring
    · simp [he,invariantDerivOver]
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.one_apply,invariantDerivLinearMap_apply,descendant] using
      LinearMap.congr_fun hlm P

/-- Evaluation of the normalized descendant is evaluation of the raw
parity component at half the additive argument. -/
theorem eval_descendant {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) (x : ℚ) (η : Fin r → ℚ) :
    eval (Fin.cons x η) (descendant P e)=
      eval (Fin.cons (x/2) η) (parityComponent P e) := by
  rw [descendant_eq_sum,parityComponent,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs
  · rw [eval_monomial,eval_monomial]
    rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hw_zero,div_pow]
    ring
  · simp

/-- For a pure torus polynomial the normalization introduces no
coefficient denominators: the descendant is the raw parity component. -/
theorem descendant_eq_parityComponent_of_additive_degree_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (hP : P.degreeOf 0=0)
    (e : Fin r → Fin 2) : descendant P e=parityComponent P e := by
  rw [descendant_eq_sum,parityComponent]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d 0=0 := by
    have h := le_degreeOf_of_mem_support (0 : Fin (r+1)) hd
    omega
  simp [hd0]

private def foldOperators {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : ι → Module.End ℚ V) (t : ι → ℕ) (l : List ι) (v : V) : V :=
  l.foldr (fun j x => (A j)^[t j] x) v

private theorem foldOperators_update_of_not_mem {ι V : Type*}
    [AddCommGroup V] [Module ℚ V] (A : ι → Module.End ℚ V)
    (t : ι → ℕ) (l : List ι) (v : V) (j : ι) (k : ℕ) (hj : j∉l) :
    foldOperators A (Function.update t j k) l v=foldOperators A t l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      have hij : i≠j := by intro he; subst i; simp at hj
      have htail : j∉l := fun hmem => hj (List.mem_cons_of_mem i hmem)
      simp only [foldOperators,List.foldr_cons,Function.update_of_ne hij]
      exact congrArg ((A i)^[t i]) (ih htail)

private theorem functional_iterate_affine_zero {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (A : Module.End ℚ V) (B : Module.End ℚ W) (Φ : V →ₗ[ℚ] W)
    (shift : ℚ) (hΦ : ∀ v,Φ (A v)=2 • B (Φ v)+shift • Φ v)
    (F : W →ₗ[ℚ] ℚ) (v : V) (n : ℕ)
    (h : ∀ k≤n,F (Φ (A^[k] v))=0) : F (B^[n] (Φ v))=0 := by
  induction n generalizing v with
  | zero => simpa using h 0 (by omega)
  | succ n ih =>
      have hA : ∀ k≤n,F (Φ (A^[k] (A v)))=0 := by
        intro k hk
        rw [←Function.iterate_succ_apply]
        exact h (k+1) (by omega)
      have hv : ∀ k≤n,F (Φ (A^[k] v))=0 := fun k hk => h k (by omega)
      have hcalc := congrArg (fun y => F ((B^n) y)) (hΦ v)
      simp only [map_add,map_smul,map_nsmul,smul_eq_mul,nsmul_eq_mul,
        Module.End.pow_apply] at hcalc
      rw [ih (A v) hA,ih v hv] at hcalc
      norm_num at hcalc
      rw [Function.iterate_succ_apply]
      linarith

private theorem functional_fold_affine_zero {ι V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (A : ι → Module.End ℚ V) (B : ι → Module.End ℚ W)
    (Φ : V →ₗ[ℚ] W) (shift : ι → ℚ)
    (hΦ : ∀ i v,Φ (A i v)=2 • B i (Φ v)+shift i • Φ v)
    (t : ι → ℕ) (l : List ι) (hl : l.Nodup)
    (F : W →ₗ[ℚ] ℚ) (v : V)
    (h : ∀ u : ι → ℕ,(∀ i∈l,u i≤t i) → F (Φ (foldOperators A u l v))=0) :
    F (foldOperators B t l (Φ v))=0 := by
  induction l generalizing F with
  | nil => simpa only [foldOperators,List.foldr_nil] using h (fun _ => 0) (by simp)
  | cons j l ih =>
      have hj : j∉l := (List.nodup_cons.mp hl).1
      have htail : l.Nodup := (List.nodup_cons.mp hl).2
      let F' : W →ₗ[ℚ] ℚ := F.comp ((B j)^t j)
      have hlow (u : ι → ℕ) (hu : ∀ i∈l,u i≤t i) :
          F' (Φ (foldOperators A u l v))=0 := by
        change F (((B j)^t j) (Φ (foldOperators A u l v)))=0
        rw [Module.End.pow_apply]
        apply functional_iterate_affine_zero (A j) (B j) Φ (shift j) (hΦ j)
        intro k hk
        have hb : ∀ i∈j::l,Function.update u j k i≤t i := by
          intro i hi
          rcases List.mem_cons.mp hi with he | hi
          · subst i
            simpa only [Function.update_self] using hk
          · have hij : i≠j := by intro he; subst i; exact hj hi
            simpa only [Function.update_of_ne hij] using hu i hi
        have hh := h (Function.update u j k) hb
        change F (Φ ((A j)^[Function.update u j k j]
          (foldOperators A (Function.update u j k) l v)))=0 at hh
        rw [Function.update_self,foldOperators_update_of_not_mem A u l v j k hj] at hh
        exact hh
      have hh := ih htail F' hlow
      simpa only [F',LinearMap.comp_apply,Module.End.pow_apply,foldOperators,
        List.foldr_cons] using hh

private theorem foldOperators_invariant {r q : ℕ} (w : Fin q → Fin (r+1) → ℚ)
    (t : Fin q → ℕ) (P : MvPolynomial (Fin (r+1)) ℚ) :
    foldOperators (fun i => invariantDerivLinearMap (w i)) t (List.finRange q) P=
      applyInvariantDerivsOver w t P := by
  unfold foldOperators applyInvariantDerivsOver
  congr 1
  funext k Q
  have heq : (invariantDerivLinearMap (w k) : MvPolynomial (Fin (r+1)) ℚ →
      MvPolynomial (Fin (r+1)) ℚ)=invariantDerivOver (w k) :=
    funext (invariantDerivLinearMap_apply (w k))
  rw [heq]

/-- Every mixed derivative through total order `T` descends from an odd
half-center to the ordinary center, with exactly the same total order.
Only rational directions and independent square classes are required. -/
theorem descendant_mixed_jets_odd_half {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (w : Fin q → Fin (r+1) → ℚ)
    (η : Fin r → ℚ) (hη : ∀ i,η i≠0) (hK : Work.BW.KummerCond η)
    (ρ : Fin r → ℂ) (hρ : ∀ i,ρ i^2=(algebraMap ℚ ℂ) (η i))
    (s : ℤ) (hs : Odd s) (T : ℕ)
    (hzero : ∀ t : Fin q → ℕ,(∑ i,t i)≤T →
      eval₂ (algebraMap ℚ ℂ)
        (Fin.cons ((algebraMap ℚ ℂ) ((s : ℚ)/2)) (fun i => ρ i^s))
          (applyInvariantDerivsOver w t P)=0)
    (e : Fin r → Fin 2) (t : Fin q → ℕ) (ht : (∑ i,t i)≤T) :
    eval (Fin.cons (s : ℚ) (fun i => η i^s))
      (applyInvariantDerivsOver w t (descendant P e))=0 := by
  let F : MvPolynomial (Fin (r+1)) ℚ →ₗ[ℚ] ℚ :=
    (aeval (Fin.cons (s : ℚ) (fun i => η i^s))).toLinearMap
  have hΦ (i : Fin q) (Q : MvPolynomial (Fin (r+1)) ℚ) :
      descendantLinearMap e (invariantDerivLinearMap (w i) Q)=
        2 • invariantDerivLinearMap (w i) (descendantLinearMap e Q)+
          (∑ j : Fin r,w i j.succ*(e j : ℕ)) • descendantLinearMap e Q := by
    simpa only [invariantDerivLinearMap_apply,descendant] using
      descendant_invariantDeriv Q e (w i)
  have h := functional_fold_affine_zero
    (fun i => invariantDerivLinearMap (w i)) (fun i => invariantDerivLinearMap (w i))
    (descendantLinearMap e) (fun i => ∑ j : Fin r,w i j.succ*(e j : ℕ)) hΦ
    t (List.finRange q) (List.nodup_finRange q) F P ?_
  · simpa only [foldOperators_invariant,F,AlgHom.toLinearMap_apply,
      aeval_eq_eval,descendant] using h
  · intro u hu
    have huT : (∑ i,u i)≤T := (Finset.sum_le_sum (fun i _ =>
      hu i (List.mem_finRange i))).trans ht
    rw [foldOperators_invariant]
    change eval (Fin.cons (s : ℚ) (fun i => η i^s))
      (descendant (applyInvariantDerivsOver w u P) e)=0
    rw [eval_descendant]
    exact parityComponent_eval_odd_half_eq_zero
      (applyInvariantDerivsOver w u P) η hη hK ρ hρ s hs (hzero u huT) e

/-- Pure torus specialization of mixed-jet descent. In this case every
descendant is a plain parity component, with nonincreasing mass. -/
theorem parityComponent_mixed_jets_odd_half {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (hP : P.degreeOf 0=0)
    (w : Fin q → Fin (r+1) → ℚ)
    (η : Fin r → ℚ) (hη : ∀ i,η i≠0) (hK : Work.BW.KummerCond η)
    (ρ : Fin r → ℂ) (hρ : ∀ i,ρ i^2=(algebraMap ℚ ℂ) (η i))
    (s : ℤ) (hs : Odd s) (T : ℕ)
    (hzero : ∀ t : Fin q → ℕ,(∑ i,t i)≤T →
      eval₂ (algebraMap ℚ ℂ)
        (Fin.cons ((algebraMap ℚ ℂ) ((s : ℚ)/2)) (fun i => ρ i^s))
          (applyInvariantDerivsOver w t P)=0)
    (e : Fin r → Fin 2) (t : Fin q → ℕ) (ht : (∑ i,t i)≤T) :
    eval (Fin.cons (s : ℚ) (fun i => η i^s))
      (applyInvariantDerivsOver w t (parityComponent P e))=0 := by
  simpa only [descendant_eq_parityComponent_of_additive_degree_zero P hP e] using
    descendant_mixed_jets_odd_half P w η hη hK ρ hρ s hs T hzero e t ht

end Laguerre.KummerDescent
